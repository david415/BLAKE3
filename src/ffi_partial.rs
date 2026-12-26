//! Whole chunks and a partial one in one pass, side by side (x86-64): the
//! five generated kernels of `c/blake3_partial_x86-64_unix.S` (`tools/gen_x86.py`),
//! four lanes on SSE4.1 (`partial_sse41`), eight on AVX2 (`partial_avx2`), and
//! zero-spill EVEX AVX-512F+VL kernels at four (horizontal `zmm`), eight
//! (vertical `ymm`), and sixteen (vertical `zmm`) lanes (`partial_avx512_{4,8,16}`).
//! The partial chunk takes the lane after the whole ones, its last block flagged
//! CHUNK_END at its own step, and its chaining value is the kernel's snapshot at
//! that step; so the longest chain of dependent blocks is a whole chunk's
//! sixteen, where hashing the partial chunk after the whole ones added its
//! blocks to it.

use crate::platform::Platform;
use crate::{BLOCK_LEN, CHUNK_END, CHUNK_LEN, CHUNK_START, CVWords, IV, OUT_LEN};

/// The kernels' parameter block for `W` lanes, laid out as gen_x86.py's
/// `layout` says (the test below checks the offsets): every value the
/// kernel reads per lane and per block, and its two outputs.
#[repr(C, align(64))]
pub struct Params<const W: usize> {
    msg: [*const u8; W],
    key: [[u32; W]; 8],
    iv: [[u32; W]; 4],
    rot16: [u32; W],
    rot8: [u32; W],
    ctr: [[u32; W]; 2],
    lens: [[u32; W]; 16],
    flags: [[u32; W]; 16],
    last: [u32; 16],
    h: [[u32; W]; 8],
    snap: [[u32; W]; 8],
}

unsafe extern "sysv64" {
    fn blake3_servil_partial_sse41(params: *mut Params<4>);
    fn blake3_servil_partial_avx2(params: *mut Params<8>);
    fn blake3_servil_partial_avx512_4(params: *mut Params<4>);
    fn blake3_servil_partial_avx512_8(params: *mut Params<8>);
    fn blake3_servil_partial_avx512_16(params: *mut Params<16>);
}

/// The byte shuffle (pshufb) that rotates each 32-bit word right by `r`
/// bytes, as `W` little-endian words; each 16-byte lane of a ymm register
/// shuffles within itself, so the pattern repeats every four words.
const fn rotation<const W: usize>(r: u32) -> [u32; W] {
    let mut out = [0u32; W];
    let mut k = 0;
    while k < W {
        let base = 4 * ((k % 4) as u32);
        let mut word = 0u32;
        let mut i = 0u32;
        while i < 4 {
            word |= (base + (i + r) % 4) << (8 * i);
            i += 1;
        }
        out[k] = word;
        k += 1;
    }
    out
}

const ROT16_4: [u32; 4] = rotation::<4>(2);
const ROT8_4: [u32; 4] = rotation::<4>(1);

/// Fill `Params<W>`'s input fields in place for runtime lane width `w` in
/// `{4, 8, 16}`, avoiding 3x unrolled monomorphized setup bloat (~12.1 KiB -> ~2 KiB)
/// while writing 16-byte `[u32; 4]` vectors (since `w` is always a multiple of 4).
#[inline(never)]
unsafe fn fill_params_raw(
    w: usize,
    base: *mut u8,
    whole: &[&[u8; CHUNK_LEN]],
    padded_ptr: *const u8,
    key: &CVWords,
    counter: u64,
    flags: u32,
    last: usize,
    last_len: u32,
) {
    let n = whole.len();
    let w4 = w / 4;
    // Debug-only: all instantiated widths `W in {4, 8, 16}` are exact multiples of 4.
    debug_assert!(w % 4 == 0 && w4 >= 1);
    // Sound: caller provides 64-byte-aligned `MaybeUninit<Params<W>>` matching
    // `assert_params_layout!` (`msg`: `0..8*w`, then contiguous 16-byte-aligned `[u32; 4]`
    // blocks for `key` `8*w4`, `iv` `4*w4`, `rot16` `w4`, `rot8` `w4`, `ctr` `2*w` u32s,
    // `lens` `16*w4`, `flags` `16*w4`, `last` `16` u32s). Every input field is initialized
    // via raw `.write()` without ever forming `&mut` over uninitialized memory.
    unsafe {
        let msg = base.cast::<*const u8>();
        for lane in 0..w {
            msg.add(lane).write(if lane < n { whole[lane].as_ptr() } else { padded_ptr });
        }
        let mut p4 = base.add(8 * w).cast::<[u32; 4]>();
        for &kw in key {
            let v = [kw; 4];
            for k in 0..w4 {
                p4.add(k).write(v);
            }
            p4 = p4.add(w4);
        }
        for &ivw in &IV[..4] {
            let v = [ivw; 4];
            for k in 0..w4 {
                p4.add(k).write(v);
            }
            p4 = p4.add(w4);
        }
        for k in 0..w4 {
            p4.add(k).write(ROT16_4);
        }
        p4 = p4.add(w4);
        for k in 0..w4 {
            p4.add(k).write(ROT8_4);
        }
        p4 = p4.add(w4);
        let ctr = p4.cast::<u32>();
        for lane in 0..w {
            let c = counter.wrapping_add(lane as u64);
            ctr.add(lane).write(c as u32);
            ctr.add(w + lane).write((c >> 32) as u32);
        }
        p4 = p4.add(2 * w4);
        let lens4 = p4;
        for i in 0..16 * w4 {
            lens4.add(i).write([BLOCK_LEN as u32; 4]);
        }
        lens4.cast::<u32>().add(last * w + n).write(last_len);
        p4 = p4.add(16 * w4);
        let fl4 = p4;
        let f_start = [flags | u32::from(CHUNK_START); 4];
        let f_mid = [flags; 4];
        let f_end = [flags | u32::from(CHUNK_END); 4];
        for k in 0..w4 {
            fl4.add(k).write(f_start);
        }
        for i in w4..15 * w4 {
            fl4.add(i).write(f_mid);
        }
        for k in 0..w4 {
            fl4.add(15 * w4 + k).write(f_end);
        }
        let patch = fl4.cast::<u32>().add(last * w + n);
        patch.write(patch.read() | u32::from(CHUNK_END));
        let last_dst = p4.add(16 * w4).cast::<u32>();
        last_dst.write(64 * (last as u32));
        core::ptr::write_bytes(last_dst.add(1), 0, 15);
    }
}

/// Extract `n` whole-chunk CVs from `Params<W>.h` and 1 partial-chunk CV from
/// `Params<W>.snap` into `out` (compact single non-generic readback).
#[inline(never)]
unsafe fn readback_params_raw(w: usize, h: *const u32, snap: *const u32, n: usize, out: &mut [u8]) {
    // Sound: caller verified `kernel` initialized all `8 * w` words of `h` and `snap`,
    // `n < w`, and `out.len() >= (n + 1) * OUT_LEN`.
    unsafe {
        for lane in 0..=n {
            let src = if lane < n { h } else { snap };
            let dst = out.as_mut_ptr().add(lane * OUT_LEN);
            for i in 0..8 {
                let bytes = src.add(i * w + lane).read().to_le_bytes();
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst.add(4 * i), 4);
            }
        }
    }
}

/// The chaining values of `whole.len()` whole chunks and one partial chunk
/// after them (1 to CHUNK_LEN - 1 bytes), at `counter` and the counters
/// after it, into `out`, `(whole.len() + 1) * OUT_LEN` bytes. Requires 1 to
/// `W - 1` whole chunks.
///
/// Precondition: the live chunk counters `counter..=counter + whole.len()`
/// fit in `u64` (checked in debug builds); unused lanes past `whole.len()`
/// wrap harmlessly and their outputs are discarded.
/// Unsafe: caller guarantees CPU support for `kernel`.
unsafe fn hash_chunks_with_partial<const W: usize>(
    kernel: unsafe extern "sysv64" fn(*mut Params<W>),
    whole: &[&[u8; CHUNK_LEN]],
    partial: &[u8],
    key: &CVWords,
    counter: u64,
    flags: u8,
    out: &mut [u8],
) {
    use core::mem::MaybeUninit;
    let n = whole.len();
    assert!((1..W).contains(&n) && (1..CHUNK_LEN).contains(&partial.len()) && out.len() >= (n + 1) * OUT_LEN);
    // Debug-only: callers keep live chunk counters below 2^54 (BLAKE3's message limit); release pays nothing to re-check.
    debug_assert!(counter.checked_add(n as u64).is_some(), "live chunk counters must fit in u64");

    // The partial chunk zero-padded to a whole one, so its lane reads
    // within bounds after its last block; the lanes past it read it too.
    let mut padded = MaybeUninit::<[u8; CHUNK_LEN]>::uninit();
    let padded_ptr = padded.as_mut_ptr().cast::<u8>();
    // Sound: `partial.len() < CHUNK_LEN`; copies `partial` and zeroes the remaining tail once without double-writing.
    unsafe {
        core::ptr::copy_nonoverlapping(partial.as_ptr(), padded_ptr, partial.len());
        core::ptr::write_bytes(padded_ptr.add(partial.len()), 0, CHUNK_LEN - partial.len());
    }

    let last = partial.len().div_ceil(BLOCK_LEN) - 1;
    let last_len = (partial.len() - BLOCK_LEN * last) as u32;

    let mut p_slot = MaybeUninit::<Params<W>>::uninit();
    let p = p_slot.as_mut_ptr();
    // Sound: `p` points to aligned `MaybeUninit<Params<W>>` whose field layout is checked
    // at compile time by `assert_params_layout!`; `fill_params_raw` initializes every input
    // field before `kernel(p)`, and `kernel(p)` initializes `h` and `snap` before `readback_params_raw`.
    unsafe {
        fill_params_raw(W, p.cast::<u8>(), whole, padded_ptr.cast_const(), key, counter, u32::from(flags), last, last_len);
        crate::ran_kernel(kernel as *const ());
        kernel(p);
        readback_params_raw(W, (&raw const (*p).h).cast::<u32>(), (&raw const (*p).snap).cast::<u32>(), n, out);
    }
}

/// The lanes of the one pass that hashes `whole` whole chunks with a
/// partial one of `partial` bytes after them, where the pass costs less
/// than the partial chunk's blocks after the whole ones:
/// - 3 whole chunks in 4 lanes on SSE4.1/AVX2, and on AVX-512 horizontal zmm
///   (all partials on wide AVX-512 such as Zen 5, > 1 block on non-wide AVX-512
///   such as Ice Lake and Zen 4);
/// - 2 whole chunks in 4 lanes on AVX-512 horizontal zmm (> 4 blocks so
///   cold-cache 2177..2304 B on Zen 4 and Ryzen 9700X stay regression-free);
/// - 6 or 7 whole chunks (or 5 with > 5 partial blocks) in 8 lanes on AVX2;
///   5..=7 whole chunks (or 4 past 13 blocks so cold-cache 4470 B on Ryzen
///   9700X and Ice Lake stays regression-free) in 8 lanes on AVX-512;
/// - 9..=15 whole chunks (all partials on wide AVX-512, > 9 blocks on non-wide
///   AVX-512) and 8 whole chunks (> 2 blocks on wide AVX-512) in 16 lanes on
///   AVX-512.
/// One whole chunk plus a partial chunk of two blocks or more is handled
/// earlier by `pair::takes`.
#[inline]
pub(crate) fn spare_lane(platform: Platform, whole: usize, partial: usize) -> Option<usize> {
    spare_lane_for(platform, crate::platform::wide_avx512(), whole, partial)
}

#[inline]
pub(crate) fn spare_lane_for(platform: Platform, wide: bool, whole: usize, partial: usize) -> Option<usize> {
    match (platform, whole) {
        (Platform::SSE41 | Platform::AVX2, 3) => Some(4),
        (Platform::AVX2, 6..=7) => Some(8),
        (Platform::AVX2, 5) if partial > 5 * BLOCK_LEN => Some(8),
        (Platform::AVX512, 2) if partial > 4 * BLOCK_LEN => Some(4),
        (Platform::AVX512, 3) if wide || partial > BLOCK_LEN => Some(4),
        (Platform::AVX512, 5..=7) => Some(8),
        (Platform::AVX512, 4) if partial > 13 * BLOCK_LEN => Some(8),
        (Platform::AVX512, 9..=15) if wide || partial > 9 * BLOCK_LEN => Some(16),
        (Platform::AVX512, 8) if wide && partial > 2 * BLOCK_LEN => Some(16),
        _ => None,
    }
}

/// Hash `whole` chunks plus a non-empty `partial` chunk in one spare-lane pass
/// when [`spare_lane`] selects one for `platform`, returning `true` if handled.
#[inline]
pub(crate) fn try_hash_chunks_with_partial(
    platform: Platform,
    whole: &[&[u8; CHUNK_LEN]],
    partial: &[u8],
    key: &CVWords,
    counter: u64,
    flags: u8,
    out: &mut [u8],
) -> bool {
    if partial.is_empty() {
        return false;
    }
    let Some(lanes) = spare_lane(platform, whole.len(), partial.len()) else {
        return false;
    };
    // Sound: `spare_lane` admits each width only on a platform whose CPU
    // supplies the matching SSE4.1, AVX2, or AVX-512F+VL instructions.
    unsafe {
        match (platform, lanes) {
            (Platform::AVX512, 4) => hash_chunks_with_partial_avx512_4(whole, partial, key, counter, flags, out),
            (Platform::AVX512, 8) => hash_chunks_with_partial_avx512_8(whole, partial, key, counter, flags, out),
            (Platform::AVX512, 16) => hash_chunks_with_partial_avx512_16(whole, partial, key, counter, flags, out),
            (Platform::SSE41 | Platform::AVX2, 4) => hash_chunks_with_partial_sse41(whole, partial, key, counter, flags, out),
            (Platform::AVX2, 8) => hash_chunks_with_partial_avx2(whole, partial, key, counter, flags, out),
            _ => unreachable!("spare_lane returned unexpected ({platform:?}, {lanes})"),
        }
    }
    true
}

/// [`hash_chunks_with_partial`] on four lanes: 1 to 3 whole chunks.
/// Unsafe: the CPU must have SSE4.1.
#[inline(never)]
pub unsafe fn hash_chunks_with_partial_sse41(whole: &[&[u8; CHUNK_LEN]], partial: &[u8], key: &CVWords, counter: u64, flags: u8, out: &mut [u8]) {
    // Sound: caller guarantees SSE4.1 support.
    unsafe { hash_chunks_with_partial::<4>(blake3_servil_partial_sse41, whole, partial, key, counter, flags, out) }
}

/// [`hash_chunks_with_partial`] on eight lanes: 1 to 7 whole chunks.
/// Unsafe: the CPU must have AVX2.
#[inline(never)]
pub unsafe fn hash_chunks_with_partial_avx2(whole: &[&[u8; CHUNK_LEN]], partial: &[u8], key: &CVWords, counter: u64, flags: u8, out: &mut [u8]) {
    // Sound: caller guarantees AVX2 support.
    unsafe { hash_chunks_with_partial::<8>(blake3_servil_partial_avx2, whole, partial, key, counter, flags, out) }
}

/// [`hash_chunks_with_partial`] on four EVEX AVX-512VL lanes: 1 to 3 whole chunks.
/// Unsafe: the CPU must have AVX-512F and AVX-512VL.
#[inline(never)]
pub unsafe fn hash_chunks_with_partial_avx512_4(whole: &[&[u8; CHUNK_LEN]], partial: &[u8], key: &CVWords, counter: u64, flags: u8, out: &mut [u8]) {
    // Sound: caller guarantees AVX-512F+VL support.
    unsafe { hash_chunks_with_partial::<4>(blake3_servil_partial_avx512_4, whole, partial, key, counter, flags, out) }
}

/// [`hash_chunks_with_partial`] on eight EVEX AVX-512VL lanes: 1 to 7 whole chunks.
/// Unsafe: the CPU must have AVX-512F and AVX-512VL.
#[inline(never)]
pub unsafe fn hash_chunks_with_partial_avx512_8(whole: &[&[u8; CHUNK_LEN]], partial: &[u8], key: &CVWords, counter: u64, flags: u8, out: &mut [u8]) {
    // Sound: caller guarantees AVX-512F+VL support.
    unsafe { hash_chunks_with_partial::<8>(blake3_servil_partial_avx512_8, whole, partial, key, counter, flags, out) }
}

/// [`hash_chunks_with_partial`] on sixteen EVEX AVX-512F lanes: 1 to 15 whole chunks.
/// Unsafe: the CPU must have AVX-512F and AVX-512VL.
#[inline(never)]
pub unsafe fn hash_chunks_with_partial_avx512_16(whole: &[&[u8; CHUNK_LEN]], partial: &[u8], key: &CVWords, counter: u64, flags: u8, out: &mut [u8]) {
    // Sound: caller guarantees AVX-512F+VL support.
    unsafe { hash_chunks_with_partial::<16>(blake3_servil_partial_avx512_16, whole, partial, key, counter, flags, out) }
}

/// Exported entry point of the 4-lane SSE4.1 partial-chunk kernel for tests
/// checking non-AVX-512 `compress_chunks_parallel` dispatch.
#[cfg(test)]
pub(crate) fn entry_sse41() -> *const () {
    blake3_servil_partial_sse41 as *const ()
}

#[cfg(test)]
pub(crate) fn entries_avx512() -> [(&'static str, *const ()); 3] {
    [
        ("partial_avx512_4", blake3_servil_partial_avx512_4 as *const ()),
        ("partial_avx512_8", blake3_servil_partial_avx512_8 as *const ()),
        ("partial_avx512_16", blake3_servil_partial_avx512_16 as *const ()),
    ]
}

/// Exported entry point of the 8-lane AVX2 partial-chunk kernel for tests
/// checking exact partial-kernel dispatch boundaries (#557).
#[cfg(test)]
pub(crate) fn entry_avx2() -> *const () {
    blake3_servil_partial_avx2 as *const ()
}

/// Compile-time check that `Params<W>` matches `gen_x86.py`'s exact field
/// offsets and alignment for all three instantiated widths (4, 8, 16) so
/// layout drift fails every build before any assembly kernel can run.
macro_rules! assert_params_layout {
    ($w:expr) => {{
        const W: usize = $w;
        const V: usize = 4 * W;
        assert!(core::mem::align_of::<Params<W>>() == 64);
        assert!(core::mem::offset_of!(Params<W>, msg) == 0);
        assert!(core::mem::offset_of!(Params<W>, key) == 8 * W);
        assert!(core::mem::offset_of!(Params<W>, iv) == 8 * W + 8 * V);
        assert!(core::mem::offset_of!(Params<W>, rot16) == 8 * W + 12 * V);
        assert!(core::mem::offset_of!(Params<W>, rot8) == 8 * W + 13 * V);
        assert!(core::mem::offset_of!(Params<W>, ctr) == 8 * W + 14 * V);
        assert!(core::mem::offset_of!(Params<W>, lens) == 8 * W + 16 * V);
        assert!(core::mem::offset_of!(Params<W>, flags) == 8 * W + 32 * V);
        assert!(core::mem::offset_of!(Params<W>, last) == 8 * W + 48 * V);
        assert!(core::mem::offset_of!(Params<W>, h) == 8 * W + 48 * V + 64);
        assert!(core::mem::offset_of!(Params<W>, snap) == 8 * W + 56 * V + 64);
    }};
}

const _: () = {
    assert_params_layout!(4);
    assert_params_layout!(8);
    assert_params_layout!(16);
};

#[cfg(test)]
mod test {
    use super::*;

    /// The compile-time `assert_params_layout!` checks above enforce
    /// `Params<4/8/16>` at every build; keep a unit test exercising them too.
    #[test]
    fn test_params_layout_is_the_generators() {
        assert_params_layout!(4);
        assert_params_layout!(8);
        assert_params_layout!(16);
    }

    /// Every count of whole chunks each kernel takes, with partial chunks
    /// of every block count (one byte and whole) and at a counter whose low
    /// word carries, against the portable chunk values.
    #[test]
    fn test_partial_kernels_against_portable() {
        let mut input = [0u8; 16 * CHUNK_LEN];
        crate::test::paint_test_input(&mut input);
        let kernels: &[(usize, unsafe fn(&[&[u8; CHUNK_LEN]], &[u8], &CVWords, u64, u8, &mut [u8]), bool)] = &[
            (4, hash_chunks_with_partial_sse41, crate::platform::sse41_detected()),
            (8, hash_chunks_with_partial_avx2, crate::platform::avx2_detected()),
            (4, hash_chunks_with_partial_avx512_4, crate::platform::avx512_detected()),
            (8, hash_chunks_with_partial_avx512_8, crate::platform::avx512_detected()),
            (16, hash_chunks_with_partial_avx512_16, crate::platform::avx512_detected()),
        ];
        for &(w, kernel, present) in kernels {
            if !present {
                continue;
            }
            for whole in 1..w {
                for blocks in 1..=16 {
                    for partial in [64 * blocks - 63, 64 * blocks] {
                        if partial >= CHUNK_LEN {
                            continue;
                        }
                        for counter in [0, (1 << 32) - 2] {
                            let chunks: std::vec::Vec<&[u8; CHUNK_LEN]> = input.chunks_exact(CHUNK_LEN).take(whole).map(|c| c.try_into().unwrap()).collect();
                            let rest = &input[whole * CHUNK_LEN..][..partial];
                            let mut out = [0u8; 16 * OUT_LEN];
                            // Sound: the CPU has the kernel's instructions.
                            unsafe { kernel(&chunks, rest, crate::IV, counter, crate::KEYED_HASH, &mut out) };
                            for (i, chunk) in input[..whole * CHUNK_LEN + partial].chunks(CHUNK_LEN).enumerate() {
                                let mut state = crate::ChunkState::new(crate::IV, counter + i as u64, crate::KEYED_HASH, crate::platform::Platform::SSE41);
                                state.update(chunk);
                                assert_eq!(
                                    &out[i * OUT_LEN..][..OUT_LEN],
                                    &state.output().chaining_value(),
                                    "{w} lanes: {whole} whole, {partial} B partial, counter {counter}, chunk {i}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    /// Unused physical lanes past `whole + 1` must never overflow when all
    /// live chunk counters fit in `u64` (`counter + whole <= u64::MAX`).
    #[test]
    fn test_partial_kernels_near_u64_max_no_dummy_lane_overflow() {
        let mut input = [0u8; 16 * CHUNK_LEN];
        crate::test::paint_test_input(&mut input);
        let kernels: &[(usize, unsafe fn(&[&[u8; CHUNK_LEN]], &[u8], &CVWords, u64, u8, &mut [u8]), bool)] = &[
            (4, hash_chunks_with_partial_sse41, crate::platform::sse41_detected()),
            (8, hash_chunks_with_partial_avx2, crate::platform::avx2_detected()),
            (4, hash_chunks_with_partial_avx512_4, crate::platform::avx512_detected()),
            (8, hash_chunks_with_partial_avx512_8, crate::platform::avx512_detected()),
            (16, hash_chunks_with_partial_avx512_16, crate::platform::avx512_detected()),
        ];
        for &(w, kernel, present) in kernels {
            if !present {
                continue;
            }
            for whole in [1usize, w - 2].into_iter().filter(|&n| (1..w).contains(&n)) {
                let counter = u64::MAX - (whole as u64);
                let chunks: std::vec::Vec<&[u8; CHUNK_LEN]> = input.chunks_exact(CHUNK_LEN).take(whole).map(|c| c.try_into().unwrap()).collect();
                let rest = &input[whole * CHUNK_LEN..][..257];
                let mut out = [0u8; 16 * OUT_LEN];
                // Sound: the CPU has the kernel's instructions.
                unsafe { kernel(&chunks, rest, crate::IV, counter, crate::KEYED_HASH, &mut out) };
                for (i, chunk) in input[..whole * CHUNK_LEN + 257].chunks(CHUNK_LEN).enumerate() {
                    let mut state = crate::ChunkState::new(crate::IV, counter + i as u64, crate::KEYED_HASH, crate::platform::Platform::SSE41);
                    state.update(chunk);
                    assert_eq!(&out[i * OUT_LEN..][..OUT_LEN], &state.output().chaining_value(), "w={w}, whole={whole}, chunk={i}");
                }
            }
        }
    }
}
