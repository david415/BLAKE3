//! Direct-load SIMD kernels for contiguous `Packed<16>`, `Packed<32>`, and `Packed<64>`
//! batches across AVX-512, AVX2, Apple/AArch64 SME2, and AArch64 NEON `8+3`
//! (#501, #583, #639).
//!
//! Full groups read contiguous messages without expanding them to blocks.
//! Ordinary hashes write 32 bytes; counter-tweaked calls can truncate to 16.
//! On AArch64 NEON, `8..=10`-message remainders also finish in one 11-lane call
//! — in place over the final 11 messages when a prior group already ran
//! (`done > 0`, zero scratch and zero copies), or via an out-of-line
//! size-matched `[[u8; N]; 11]` input scratch (`176`/`352`/`704` B) and
//! `[[u8; OUT]; 11]` output scratch for a lone `8..=10`-message batch (#583).
//!
//! Fixed-input counter ranges, sequential 32-byte batches, iterated 16-byte
//! hash chains, and Merkle path/forest walkers live in [`crate::ffi_tweak`].

use crate::{CHUNK_END, CHUNK_START, CVWords, OUT_LEN, ROOT, platform::Platform};

/// Bit 8 of `root_flags` requests 16-byte truncated digests (`OUT == 16`).
#[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(dead_code))]
pub(crate) const PACKED_TRUNC16_BIT: u32 = 0x100;

/// Minimum AArch64 NEON remainder count hashed by padding into one 11-lane
/// `blake3_servil_neon_p11_packed{16,32,64}` call instead of expanding into a
/// 1 KiB block buffer and calling the `p8`/`p9`/`pn10` parent plans (#583).
///
/// Measured on Apple M6 (`mac-m6-timing`, `on_this_core()`, `Mode::Keyed`,
/// min of 9 x 20k warm calls, ns/call; jobs
/// `20261128T002745Z-john-example-blincs583586-{base3,cand3}`):
/// - `w = 7` / `18` are faster unpadded on `p7` (`Packed<32>`: `120.3` vs
///   `128.1 ns`, `242.2` vs `255.2 ns`), so padding starts at `8`.
/// - `w = 8..=10`: `Packed<16>` `139.0..146.1 -> 126.0..131.4 ns` (-6.9%..-13.3%),
///   `Packed<32>` `141.4..149.7 -> 128.3..130.0 ns` (-9.3%..-13.2%).
/// - `w = 19..=21`: `Packed<16>` `251.2..265.2 -> 244.0..245.1 ns` (-2.9%..-7.6%),
///   `Packed<32>` `258.0..275.5 -> 253.4..257.0 ns` (-1.4%..-6.7%).
///
/// Re-measuring the earlier inlined fixed-528-byte scratch (`67bf3eb6`, job
/// `20261128T034802Z-john-example-blincs586`) showed `+4.3..+8.5 ns` overhead
/// on tails and `+384 B` on `many::hash_packed`'s common frame. When a prior
/// group already ran (`done > 0`), at least 11 contiguous messages exist in
/// place, so the tail re-runs the final 11 slots directly (overlapping
/// `11 - rem` already-computed slots) with zero scratch or copies; only a lone
/// `8..=10` batch uses the out-of-line size-matched `packed_tail::<N, 11>`
/// (`[[0u8; N]; 11]`) scratch.
#[cfg(target_arch = "aarch64")]
const NEON_PACKED_PAD_MIN: usize = 8;

/// Minimum remainder for per-lane tweaked NEON `8+3` padding (beats serial
/// scalar `compress_in_place` from 3 lanes up).
#[cfg(target_arch = "aarch64")]
pub(crate) const NEON_TWEAK_PAD_MIN: usize = 3;

/// Minimum x86-64 AVX-512 / AVX2 remainder padded directly into a packed SIMD
/// kernel (`32`/`16`-lane AVX-512 or `8`-lane AVX2) rather than falling back to
/// `hash_packed_expand` (`Block::ZERO` + `output8`/`output16` descriptors;
/// measured on EPYC 9255 / Ice Lake / Zen 3 at `-22%..-56%` faster).
#[cfg(target_arch = "x86_64")]
pub(crate) const X86_PACKED_PAD_MIN: usize = 3;

/// Minimum remainder for zero-copy in-place overlapping 8-lane AVX2 tail when
/// `done > 0` (beats 2 serial calls on Zen 3 for `N = 18 = 16 + 2`).
#[cfg(target_arch = "x86_64")]
pub(crate) const X86_PACKED_OVERLAP_MIN: usize = 2;

#[cfg(target_arch = "x86_64")]
type PackedFn = unsafe extern "sysv64" fn(*const u8, u64, *const u32, u32, *mut u8);
#[cfg(target_arch = "aarch64")]
type PackedFn = unsafe extern "C" fn(*const u8, u64, *const u32, u32, *mut u8);

#[cfg(target_arch = "x86_64")]
type PackedTweakFn = unsafe extern "sysv64" fn(*const u8, u64, *const u32, u32, *mut u8, *const u64);
#[cfg(target_arch = "aarch64")]
type PackedTweakFn = unsafe extern "C" fn(*const u8, u64, *const u32, u32, *mut u8, *const u64);

#[cfg(target_arch = "aarch64")]
#[inline]
fn neon_packed_tweak_kernel(len: usize) -> PackedTweakFn {
    match len {
        16 => ffi_neon::blake3_servil_neon_p11_packed_tweak16,
        32 => ffi_neon::blake3_servil_neon_p11_packed_tweak32,
        64 => ffi_neon::blake3_servil_neon_p11_packed_tweak64,
        _ => unreachable!("asserted tweak len in {{16, 32, 64}}"),
    }
}

#[cfg(target_arch = "aarch64")]
#[inline]
fn neon_packed_kernel(len: usize) -> PackedFn {
    match len {
        16 => ffi_neon::blake3_servil_neon_p11_packed16,
        32 => ffi_neon::blake3_servil_neon_p11_packed32,
        64 => ffi_neon::blake3_servil_neon_p11_packed64,
        _ => unreachable!("asserted len in {{16, 32, 64}}"),
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
std::thread_local! {
    /// When `Some`, records `(inputs_ptr, outputs_ptr, groups)` for each NEON
    /// packed FFI invocation on this thread, letting tests distinguish in-place
    /// tails from stack-scratch tails without growing during unrelated tests.
    static NEON_PACKED_CALLS: core::cell::RefCell<Option<std::vec::Vec<(usize, usize, u64)>>> = const { core::cell::RefCell::new(None) };
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn call_neon_packed(kernel: PackedFn, inputs: *const u8, groups: u64, key: *const u32, root_flags: u32, outputs: *mut u8) {
    crate::ran_kernel(kernel as *const ());
    #[cfg(test)]
    let _ = NEON_PACKED_CALLS.try_with(|c| {
        if let Some(log) = c.borrow_mut().as_mut() {
            log.push((inputs as usize, outputs as usize, groups));
        }
    });
    // Sound: forwarded from caller's `unsafe fn` contract (`11 * groups * len`
    // readable input bytes and `11 * groups` writable 32-byte output slots).
    unsafe {
        kernel(inputs, groups, key, root_flags, outputs);
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn avx512_packed_tweak_x32_kernel(len: usize) -> PackedTweakFn {
    match len {
        16 => ffi_x86::blake3_servil_avx512_packed_tweak16_x32,
        32 => ffi_x86::blake3_servil_avx512_packed_tweak32_x32,
        64 => ffi_x86::blake3_servil_avx512_packed_tweak64_x32,
        _ => unreachable!("asserted tweak len in {{16, 32, 64}}"),
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn avx512_packed_tweak_kernel(len: usize) -> PackedTweakFn {
    match len {
        16 => ffi_x86::blake3_servil_avx512_packed_tweak16,
        32 => ffi_x86::blake3_servil_avx512_packed_tweak32,
        64 => ffi_x86::blake3_servil_avx512_packed_tweak64,
        _ => unreachable!("asserted tweak len in {{16, 32, 64}}"),
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn avx2_packed_tweak_p9_kernel(len: usize) -> PackedTweakFn {
    match len {
        16 => ffi_x86::blake3_servil_avx2_packed_tweak16_p9,
        32 => ffi_x86::blake3_servil_avx2_packed_tweak32_p9,
        64 => ffi_x86::blake3_servil_avx2_packed_tweak64_p9,
        _ => unreachable!("asserted tweak len in {{16, 32, 64}}"),
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn avx2_packed_tweak_kernel(len: usize) -> PackedTweakFn {
    match len {
        16 => ffi_x86::blake3_servil_avx2_packed_tweak16,
        32 => ffi_x86::blake3_servil_avx2_packed_tweak32,
        64 => ffi_x86::blake3_servil_avx2_packed_tweak64,
        _ => unreachable!("asserted tweak len in {{16, 32, 64}}"),
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn avx512_packed_x32_kernel(len: usize) -> PackedFn {
    match len {
        16 => ffi_x86::blake3_servil_avx512_packed16_x32,
        32 => ffi_x86::blake3_servil_avx512_packed32_x32,
        64 => ffi_x86::blake3_servil_avx512_packed64_x32,
        _ => unreachable!("asserted len in {{16, 32, 64}}"),
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn avx512_packed_kernel(len: usize) -> PackedFn {
    match len {
        16 => ffi_x86::blake3_servil_avx512_packed16,
        32 => ffi_x86::blake3_servil_avx512_packed32,
        64 => ffi_x86::blake3_servil_avx512_packed64,
        _ => unreachable!("asserted len in {{16, 32, 64}}"),
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn avx2_packed_kernel(len: usize) -> PackedFn {
    match len {
        16 => ffi_x86::blake3_servil_avx2_packed16,
        32 => ffi_x86::blake3_servil_avx2_packed32,
        _ => unreachable!("asserted len in {{16, 32}}"),
    }
}

/// Out-of-line padded one-group tail for per-lane tweaked packed SIMD kernels
/// (`W = 11` on AArch64 NEON; `W` in `{8, 16, 32}` on x86-64 AVX2/AVX-512).
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[inline(never)]
fn packed_tweak_tail<const N: usize, const OUT: usize, const W: usize>(
    kernel: PackedTweakFn,
    input: &[u8],
    counters: &[u64],
    key: &CVWords,
    root_flags: u32,
    outputs: &mut [[u8; OUT]],
) {
    const { assert!(N == 16 || N == 32 || N == 64, "tweak messages are 16, 32, or 64 bytes") };
    const { assert!(OUT == 16 || OUT == 32, "packed outputs are 16 or 32 bytes") };
    const { assert!(W == 8 || W == 11 || W == 16 || W == 32, "packed tweak tail width is 8, 11, 16, or 32") };
    let rem = outputs.len();
    assert!(rem > 0 && rem < W, "packed tweak tail count must be in 1..{W}");
    assert_eq!(counters.len(), rem, "packed tweak tail counters size mismatch");
    let (chunks, tail) = input.as_chunks::<N>();
    assert!(tail.is_empty() && chunks.len() == rem, "packed tweak tail input size mismatch");
    use core::mem::MaybeUninit;
    let mut pad_in = [MaybeUninit::<[u8; N]>::uninit(); W];
    let mut pad_ctrs = [MaybeUninit::<u64>::uninit(); W];
    pad_in[..rem].write_copy_of_slice(chunks);
    pad_in[rem..].fill(MaybeUninit::new([0; N]));
    pad_ctrs[..rem].write_copy_of_slice(counters);
    pad_ctrs[rem..].fill(MaybeUninit::new(0));
    let mut pad_out = MaybeUninit::<[[u8; OUT]; W]>::uninit();
    crate::ran_kernel(kernel as *const ());
    // Sound: caller verified the target ISA for `kernel` matching `(N, W)`;
    // `pad_in` holds `W` initialized `N`-byte lanes, `pad_ctrs` holds `W`
    // initialized `u64` counters, and `pad_out` holds `W` writable `OUT`-byte
    // slots wholly written by 1 group before reading `[..rem]`.
    unsafe {
        kernel(pad_in.as_ptr().cast(), 1, key.as_ptr(), root_flags, pad_out.as_mut_ptr().cast(), pad_ctrs.as_ptr().cast());
        outputs.copy_from_slice(&pad_out.assume_init_ref()[..rem]);
    }
}

/// Out-of-line padded one-group tail for ordinary packed SIMD kernels
/// (`W = 11` on AArch64 NEON; `W` in `{8, 16}` on x86-64 AVX2/AVX-512).
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[inline(never)]
fn packed_tail<const N: usize, const W: usize>(kernel: PackedFn, input: &[u8], key: &CVWords, root_flags: u32, outputs: &mut [[u8; OUT_LEN]]) {
    const { assert!(N == 16 || N == 32 || N == 64, "packed messages are 16, 32, or 64 bytes") };
    const { assert!(W == 8 || W == 11 || W == 16, "packed tail width is 8, 11, or 16") };
    let rem = outputs.len();
    assert!(rem > 0 && rem < W, "packed tail count must be in 1..{W}");
    let (chunks, tail) = input.as_chunks::<N>();
    assert!(tail.is_empty() && chunks.len() == rem, "packed tail input size mismatch");
    use core::mem::MaybeUninit;
    let mut pad_in = [MaybeUninit::<[u8; N]>::uninit(); W];
    pad_in[..rem].write_copy_of_slice(chunks);
    pad_in[rem..].fill(MaybeUninit::new([0; N]));
    let mut pad_out = MaybeUninit::<[[u8; OUT_LEN]; W]>::uninit();
    // Sound: caller verified the target ISA for `kernel` matching `(N, W)`;
    // `pad_in` holds `W` initialized `N`-byte lanes and `pad_out` holds `W`
    // writable full digests wholly written by 1 group before reading `[..rem]`.
    unsafe {
        #[cfg(target_arch = "aarch64")]
        call_neon_packed(kernel, pad_in.as_ptr().cast(), 1, key.as_ptr(), root_flags, pad_out.as_mut_ptr().cast());
        #[cfg(target_arch = "x86_64")]
        {
            crate::ran_kernel(kernel as *const ());
            kernel(pad_in.as_ptr().cast(), 1, key.as_ptr(), root_flags, pad_out.as_mut_ptr().cast());
        }
        outputs.copy_from_slice(&pad_out.assume_init_ref()[..rem]);
    }
}

/// Shared AArch64 packed-group dispatch ladder (16-lane SME2 -> 11-lane NEON
/// -> overlapping or padded 11-lane NEON tail), monomorphized over the
/// plain and per-lane-counter kernels.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
pub(crate) fn run_packed_aarch64<const OUT: usize>(
    outputs: &mut [[u8; OUT]],
    platform: Platform,
    pad_min: usize,
    mut run_sme2: impl FnMut(&mut [[u8; OUT]], usize) -> bool,
    mut run_neon: impl FnMut(&mut [[u8; OUT]], usize, usize),
    mut pad_neon: impl FnMut(&mut [[u8; OUT]]),
) -> usize {
    let total = outputs.len();
    let mut done = 0usize;
    if matches!(platform, Platform::SME2) {
        let groups = total / 16;
        if groups > 0 && run_sme2(outputs, groups) {
            done += groups * 16;
        }
    }
    if matches!(platform, Platform::NEON | Platform::SME2) {
        let rem = total - done;
        let groups = rem / 11;
        if groups > 0 {
            run_neon(outputs, done, groups);
            done += groups * 11;
        }
        let rem = total - done;
        if rem >= pad_min {
            if done > 0 {
                run_neon(outputs, total - 11, 1);
            } else {
                pad_neon(outputs);
            }
            done += rem;
        }
    }
    done
}

/// Shared x86-64 packed-group dispatch ladder (AVX-512 32 -> 16 -> AVX2 8,
/// with overlapping or padded tails), monomorphized over the plain,
/// per-lane-counter, and iterated-chain kernels.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub(crate) fn run_packed_x86<const OUT: usize>(
    outputs: &mut [[u8; OUT]],
    platform: Platform,
    wide: bool,
    allow_avx2: bool,
    mut run32: impl FnMut(&mut [[u8; OUT]], usize, usize),
    pad32: Option<impl FnOnce(&mut [[u8; OUT]])>,
    mut run16: impl FnMut(&mut [[u8; OUT]], usize, usize),
    mut pad16: impl FnMut(&mut [[u8; OUT]]),
    mut run8: impl FnMut(&mut [[u8; OUT]], usize, usize),
    mut pad8: impl FnMut(&mut [[u8; OUT]]),
) -> usize {
    let total = outputs.len();
    let mut done = 0usize;
    if matches!(platform, Platform::AVX512) {
        let groups32 = total / 32;
        if groups32 > 0 {
            run32(outputs, 0, groups32);
            done += groups32 * 32;
        }
        let rem = total - done;
        // Reuse a hot x32 kernel by overlapping the last group. Only the
        // counter-tweaked and chain paths also pad a lone 17..=31-lane batch.
        if wide && rem >= 17 {
            if done > 0 {
                run32(outputs, total - 32, 1);
                return total;
            }
            if let Some(pad) = pad32 {
                pad(outputs);
                return total;
            }
        }
        let rem = total - done;
        let groups = rem / 16;
        if groups > 0 {
            run16(outputs, done, groups);
            done += groups * 16;
        }
        let rem = total - done;
        // On wide AVX-512 (Zen 5), 16-lane AVX-512 beats AVX2 and `output16`
        // for `rem in 3..=15`; on !wide (Ice Lake), `rem in 9..=15` uses
        // 16-lane AVX-512 while `3..=8` falls through to 8-lane AVX2.
        if rem >= X86_PACKED_PAD_MIN && (wide || rem >= 9) {
            if done > 0 {
                run16(outputs, total - 16, 1);
            } else {
                pad16(outputs);
            }
            done += rem;
        }
    }
    if matches!(platform, Platform::AVX2 | Platform::AVX512) && allow_avx2 {
        let rem = total - done;
        let groups = rem / 8;
        if groups > 0 {
            run8(outputs, done, groups);
            done += groups * 8;
        }
        let rem = total - done;
        let min_pad = if done > 0 { X86_PACKED_OVERLAP_MIN } else { X86_PACKED_PAD_MIN };
        if rem >= min_pad {
            if done > 0 {
                run8(outputs, total - 8, 1);
            } else {
                pad8(outputs);
            }
            done += rem;
        }
    }
    done
}

/// Hash full SIMD groups (and padded or overlapping remainders on x86-64
/// AVX-512/AVX2, AArch64 SME2/NEON, RISC-V RVV, and Cortex-M55 Helium MVE) of
/// `len`-byte packed messages (`len` in `{16, 32, 64}`),
/// returning the number of messages hashed.
#[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(unused_variables, unused_mut))]
pub(crate) fn hash_packed_groups(input: &[u8], len: usize, key: &CVWords, flags: u8, outputs: &mut [[u8; OUT_LEN]], platform: Platform) -> usize {
    assert!(matches!(len, 16 | 32 | 64), "packed messages are 16, 32, or 64 bytes, not {len}");
    assert_eq!(input.len(), len.checked_mul(outputs.len()).expect("packed input size overflow"), "packed input length must equal len * outputs.len()");
    let root_flags = flags | CHUNK_START | CHUNK_END | ROOT;

    #[cfg(target_arch = "aarch64")]
    {
        let root_flags = u32::from(root_flags);
        run_packed_aarch64(
            outputs,
            platform,
            NEON_PACKED_PAD_MIN,
            |outputs, groups| {
                let kernel: unsafe extern "C" fn(*const u8, *const u32, u32, *mut u8, u64) -> u64 = match len {
                    16 => ffi_sme2::blake3_servil_sme2_packed16,
                    32 => ffi_sme2::blake3_servil_sme2_packed32,
                    64 => ffi_sme2::blake3_servil_sme2_packed64,
                    _ => unreachable!("asserted len in {{16, 32, 64}}"),
                };
                // Sound: `Platform::SME2` verified SME2; `input` and `outputs` cover `16 * groups` lanes.
                // The kernel verifies SVL == 16 via `rdsvl` before touching ZA/streaming state.
                let svl = unsafe { kernel(input.as_ptr(), key.as_ptr(), root_flags, outputs.as_mut_ptr().cast(), groups as u64) };
                if svl == 16 {
                    crate::ran_kernel(kernel as *const ());
                    true
                } else {
                    false
                }
            },
            |outputs, start, groups| {
                let kernel = neon_packed_kernel(len);
                // Sound: AArch64 NEON is mandatory on `Platform::NEON`/`SME2`; slices cover `11 * groups` lanes from `start`.
                unsafe {
                    call_neon_packed(kernel, input[start * len..].as_ptr(), groups as u64, key.as_ptr(), root_flags, outputs[start..].as_mut_ptr().cast());
                }
            },
            |outputs| {
                let kernel = neon_packed_kernel(len);
                match len {
                    16 => packed_tail::<16, 11>(kernel, input, key, root_flags, outputs),
                    32 => packed_tail::<32, 11>(kernel, input, key, root_flags, outputs),
                    64 => packed_tail::<64, 11>(kernel, input, key, root_flags, outputs),
                    _ => unreachable!("asserted len in {{16, 32, 64}}"),
                }
            },
        )
    }

    #[cfg(not(target_arch = "aarch64"))]
    {
        let mut done = 0usize;

        #[cfg(target_arch = "x86_64")]
        {
            done += hash_packed_groups_x86(input, len, key, root_flags, outputs, platform, crate::platform::wide_avx512());
        }

        #[cfg(target_arch = "riscv64")]
        if matches!(platform, Platform::RiscvZve32x | Platform::RiscvZvkb) {
            // Sound: `Platform::RiscvZve32x`/`RiscvZvkb` verified RVV (+Zvkb) and VLEN >= 128.
            done += unsafe { crate::riscv::hash_packed_rvv(input, len, key, root_flags, outputs, matches!(platform, Platform::RiscvZvkb)) };
        }

        #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
        {
            done += crate::cortex_m::hash_packed_mve(input, len, key, root_flags, outputs);
        }

        done
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn hash_packed_groups_x86(input: &[u8], len: usize, key: &CVWords, root_flags: u8, outputs: &mut [[u8; OUT_LEN]], platform: Platform, wide: bool) -> usize {
    let root_flags = u32::from(root_flags);
    // For 64-byte messages, AVX2 `output8` beats an 8-lane packed64 kernel (#639).
    run_packed_x86(
        outputs,
        platform,
        wide,
        len != crate::BLOCK_LEN,
        |outputs, start, groups| {
            let kernel = avx512_packed_x32_kernel(len);
            crate::ran_kernel_width(kernel as *const (), groups * 32);
            // Sound: `Platform::AVX512` verified AVX-512F+VL; slices cover `32 * groups` lanes from `start`.
            unsafe { kernel(input[start * len..].as_ptr(), groups as u64, key.as_ptr(), root_flags, outputs[start..].as_mut_ptr().cast()) };
        },
        None::<fn(&mut [[u8; OUT_LEN]])>,
        |outputs, start, groups| {
            let kernel = avx512_packed_kernel(len);
            crate::ran_kernel_width(kernel as *const (), groups * 16);
            // Sound: `Platform::AVX512` verified AVX-512F+VL; slices cover `16 * groups` lanes from `start`.
            unsafe { kernel(input[start * len..].as_ptr(), groups as u64, key.as_ptr(), root_flags, outputs[start..].as_mut_ptr().cast()) };
        },
        |outputs| {
            let kernel = avx512_packed_kernel(len);
            match len {
                16 => packed_tail::<16, 16>(kernel, input, key, root_flags, outputs),
                32 => packed_tail::<32, 16>(kernel, input, key, root_flags, outputs),
                64 => packed_tail::<64, 16>(kernel, input, key, root_flags, outputs),
                _ => unreachable!("asserted len in {{16, 32, 64}}"),
            }
        },
        |outputs, start, groups| {
            let kernel = avx2_packed_kernel(len);
            crate::ran_kernel(kernel as *const ());
            // Sound: `Platform::AVX2`/`AVX512` guarantees AVX2; slices cover `8 * groups` lanes from `start`.
            unsafe { kernel(input[start * len..].as_ptr(), groups as u64, key.as_ptr(), root_flags, outputs[start..].as_mut_ptr().cast()) };
        },
        |outputs| {
            let kernel = avx2_packed_kernel(len);
            match len {
                16 => packed_tail::<16, 8>(kernel, input, key, root_flags, outputs),
                32 => packed_tail::<32, 8>(kernel, input, key, root_flags, outputs),
                _ => unreachable!("asserted len in {{16, 32}}"),
            }
        },
    )
}

/// Compress one single-block (`0..=64` B) message at `counter` on `platform`,
/// writing the first `OUT` (`16` or `32`) digest bytes.
#[inline]
pub(crate) fn compress_one_at<const OUT: usize>(input: &[u8], counter: u64, key: &CVWords, flags: u8, platform: Platform) -> [u8; OUT] {
    // cv_prefix checks OUT at compile time.
    assert!(input.len() <= crate::BLOCK_LEN, "single-block input must be <= 64 bytes, got {}", input.len());
    let mut block = [0u8; crate::BLOCK_LEN];
    block[..input.len()].copy_from_slice(input);
    let mut cv = *key;
    platform.compress_in_place(&mut cv, &block, u8::try_from(input.len()).expect("len <= 64"), counter, flags | CHUNK_START | CHUNK_END | ROOT);
    cv_prefix(&cv)
}

// The first OUT bytes in little-endian order.
#[inline(always)]
fn cv_prefix<const OUT: usize>(cv: &CVWords) -> [u8; OUT] {
    const { assert!(OUT == 16 || OUT == 32, "compress_one_at outputs are 16 or 32 bytes") };
    let mut out = [0u8; OUT];
    for (dst, &w) in out.chunks_exact_mut(4).zip(cv.iter()) {
        dst.copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// Hash full SIMD groups (and padded or overlapping remainders on x86-64
/// AVX-512/AVX2, AArch64 SME2/NEON, and Cortex-M55 Helium MVE) of `len`-byte
/// packed messages (`len` in `{16, 32, 64}`) with per-lane 64-bit
/// `counters`, returning the number of messages hashed.
#[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(unused_variables, unused_mut))]
pub(crate) fn hash_packed_tweak_groups<const OUT: usize>(
    input: &[u8],
    len: usize,
    counters: &[u64],
    key: &CVWords,
    flags: u8,
    outputs: &mut [[u8; OUT]],
    platform: Platform,
) -> usize {
    const { assert!(OUT == 16 || OUT == 32, "packed outputs are 16 or 32 bytes") };
    assert!(matches!(len, 16 | 32 | 64), "packed tweak messages are 16, 32, or 64 bytes, not {len}");
    assert_eq!(counters.len(), outputs.len(), "counters length must match outputs length");
    assert_eq!(input.len(), len.checked_mul(outputs.len()).expect("packed input size overflow"), "packed input length must equal len * outputs.len()");
    let out_bit = if OUT == 16 { PACKED_TRUNC16_BIT } else { 0 };
    let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT) | out_bit;

    #[cfg(target_arch = "aarch64")]
    {
        let mut done = 0usize;
        if matches!(platform, Platform::SME2) && len == 64 {
            let g19 = outputs.len() / 19;
            if g19 >= 4 {
                // Sound: `Platform::SME2` verified SME2; slices cover `19 * g19` lanes.
                // Kernel verifies SVL == 16 and TPIDR2_EL0 before entering streaming mode.
                let svl = unsafe {
                    ffi_sme2::blake3_servil_sme2_packed_tweak64_h19(
                        input.as_ptr(),
                        key.as_ptr(),
                        root_flags,
                        outputs.as_mut_ptr().cast(),
                        g19 as u64,
                        counters.as_ptr(),
                    )
                };
                if svl == 16 {
                    crate::ran_kernel(ffi_sme2::blake3_servil_sme2_packed_tweak64_h19 as *const ());
                    done = g19 * 19;
                }
            }
        }
        let rem_in = &input[done * len..];
        let rem_ctrs = &counters[done..];
        let rem_out = &mut outputs[done..];
        done + run_packed_aarch64(
            rem_out,
            platform,
            NEON_TWEAK_PAD_MIN,
            |outputs, groups| {
                let kernel: unsafe extern "C" fn(*const u8, *const u32, u32, *mut u8, u64, *const u64) -> u64 = match len {
                    16 => ffi_sme2::blake3_servil_sme2_packed_tweak16,
                    32 => ffi_sme2::blake3_servil_sme2_packed_tweak32,
                    64 => ffi_sme2::blake3_servil_sme2_packed_tweak64,
                    _ => unreachable!("asserted len in {{16, 32, 64}}"),
                };
                // Sound: `Platform::SME2` verified SME2; slices cover `16 * groups` lanes.
                // The kernel verifies SVL == 16 via `rdsvl` before touching ZA/streaming state.
                let svl = unsafe { kernel(rem_in.as_ptr(), key.as_ptr(), root_flags, outputs.as_mut_ptr().cast(), groups as u64, rem_ctrs.as_ptr()) };
                if svl == 16 {
                    crate::ran_kernel(kernel as *const ());
                    true
                } else {
                    false
                }
            },
            |outputs, start, groups| {
                let kernel = neon_packed_tweak_kernel(len);
                crate::ran_kernel(kernel as *const ());
                // Sound: AArch64 NEON is mandatory on `Platform::NEON`/`SME2`; slices cover `11 * groups` lanes from `start`.
                unsafe {
                    kernel(
                        rem_in[start * len..].as_ptr(),
                        groups as u64,
                        key.as_ptr(),
                        root_flags,
                        outputs[start..].as_mut_ptr().cast(),
                        rem_ctrs[start..].as_ptr(),
                    );
                }
            },
            |outputs| {
                let kernel = neon_packed_tweak_kernel(len);
                match len {
                    16 => packed_tweak_tail::<16, OUT, 11>(kernel, rem_in, rem_ctrs, key, root_flags, outputs),
                    32 => packed_tweak_tail::<32, OUT, 11>(kernel, rem_in, rem_ctrs, key, root_flags, outputs),
                    64 => packed_tweak_tail::<64, OUT, 11>(kernel, rem_in, rem_ctrs, key, root_flags, outputs),
                    _ => unreachable!("asserted len in {{16, 32, 64}}"),
                }
            },
        )
    }

    #[cfg(not(target_arch = "aarch64"))]
    {
        let mut done = 0usize;

        #[cfg(target_arch = "x86_64")]
        {
            done += hash_packed_tweak_groups_x86::<OUT>(input, len, counters, key, root_flags, outputs, platform, crate::platform::wide_avx512());
        }

        #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
        if OUT <= 32 {
            done += crate::cortex_m::hash_packed_tweak_mve::<OUT>(input, len, counters, key, flags | CHUNK_START | CHUNK_END | ROOT, outputs);
        }

        done
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn hash_packed_tweak_groups_x86<const OUT: usize>(
    input: &[u8],
    len: usize,
    counters: &[u64],
    key: &CVWords,
    root_flags: u32,
    outputs: &mut [[u8; OUT]],
    platform: Platform,
    wide: bool,
) -> usize {
    let mut pre_done = 0usize;
    if matches!(platform, Platform::AVX2) {
        let g9 = avx2_p9_groups(outputs.len());
        if g9 > 0 {
            let kernel = avx2_packed_tweak_p9_kernel(len);
            crate::ran_kernel(kernel as *const ());
            // Sound: `Platform::AVX2` verified AVX2; slices cover `9 * g9` lanes.
            unsafe {
                kernel(input.as_ptr(), g9 as u64, key.as_ptr(), root_flags, outputs.as_mut_ptr().cast(), counters.as_ptr());
            }
            pre_done = g9 * 9;
            if pre_done == outputs.len() {
                return pre_done;
            }
        }
    }
    let input = &input[pre_done * len..];
    let counters = &counters[pre_done..];
    let outputs = &mut outputs[pre_done..];
    pre_done
        + run_packed_x86(
            outputs,
            platform,
            wide,
            true,
            |outputs, start, groups| {
                let kernel = avx512_packed_tweak_x32_kernel(len);
                crate::ran_kernel(kernel as *const ());
                // Sound: `Platform::AVX512` verified AVX-512F+VL; slices cover `32 * groups` lanes from `start`.
                unsafe {
                    kernel(
                        input[start * len..].as_ptr(),
                        groups as u64,
                        key.as_ptr(),
                        root_flags,
                        outputs[start..].as_mut_ptr().cast(),
                        counters[start..].as_ptr(),
                    );
                }
            },
            Some(|outputs: &mut [[u8; OUT]]| {
                let kernel = avx512_packed_tweak_x32_kernel(len);
                match len {
                    16 => packed_tweak_tail::<16, OUT, 32>(kernel, input, counters, key, root_flags, outputs),
                    32 => packed_tweak_tail::<32, OUT, 32>(kernel, input, counters, key, root_flags, outputs),
                    64 => packed_tweak_tail::<64, OUT, 32>(kernel, input, counters, key, root_flags, outputs),
                    _ => unreachable!("asserted len in {{16, 32, 64}}"),
                }
            }),
            |outputs, start, groups| {
                let kernel = avx512_packed_tweak_kernel(len);
                crate::ran_kernel(kernel as *const ());
                // Sound: `Platform::AVX512` verified AVX-512F+VL; slices cover `16 * groups` lanes from `start`.
                unsafe {
                    kernel(
                        input[start * len..].as_ptr(),
                        groups as u64,
                        key.as_ptr(),
                        root_flags,
                        outputs[start..].as_mut_ptr().cast(),
                        counters[start..].as_ptr(),
                    );
                }
            },
            |outputs| {
                let kernel = avx512_packed_tweak_kernel(len);
                match len {
                    16 => packed_tweak_tail::<16, OUT, 16>(kernel, input, counters, key, root_flags, outputs),
                    32 => packed_tweak_tail::<32, OUT, 16>(kernel, input, counters, key, root_flags, outputs),
                    64 => packed_tweak_tail::<64, OUT, 16>(kernel, input, counters, key, root_flags, outputs),
                    _ => unreachable!("asserted len in {{16, 32, 64}}"),
                }
            },
            |outputs, start, groups| {
                let kernel = avx2_packed_tweak_kernel(len);
                crate::ran_kernel(kernel as *const ());
                // Sound: `Platform::AVX2`/`AVX512` guarantees AVX2; slices cover `8 * groups` lanes from `start`.
                unsafe {
                    kernel(
                        input[start * len..].as_ptr(),
                        groups as u64,
                        key.as_ptr(),
                        root_flags,
                        outputs[start..].as_mut_ptr().cast(),
                        counters[start..].as_ptr(),
                    );
                }
            },
            |outputs| {
                let kernel = avx2_packed_tweak_kernel(len);
                match len {
                    16 => packed_tweak_tail::<16, OUT, 8>(kernel, input, counters, key, root_flags, outputs),
                    32 => packed_tweak_tail::<32, OUT, 8>(kernel, input, counters, key, root_flags, outputs),
                    64 => packed_tweak_tail::<64, OUT, 8>(kernel, input, counters, key, root_flags, outputs),
                    _ => unreachable!("asserted len in {{16, 32, 64}}"),
                }
            },
        )
}

/// Compress `inputs.len()` fixed-width (`N` in `{16, 32, 64}`) single-block
/// messages with per-lane 64-bit `counters` into `OUT`-byte (`16` or `32`)
/// digests.
pub(crate) fn compress_many_at_on<const N: usize, const OUT: usize>(
    inputs: &[[u8; N]],
    counters: &[u64],
    key: &CVWords,
    flags: u8,
    outputs: &mut [[u8; OUT]],
    platform: Platform,
) {
    const { assert!(N == 16 || N == 32 || N == 64, "compress_many_at width N must be 16, 32, or 64") };
    const { assert!(OUT == 16 || OUT == 32, "compress_many_at output width must be 16 or 32") };
    assert_eq!(inputs.len(), outputs.len(), "inputs and outputs must have the same length");
    assert_eq!(counters.len(), outputs.len(), "counters and outputs must have the same length");
    if outputs.is_empty() {
        return;
    }
    let done = hash_packed_tweak_groups::<OUT>(inputs.as_flattened(), N, counters, key, flags, outputs, platform);
    for i in done..outputs.len() {
        outputs[i] = compress_one_at::<OUT>(&inputs[i], counters[i], key, flags, platform);
    }
}

/// Maximum prefix of `rem` consecutive counters starting at `cur_ctr` whose
/// low 32 bits do not wrap past `u32::MAX`.
#[inline(always)]
pub(crate) fn non_wrap_u32_len(cur_ctr: u64, rem: usize) -> usize {
    let non_wrap = (u64::from(u32::MAX) - (cur_ctr & u64::from(u32::MAX))) + 1;
    rem.min(usize::try_from(non_wrap).unwrap_or(usize::MAX))
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub(crate) fn avx2_p9_groups(n: usize) -> usize {
    // Residue-optimal split into 9-lane (`p9`) + 8-lane (`p8`) groups (Frobenius number 55):
    // whenever `b = (9 - (n % 9)) % 9` satisfies `8 * b <= n`, `9 * ((n - 8*b)/9) + 8 * b == n`
    // with zero scalar tail (keeping exact 8-lane multiples 16/24/32/64 on pure `p8` while
    // packing 1024 as 112*9 + 2*8). For smaller `n`, use `p9` only when it doesn't strand a
    // 1..3 scalar tail on an otherwise 8-lane-divisible or overlapping-8-lane count.
    let b = (9 - (n % 9)) % 9;
    if n >= 8 * b {
        (n - 8 * b) / 9
    } else if n >= 9 && n % 8 != 0 && (n % 9 == 0 || n % 9 >= X86_PACKED_OVERLAP_MIN) {
        n / 9
    } else {
        0
    }
}

/// Zero-input sequential XOF (`block_len == 0`, 64-byte full output blocks)
/// using Round-0-hoisted `xof0` kernels across non-`u32`-wrapping segments.
/// Returns the number of output bytes written (a multiple of `BLOCK_LEN`).
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
pub(crate) fn xof_many_zero_on(cv: &CVWords, start_counter: u64, flags: u8, out: &mut [u8], platform: Platform) -> usize {
    assert_eq!(out.len() % crate::BLOCK_LEN, 0, "whole blocks only");
    let n_blocks = out.len() / crate::BLOCK_LEN;
    #[cfg(target_arch = "x86_64")]
    if !matches!(platform, Platform::AVX2 | Platform::AVX512) {
        return 0;
    }

    let flags32 = u32::from(flags);
    let mut offset = 0usize;
    while offset < n_blocks {
        let cur_ctr = start_counter.wrapping_add(offset as u64);
        let seg_len = non_wrap_u32_len(cur_ctr, n_blocks - offset);
        let seg_out = &mut out[offset * crate::BLOCK_LEN..(offset + seg_len) * crate::BLOCK_LEN];
        let mut done = 0usize;

        #[cfg(target_arch = "x86_64")]
        {
            if matches!(platform, Platform::AVX512) {
                for (w, kernel) in [
                    (32usize, ffi_x86::blake3_servil_avx512_xof0_x32 as unsafe extern "sysv64" fn(u64, u64, *const u32, u32, *mut u8)),
                    (16usize, ffi_x86::blake3_servil_avx512_xof0),
                ] {
                    let g = (seg_len - done) / w;
                    if g > 0 {
                        let ctr = cur_ctr.wrapping_add(done as u64);
                        crate::ran_kernel(kernel as *const ());
                        // Sound: `Platform::AVX512` verified AVX-512F+VL; `seg_out[done*64..]` covers
                        // `w * g` 64-byte slots without `u32` counter wrap.
                        unsafe { kernel(ctr, g as u64, cv.as_ptr(), flags32, seg_out[done * crate::BLOCK_LEN..].as_mut_ptr()) };
                        done += g * w;
                    }
                }
            }
            if matches!(platform, Platform::AVX2 | Platform::AVX512) {
                let g8 = (seg_len - done) / 8;
                if g8 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_xof0 as *const ());
                    // Sound: `Platform::AVX2`/`AVX512` verified AVX2; `seg_out[done*64..]` covers
                    // `8 * g8` 64-byte slots without `u32` wrap.
                    unsafe {
                        ffi_x86::blake3_servil_avx2_xof0(ctr, g8 as u64, cv.as_ptr(), flags32, seg_out[done * crate::BLOCK_LEN..].as_mut_ptr());
                    }
                    done += g8 * 8;
                }
            }
        }

        #[cfg(target_arch = "aarch64")]
        {
            if matches!(platform, Platform::SME2) {
                let g16 = (seg_len - done) / 16;
                if g16 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    // Sound: `Platform::SME2` verified FEAT_SME2; kernel checks SVL == 16 and
                    // TPIDR2_EL0 before entering streaming mode; `seg_out[done*64..]` covers
                    // `16 * g16` 64-byte slots without `u32` wrap.
                    let svl =
                        unsafe { ffi_sme2::blake3_servil_sme2_xof0(ctr, g16 as u64, cv.as_ptr(), flags32, seg_out[done * crate::BLOCK_LEN..].as_mut_ptr()) };
                    if svl == 16 {
                        crate::ran_kernel(ffi_sme2::blake3_servil_sme2_xof0 as *const ());
                        done += g16 * 16;
                    }
                }
            }
            if matches!(platform, Platform::NEON | Platform::SME2) {
                let g11 = (seg_len - done) / 11;
                if g11 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_neon::blake3_servil_neon_p11_xof0 as *const ());
                    // Sound: AArch64 NEON is architectural; `seg_out[done*64..]` covers
                    // `11 * g11` 64-byte slots without `u32` wrap.
                    unsafe {
                        ffi_neon::blake3_servil_neon_p11_xof0(ctr, g11 as u64, cv.as_ptr(), flags32, seg_out[done * crate::BLOCK_LEN..].as_mut_ptr());
                    }
                    done += g11 * 11;
                }
            }
        }

        if offset + seg_len < n_blocks {
            // Crossing a 32-bit counter wrap boundary with more blocks ahead:
            // finish this segment's tiny remainder so the next segment uses `xof0`.
            let zero = [0u8; crate::BLOCK_LEN];
            for i in done..seg_len {
                let blk = platform.compress_xof(cv, &zero, 0, cur_ctr.wrapping_add(i as u64), flags);
                seg_out[i * crate::BLOCK_LEN..(i + 1) * crate::BLOCK_LEN].copy_from_slice(&blk);
            }
            offset += seg_len;
        } else {
            // Final segment: let the caller finish any remaining blocks.
            offset += done;
            break;
        }
    }
    offset * crate::BLOCK_LEN
}

#[cfg(all(test, target_arch = "x86_64"))]
pub(crate) fn entries_avx2() -> [(&'static str, *const ()); 2] {
    [("avx2_packed16", ffi_x86::blake3_servil_avx2_packed16 as *const ()), ("avx2_packed32", ffi_x86::blake3_servil_avx2_packed32 as *const ())]
}

#[cfg(all(test, target_arch = "x86_64"))]
pub(crate) fn entries_avx512() -> [(&'static str, *const ()); 6] {
    [
        ("avx512_packed16", ffi_x86::blake3_servil_avx512_packed16 as *const ()),
        ("avx512_packed32", ffi_x86::blake3_servil_avx512_packed32 as *const ()),
        ("avx512_packed64", ffi_x86::blake3_servil_avx512_packed64 as *const ()),
        ("avx512_packed16_x32", ffi_x86::blake3_servil_avx512_packed16_x32 as *const ()),
        ("avx512_packed32_x32", ffi_x86::blake3_servil_avx512_packed32_x32 as *const ()),
        ("avx512_packed64_x32", ffi_x86::blake3_servil_avx512_packed64_x32 as *const ()),
    ]
}

#[cfg(target_arch = "x86_64")]
mod ffi_x86 {
    unsafe extern "sysv64" {
        pub fn blake3_servil_avx512_packed16_x32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx512_packed32_x32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx512_packed64_x32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);

        pub fn blake3_servil_avx512_packed16(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx512_packed32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx512_packed64(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);

        pub fn blake3_servil_avx2_packed16(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx2_packed32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);

        pub fn blake3_servil_avx512_packed_tweak16_x32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx512_packed_tweak32_x32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx512_packed_tweak64_x32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);

        pub fn blake3_servil_avx512_packed_tweak16(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx512_packed_tweak32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx512_packed_tweak64(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);

        pub fn blake3_servil_avx2_packed_tweak16(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx2_packed_tweak32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx2_packed_tweak64(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx2_packed_tweak16_p9(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx2_packed_tweak32_p9(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx2_packed_tweak64_p9(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);

        pub fn blake3_servil_avx512_xof0_x32(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx512_xof0(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx2_xof0(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) unsafe fn call_sme2_packed(len: usize, input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64) -> u64 {
    // Sound: caller verified SME2 support and provided buffers covering `16 * groups` packed messages and outputs.
    unsafe {
        match len {
            16 => ffi_sme2::blake3_servil_sme2_packed16(input, key, flags, out, groups),
            32 => ffi_sme2::blake3_servil_sme2_packed32(input, key, flags, out, groups),
            64 => ffi_sme2::blake3_servil_sme2_packed64(input, key, flags, out, groups),
            _ => unreachable!("packed width {len}"),
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod ffi_sme2 {
    unsafe extern "C" {
        pub fn blake3_servil_sme2_packed16(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64) -> u64;
        pub fn blake3_servil_sme2_packed32(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64) -> u64;
        pub fn blake3_servil_sme2_packed64(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64) -> u64;

        pub fn blake3_servil_sme2_packed_tweak16(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64, counters: *const u64) -> u64;
        pub fn blake3_servil_sme2_packed_tweak32(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64, counters: *const u64) -> u64;
        pub fn blake3_servil_sme2_packed_tweak64(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64, counters: *const u64) -> u64;
        pub fn blake3_servil_sme2_packed_tweak64_h19(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64, counters: *const u64) -> u64;
        pub fn blake3_servil_sme2_xof0(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64;
    }
}

#[cfg(target_arch = "aarch64")]
mod ffi_neon {
    unsafe extern "C" {
        pub fn blake3_servil_neon_p11_packed16(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_neon_p11_packed32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_neon_p11_packed64(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8);

        pub fn blake3_servil_neon_p11_packed_tweak16(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_neon_p11_packed_tweak32(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_neon_p11_packed_tweak64(input: *const u8, groups: u64, key: *const u32, flags: u32, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_neon_p11_xof0(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::Mode;
    use crate::OUT_LEN;
    use crate::throughput::hash_many;

    fn check_width<const N: usize>()
    where
        [[u8; N]]: crate::block::Prepared,
    {
        crate::initialize();
        let key = [0x42u8; 32];
        let ctx = "blake3-servil packed direct-load test";
        for (m_idx, mode) in [Mode::Plain, Mode::Keyed(&key), Mode::DeriveKey(ctx)].into_iter().enumerate() {
            for count in [0usize, 1, 7, 8, 9, 10, 11, 12, 15, 16, 17, 22, 24, 27, 32, 33, 43] {
                let mut packed = std::vec![[0u8; N]; count];
                for (i, slot) in packed.iter_mut().enumerate() {
                    for (j, b) in slot.iter_mut().enumerate() {
                        *b = ((i.wrapping_mul(257).wrapping_add(j.wrapping_mul(31))) ^ 0x5c) as u8;
                    }
                }
                let mut out = std::vec![[0u8; OUT_LEN]; count];
                hash_many(mode, packed.as_slice(), &mut out);
                for (i, slot) in packed.iter().enumerate() {
                    let want = crate::test::official::hash(mode, slot);
                    assert_eq!(out[i], want, "Packed<{N}> count={count} i={i} mode={m_idx}");
                }
            }
        }
    }

    #[test]
    fn packed_16_32_64_match_official_across_counts_and_modes() {
        check_width::<16>();
        check_width::<32>();
        check_width::<64>();
    }

    #[test]
    fn packed_whole_groups_take_direct_load_kernels() {
        crate::initialize();
        let platform = Platform::detect();
        let (group_len, entries): (usize, [usize; 2]) = match platform {
            #[cfg(target_arch = "aarch64")]
            Platform::SME2 => (16, [ffi_sme2::blake3_servil_sme2_packed16 as *const () as usize, ffi_sme2::blake3_servil_sme2_packed32 as *const () as usize]),
            #[cfg(target_arch = "aarch64")]
            Platform::NEON => {
                (11, [ffi_neon::blake3_servil_neon_p11_packed16 as *const () as usize, ffi_neon::blake3_servil_neon_p11_packed32 as *const () as usize])
            }
            #[cfg(target_arch = "x86_64")]
            Platform::AVX512 => {
                (16, [ffi_x86::blake3_servil_avx512_packed16 as *const () as usize, ffi_x86::blake3_servil_avx512_packed32 as *const () as usize])
            }
            #[cfg(target_arch = "x86_64")]
            Platform::AVX2 => (8, [ffi_x86::blake3_servil_avx2_packed16 as *const () as usize, ffi_x86::blake3_servil_avx2_packed32 as *const () as usize]),
            #[cfg(target_arch = "x86_64")]
            Platform::SSE41 => return, // (riscv64 arm follows; kept adjacent so the diff hunk stays anchored)
            #[cfg(target_arch = "riscv64")]
            Platform::RISCV | Platform::RiscvZve32x | Platform::RiscvZvkb => return, // Tier 2: no packed kernel dispatch
            #[cfg(target_arch = "arm")]
            Platform::CortexM => return, // Tier 2 scalar: no packed kernel dispatch
        };

        for (idx, len) in [16usize, 32].into_iter().enumerate() {
            #[cfg(target_arch = "aarch64")]
            let below_group = if matches!(platform, Platform::NEON) { NEON_PACKED_PAD_MIN - 1 } else { group_len - 1 };
            #[cfg(target_arch = "x86_64")]
            let below_group = X86_PACKED_PAD_MIN - 1;
            #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
            let below_group = group_len - 1;
            #[cfg(target_arch = "x86_64")]
            let x32_entry =
                [ffi_x86::blake3_servil_avx512_packed16_x32 as *const () as usize, ffi_x86::blake3_servil_avx512_packed32_x32 as *const () as usize][idx];
            for (count, reached) in [(group_len, true), (2 * group_len, true), (below_group, false)] {
                let mut input = std::vec![0u8; count * len];
                for (i, b) in input.iter_mut().enumerate() {
                    *b = (i.wrapping_mul(17) ^ 0x33) as u8;
                }
                let mut out = std::vec![[0u8; OUT_LEN]; count];
                crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                crate::many::hash_many_on(&input, len, len, &crate::IV, 0, &mut out, platform);
                let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                #[cfg(target_arch = "x86_64")]
                let expected = if matches!(platform, Platform::AVX512) && count == 32 { x32_entry } else { entries[idx] };
                #[cfg(not(target_arch = "x86_64"))]
                let expected = entries[idx];
                assert_eq!(ran.contains(&expected), reached, "packed<{len}> count={count}");
                if reached {
                    assert_eq!(ran.len(), 1, "packed<{len}> exact groups run direct kernel alone: {ran:?}");
                }
            }
        }

        // Verify direct packed64 dispatch for 32-byte `hash_many` (AVX-512,
        // non-Apple NEON; #639).
        #[cfg(target_arch = "x86_64")]
        if matches!(platform, Platform::AVX512) {
            for (count, expected) in [
                (16usize, ffi_x86::blake3_servil_avx512_packed64 as *const () as usize),
                (32usize, ffi_x86::blake3_servil_avx512_packed64_x32 as *const () as usize),
            ] {
                let input = std::vec![0x5Au8; count * 64];
                let mut out32 = std::vec![[0u8; OUT_LEN]; count];
                crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                crate::many::hash_many_on(&input, 64, 64, &crate::IV, 0, &mut out32, platform);
                let ran32 = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                assert!(ran32.contains(&expected) && ran32.len() == 1, "avx512 packed64 full32 count={count}: {ran32:?}");
            }
        }
        #[cfg(target_arch = "aarch64")]
        if matches!(platform, Platform::NEON) && !crate::neon_hybrid::apple_cores() {
            let expected64 = ffi_neon::blake3_servil_neon_p11_packed64 as *const () as usize;
            for count in [group_len, 2 * group_len] {
                let input = std::vec![0x5Au8; count * 64];
                let mut out32 = std::vec![[0u8; OUT_LEN]; count];
                crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                crate::many::hash_many_on(&input, 64, 64, &crate::IV, 0, &mut out32, platform);
                let ran32 = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                assert!(ran32.contains(&expected64) && ran32.len() == 1, "non-Apple NEON packed64 full32 count={count}: {ran32:?}");
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn packed_x86_both_wide_and_narrow_avx512_branches_dispatch_and_match() {
        crate::initialize();
        let Some(avx512) = Platform::avx512() else {
            return;
        };
        let avx2_entries = entries_avx2();
        let avx512_entries = entries_avx512();
        let rflags = crate::CHUNK_START | crate::CHUNK_END | crate::ROOT;
        for wide in [false, true] {
            for (idx, len) in [16usize, 32, 64].into_iter().enumerate() {
                let p2 = if len == crate::BLOCK_LEN { 0 } else { avx2_entries[idx].1 as usize };
                let p512 = avx512_entries[idx].1 as usize;
                let p512_x32 = avx512_entries[idx + 3].1 as usize;
                for count in 1usize..=64 {
                    let mut input = std::vec![0u8; count * len];
                    for (i, b) in input.iter_mut().enumerate() {
                        *b = ((i.wrapping_mul(37) ^ len.wrapping_mul(11) ^ 0x5c) & 0xff) as u8;
                    }
                    let mut out = std::vec![[0u8; OUT_LEN]; count];
                    crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                    let done = hash_packed_groups_x86(&input, len, crate::IV, rflags, &mut out, avx512, wide);
                    let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                    let rem32 = count % 32;
                    let wide_x32_tail = wide && count >= 32 && rem32 >= 17;
                    let rem16 = if wide_x32_tail { 0 } else { count % 16 };
                    let avx512_tail = !wide_x32_tail && ((wide && rem16 >= 3) || (!wide && rem16 >= 9));
                    let avx2_tail = len != crate::BLOCK_LEN && !wide_x32_tail && ((!wide && (3..=8).contains(&rem16)) || (count >= 16 && rem16 == 2));
                    let want_done = if wide_x32_tail || avx512_tail || avx2_tail { count } else { count - rem16 };
                    assert_eq!(done, want_done, "wide={wide} len={len} count={count}");
                    let want_x32 = count >= 32;
                    let want_p512 = !wide_x32_tail && ((rem32 >= 16) || avx512_tail);
                    let want_p2 = avx2_tail;
                    assert_eq!(ran.contains(&p512_x32), want_x32, "wide={wide} len={len} count={count} x32");
                    assert_eq!(ran.contains(&p512), want_p512, "wide={wide} len={len} count={count} p512");
                    if p2 != 0 {
                        assert_eq!(ran.contains(&p2), want_p2, "wide={wide} len={len} count={count} p2");
                    }
                    for i in 0..done {
                        let want = crate::test::official::hash(Mode::Plain, &input[i * len..(i + 1) * len]);
                        assert_eq!(out[i], want, "wide={wide} len={len} count={count} lane={i}");
                    }
                }
            }
        }
    }

    #[cfg(target_arch = "aarch64")]
    fn fill_distinct_packed(buf: &mut [u8], len: usize) {
        for (msg_idx, msg) in buf.chunks_exact_mut(len).enumerate() {
            let tag = (msg_idx as u32).to_le_bytes();
            msg[..4].copy_from_slice(&tag);
            for (j, b) in msg[4..].iter_mut().enumerate() {
                *b = ((msg_idx.wrapping_mul(37) ^ j.wrapping_mul(17) ^ 0xa5) & 0xff) as u8;
            }
        }
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn packed_neon_padded_tail_threshold_and_digests() {
        crate::initialize();
        let neon = Platform::own_core();
        let neon_entries = [
            ffi_neon::blake3_servil_neon_p11_packed16 as *const () as usize,
            ffi_neon::blake3_servil_neon_p11_packed32 as *const () as usize,
            ffi_neon::blake3_servil_neon_p11_packed64 as *const () as usize,
        ];
        let key_bytes = [0x42u8; 32];
        let ctx = "blake3-servil neon packed tail test";
        for mode in [Mode::Plain, Mode::Keyed(&key_bytes), Mode::DeriveKey(ctx)] {
            let (key, flags) = mode.key_and_flags();
            for (idx, len) in [16usize, 32, 64].into_iter().enumerate() {
                for (count, want_done, want_ran) in [
                    (NEON_PACKED_PAD_MIN - 1, 0, false),
                    (NEON_PACKED_PAD_MIN, NEON_PACKED_PAD_MIN, true),
                    (9, 9, true),
                    (10, 10, true),
                    (18, 11, true),
                    (19, 19, true),
                    (20, 20, true),
                    (21, 21, true),
                ] {
                    let mut input = std::vec![0u8; count * len];
                    fill_distinct_packed(&mut input, len);
                    let mut out = std::vec![[0u8; OUT_LEN]; count];
                    crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                    NEON_PACKED_CALLS.with(|c| *c.borrow_mut() = Some(std::vec::Vec::new()));
                    let done = hash_packed_groups(&input, len, &key, flags, &mut out, neon);
                    let calls = NEON_PACKED_CALLS.with(|c| c.borrow_mut().take()).unwrap();
                    let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                    let in_base = input.as_ptr() as usize;
                    let out_base = out.as_ptr() as usize;
                    assert_eq!(done, want_done, "NEON packed<{len}> count={count}");
                    assert_eq!(ran.contains(&neon_entries[idx]), want_ran, "NEON packed<{len}> count={count} ran={ran:?}");
                    if !want_ran {
                        assert!(calls.is_empty(), "NEON packed<{len}> count={count} unexpected calls={calls:?}");
                    } else if count < 11 {
                        // Lone 8..=10-message batch runs through stack scratch.
                        assert_eq!(calls.len(), 1, "NEON lone tail packed<{len}> count={count}");
                        assert_eq!(calls[0].2, 1);
                        assert_ne!(calls[0].0, in_base, "NEON lone tail must use input scratch");
                        assert_ne!(calls[0].1, out_base, "NEON lone tail must use output scratch");
                    } else if count == 18 {
                        assert_eq!(calls, std::vec![(in_base, out_base, 1)], "NEON packed<{len}> count={count}");
                    } else {
                        // 19..=21: 1 full group at 0 + 1 in-place overlapping tail at count - 11.
                        let tail = count - 11;
                        assert_eq!(
                            calls,
                            std::vec![(in_base, out_base, 1), (in_base + tail * len, out_base + tail * OUT_LEN, 1)],
                            "NEON overlapping tail packed<{len}> count={count}"
                        );
                    }
                    for i in 0..done {
                        let want = crate::test::official::hash(mode, &input[i * len..][..len]);
                        assert_eq!(out[i], want, "NEON packed<{len}> count={count} i={i}");
                    }
                }
            }
        }
        // When running on a 512-bit SME2 thread, also verify post-SME2 NEON
        // in-place overlapping tails (16 + 7..=11 and 32 + 8..=10) check both
        // kernels, exact in-place pointer offsets, and distinct per-lane digests.
        if let Some(sme2) = Platform::sme2() {
            let sme2_entries = [
                ffi_sme2::blake3_servil_sme2_packed16 as *const () as usize,
                ffi_sme2::blake3_servil_sme2_packed32 as *const () as usize,
                ffi_sme2::blake3_servil_sme2_packed64 as *const () as usize,
            ];
            let (key, flags) = Mode::Keyed(&key_bytes).key_and_flags();
            for (idx, len) in [16usize, 32, 64].into_iter().enumerate() {
                for (count, want_done, want_neon) in
                    [(23, 16, false), (24, 24, true), (25, 25, true), (26, 26, true), (27, 27, true), (40, 40, true), (41, 41, true), (42, 42, true)]
                {
                    let mut input = std::vec![0u8; count * len];
                    fill_distinct_packed(&mut input, len);
                    let mut out = std::vec![[0u8; OUT_LEN]; count];
                    crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                    NEON_PACKED_CALLS.with(|c| *c.borrow_mut() = Some(std::vec::Vec::new()));
                    let done = hash_packed_groups(&input, len, &key, flags, &mut out, sme2);
                    let calls = NEON_PACKED_CALLS.with(|c| c.borrow_mut().take()).unwrap();
                    let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                    let in_base = input.as_ptr() as usize;
                    let out_base = out.as_ptr() as usize;
                    assert_eq!(done, want_done, "SME2+NEON packed<{len}> count={count}");
                    assert!(ran.contains(&sme2_entries[idx]), "SME2 packed<{len}> count={count} ran={ran:?}");
                    assert_eq!(ran.contains(&neon_entries[idx]), want_neon, "post-SME2 NEON packed<{len}> count={count} ran={ran:?}");
                    if !want_neon {
                        assert!(calls.is_empty(), "post-SME2 packed<{len}> count={count} unexpected NEON calls={calls:?}");
                    } else {
                        let tail = count - 11;
                        assert_eq!(
                            calls,
                            std::vec![(in_base + tail * len, out_base + tail * OUT_LEN, 1)],
                            "post-SME2 in-place NEON tail packed<{len}> count={count}"
                        );
                    }
                    for i in 0..done {
                        let want = crate::test::official::hash(Mode::Keyed(&key_bytes), &input[i * len..][..len]);
                        assert_eq!(out[i], want, "SME2+NEON packed<{len}> count={count} i={i}");
                    }
                }
            }
        }
    }

    #[test]
    fn packed_direct_load_kernels_respect_guard_pages() {
        use crate::test::guard::Guarded;
        crate::initialize();
        let detected = Platform::detect();
        let own = Platform::own_core();
        let platforms: &[Platform] = if own == detected { &[detected] } else { &[detected, own] };
        for &platform in platforms {
            for len in [16usize, 32, 64] {
                for count in [8usize, 10, 11, 16, 19, 21, 22, 24, 26, 27, 32, 43] {
                    for at_end in [false, true] {
                        let mut input = Guarded::new(count * len, at_end);
                        for (msg_idx, msg) in input.bytes().chunks_exact_mut(len).enumerate() {
                            msg[..4].copy_from_slice(&(msg_idx as u32).to_le_bytes());
                            for (j, b) in msg[4..].iter_mut().enumerate() {
                                *b = ((msg_idx.wrapping_mul(29) ^ j.wrapping_mul(13) ^ 0x71) & 0xff) as u8;
                            }
                        }
                        let mut out = Guarded::new(count * OUT_LEN, at_end);
                        let out_slice = out.bytes().as_chunks_mut::<OUT_LEN>().0;
                        crate::many::hash_many_on(input.bytes(), len, len, &crate::IV, 0, out_slice, platform);
                        for (i, (msg, got)) in input.bytes().chunks_exact(len).zip(out_slice.iter()).enumerate() {
                            assert_eq!(*got, crate::test::official::hash(Mode::Plain, msg), "len={len} count={count} at_end={at_end} i={i}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    #[should_panic(expected = "packed messages are 16, 32, or 64 bytes")]
    fn hash_packed_groups_rejects_invalid_len() {
        crate::initialize();
        // Use 1 output (below every packed SIMD group width of 4/8/16) so even
        // if validation were stripped, no SIMD kernel would run on this fixture.
        let input = [0u8; 56];
        let mut out = [[0u8; OUT_LEN]; 1];
        let _ = hash_packed_groups(&input, 56, &crate::IV, 0, &mut out, Platform::detect());
    }

    #[test]
    #[should_panic(expected = "packed input length must equal len * outputs.len()")]
    fn hash_packed_groups_rejects_short_input() {
        crate::initialize();
        let input = [0u8; 15];
        let mut out = [[0u8; OUT_LEN]; 1];
        let _ = hash_packed_groups(&input, 16, &crate::IV, 0, &mut out, Platform::detect());
    }

    #[test]
    #[should_panic(expected = "packed input length must equal len * outputs.len()")]
    fn hash_packed_groups_rejects_excess_input() {
        crate::initialize();
        let input = [0u8; 17];
        let mut out = [[0u8; OUT_LEN]; 1];
        let _ = hash_packed_groups(&input, 16, &crate::IV, 0, &mut out, Platform::detect());
    }

    pub(crate) fn ref_compress_at(key: &CVWords, flags: u8, input: &[u8], counter: u64) -> [u8; OUT_LEN] {
        let mut block = [0u8; crate::BLOCK_LEN];
        block[..input.len()].copy_from_slice(input);
        let mut m = [0u32; 16];
        for (w, ch) in m.iter_mut().zip(block.chunks_exact(4)) {
            *w = u32::from_le_bytes(ch.try_into().unwrap());
        }
        let mut s = [
            key[0],
            key[1],
            key[2],
            key[3],
            key[4],
            key[5],
            key[6],
            key[7],
            crate::IV[0],
            crate::IV[1],
            crate::IV[2],
            crate::IV[3],
            counter as u32,
            (counter >> 32) as u32,
            u32::try_from(input.len()).unwrap(),
            u32::from(flags | CHUNK_START | CHUNK_END | ROOT),
        ];
        let g = |st: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32| {
            st[a] = st[a].wrapping_add(st[b]).wrapping_add(mx);
            st[d] = (st[d] ^ st[a]).rotate_right(16);
            st[c] = st[c].wrapping_add(st[d]);
            st[b] = (st[b] ^ st[c]).rotate_right(12);
            st[a] = st[a].wrapping_add(st[b]).wrapping_add(my);
            st[d] = (st[d] ^ st[a]).rotate_right(8);
            st[c] = st[c].wrapping_add(st[d]);
            st[b] = (st[b] ^ st[c]).rotate_right(7);
        };
        for _ in 0..7 {
            g(&mut s, 0, 4, 8, 12, m[0], m[1]);
            g(&mut s, 1, 5, 9, 13, m[2], m[3]);
            g(&mut s, 2, 6, 10, 14, m[4], m[5]);
            g(&mut s, 3, 7, 11, 15, m[6], m[7]);
            g(&mut s, 0, 5, 10, 15, m[8], m[9]);
            g(&mut s, 1, 6, 11, 12, m[10], m[11]);
            g(&mut s, 2, 7, 8, 13, m[12], m[13]);
            g(&mut s, 3, 4, 9, 14, m[14], m[15]);
            let perm = [m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13], m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8]];
            m = perm;
        }
        let mut out = [0u8; OUT_LEN];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&(s[i] ^ s[i + 8]).to_le_bytes());
        }
        out
    }

    fn check_tweak_width<const N: usize>() {
        crate::initialize();
        let key = [0x60u8; 32];
        let th = crate::throughput::TreeHasher::new(Mode::Keyed(&key));
        let th_core = crate::throughput::TreeHasher::new(Mode::Keyed(&key)).on_this_core();
        let mut key_words = [0u32; 8];
        for (w, ch) in key_words.iter_mut().zip(key.chunks_exact(4)) {
            *w = u32::from_le_bytes(ch.try_into().unwrap());
        }
        for count in [0usize, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 20, 22, 31, 32, 33, 48, 63, 64, 67] {
            let mut inputs = std::vec![[0u8; N]; count];
            let mut counters = std::vec![0u64; count];
            for i in 0..count {
                for j in 0..N {
                    inputs[i][j] = ((i.wrapping_mul(131).wrapping_add(j.wrapping_mul(17))) ^ 0xA5) as u8;
                }
                // Exercise low counters, u32::MAX carry boundary, t < 2^58 domains, and full 64-bit counters.
                counters[i] = match i % 4 {
                    0 => ((0xCu64) << 54) | (0x60u64 << 46) | (i as u64),
                    1 => 0xFFFF_FFFEu64.wrapping_add(i as u64),
                    2 => ((0xDu64) << 54) | ((i as u64).wrapping_mul(0x0101_0001)),
                    _ => 0xF000_0000_0000_0000u64 | ((i as u64) << 33) | (i as u64),
                };
            }
            for hasher in [&th, &th_core] {
                let mut out16 = std::vec![[0u8; 16]; count];
                hasher.compress_many_at_trunc16(&inputs, &counters, &mut out16);
                for i in 0..count {
                    let want = ref_compress_at(&key_words, crate::KEYED_HASH, &inputs[i], counters[i]);
                    assert_eq!(out16[i], want[..16], "compress_many_at_trunc16<{N}> count={count} i={i}");
                    // For t < 2^58, verify bit-exact parity with standard official BLAKE3 keyed XOF seek (64 * t).
                    if counters[i] < (1u64 << 58) {
                        let mut xof = blake3::Hasher::new_keyed(&key);
                        xof.update(&inputs[i]);
                        let mut reader = xof.finalize_xof();
                        reader.set_position(counters[i] * 64);
                        let mut xof_out = [0u8; 32];
                        reader.fill(&mut xof_out);
                        assert_eq!(out16[i], xof_out[..16], "XOF seek parity mismatch for N={N} i={i}");
                    }
                }
            }
        }
    }

    #[test]
    fn compress_many_at_16_32_64_match_reference_and_standard_xof() {
        check_tweak_width::<16>();
        check_tweak_width::<32>();
        check_tweak_width::<64>();
    }

    // The ordinary XOF kernels give identical bytes, but dropping this dispatch
    // slowed 64 KiB fills by 20% on Zen 3 and 62% on Zen 5.
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn empty_message_reader_uses_zero_block_kernel() {
        crate::initialize();
        let expected = match Platform::detect() {
            Platform::AVX512 => ffi_x86::blake3_servil_avx512_xof0_x32 as *const () as usize,
            Platform::AVX2 => ffi_x86::blake3_servil_avx2_xof0 as *const () as usize,
            _ => return,
        };
        let mut reader = crate::Hasher::new(Mode::Plain, None).finalize_xof();
        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
        reader.fill(&mut [0u8; 4096]);
        assert!(crate::RAN_ENTRIES.with(|r| r.borrow().contains(&expected)), "empty-input XOF specialization bypassed");
    }

    #[test]
    fn xof_many_zero_matches_official_blake3_across_lengths_and_wraps() {
        crate::initialize();
        let key = [0x63u8; 32];
        let mut key_words = [0u32; 8];
        for (w, ch) in key_words.iter_mut().zip(key.chunks_exact(4)) {
            *w = u32::from_le_bytes(ch.try_into().unwrap());
        }
        let mut platforms = std::vec![Platform::detect()];
        #[cfg(target_arch = "x86_64")]
        if let Some(p) = Platform::avx2() {
            platforms.push(p);
        }
        #[cfg(target_arch = "aarch64")]
        platforms.push(Platform::NEON);

        // 1. Public OutputReader XOF API with 0-byte input at normal, BLINCS-0x63, and u32-wrap positions.
        let starts: [u64; 3] = [0, ((0x8u64) << 54) | ((0x63u64) << 46), 0x0000_0001_FFFF_FFFBu64];
        for start in starts {
            for blocks in [0usize, 1, 7, 8, 9, 11, 15, 16, 17, 22, 31, 32, 33, 47, 48, 64, 67, 99] {
                let nbytes = blocks * crate::BLOCK_LEN;
                let mut got = std::vec![0u8; nbytes];
                let mut rdr = crate::Hasher::new(Mode::Keyed(&key), None).finalize_xof();
                rdr.set_position(start * 64);
                rdr.fill(&mut got);

                let mut want = std::vec![0u8; nbytes];
                let mut ref_rdr = blake3::Hasher::new_keyed(&key).finalize_xof();
                ref_rdr.set_position(start * 64);
                ref_rdr.fill(&mut want);
                assert_eq!(got, want, "OutputReader 0B XOF mismatch start={start:#x} blocks={blocks}");
            }
        }

        // 2. Direct Platform::xof_many across platforms including u32::MAX wrap, u64::MAX wrap,
        //    and non-zero block with block_len == 0 (must not take the zero-block fast path).
        let flags = crate::KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;
        let zero_blk = [0u8; crate::BLOCK_LEN];
        let nonzero_blk = [0xA5u8; crate::BLOCK_LEN];
        for platform in platforms {
            for start in [0u64, 0xFFFF_FFFCu64, (1u64 << 58) - 5, u64::MAX - 5] {
                for blocks in [0usize, 1, 7, 8, 11, 16, 17, 32, 35, 64, 71] {
                    let nbytes = blocks * crate::BLOCK_LEN;
                    let mut got = std::vec![0u8; nbytes];
                    platform.xof_many(&key_words, &zero_blk, 0, start, flags, &mut got);
                    for b in 0..blocks {
                        let want = platform.compress_xof(&key_words, &zero_blk, 0, start.wrapping_add(b as u64), flags);
                        assert_eq!(&got[b * 64..(b + 1) * 64], &want, "xof_many 0B mismatch start={start:#x} blocks={blocks} b={b}");
                    }

                    let mut got_nz = std::vec![0u8; nbytes];
                    platform.xof_many(&key_words, &nonzero_blk, 0, start, flags, &mut got_nz);
                    for b in 0..blocks {
                        let want = platform.compress_xof(&key_words, &nonzero_blk, 0, start.wrapping_add(b as u64), flags);
                        assert_eq!(&got_nz[b * 64..(b + 1) * 64], &want, "xof_many nonzero-block mismatch start={start:#x} blocks={blocks} b={b}");
                    }

                    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
                    {
                        let mut got_direct = std::vec![0u8; nbytes];
                        let done_direct = xof_many_zero_on(&key_words, start, flags, &mut got_direct, platform);
                        assert_eq!(&got_direct[..done_direct], &got[..done_direct], "xof_many_zero_on direct mismatch start={start:#x} blocks={blocks}");
                    }
                }
            }
        }
    }
}
