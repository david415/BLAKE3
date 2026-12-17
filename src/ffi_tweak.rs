//! Counter-tweaked batch kernels: fixed-input counter ranges, sequential
//! 32-byte batches, iterated 16-byte hash chains (arbitrary and strided),
//! and binary Merkle authentication path / forest walkers.
//!
//! The entry points here are internal `pub(crate)` dispatch helpers called by
//! [`crate::throughput::TreeHasher`]; core `Packed<16/32/64>` and per-lane
//! `compress_many_at_on` live in [`crate::ffi_packed`].

#[cfg(target_arch = "aarch64")]
use crate::ffi_packed::{NEON_TWEAK_PAD_MIN, run_packed_aarch64};
use crate::ffi_packed::{PACKED_TRUNC16_BIT, compress_many_at_on, compress_one_at, hash_packed_tweak_groups, non_wrap_u32_len};
#[cfg(target_arch = "x86_64")]
use crate::ffi_packed::{X86_PACKED_OVERLAP_MIN, X86_PACKED_PAD_MIN, avx2_p9_groups, run_packed_x86};
use crate::{CHUNK_END, CHUNK_START, CVWords, ROOT, platform::Platform};

#[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(dead_code))]
#[inline(always)]
fn tweak_root_flags<const OUT: usize>(flags: u8) -> u32 {
    u32::from(flags | CHUNK_START | CHUNK_END | ROOT) | if OUT == 16 { PACKED_TRUNC16_BIT } else { 0 }
}

/// Helper for tiling a constant `N`-byte input (`32` or `64`) across
/// `compress_many_at_on` in stack-sized chunks of `CHUNK` lanes.
fn compress_tiled_range<const N: usize, const CHUNK: usize, const OUT: usize>(
    input: &[u8],
    start_counter: u64,
    key: &CVWords,
    flags: u8,
    outputs: &mut [[u8; OUT]],
    platform: Platform,
) {
    let block: [u8; N] = input.try_into().expect("tiled input length matches N");
    let tile = [block; CHUNK];
    let mut ctrs = [0u64; CHUNK];
    let mut offset = 0usize;
    while offset < outputs.len() {
        let take = (outputs.len() - offset).min(CHUNK);
        for (i, slot) in ctrs[..take].iter_mut().enumerate() {
            *slot = start_counter.wrapping_add((offset + i) as u64);
        }
        compress_many_at_on::<N, OUT>(&tile[..take], &ctrs[..take], key, flags, &mut outputs[offset..offset + take], platform);
        offset += take;
    }
}

/// Compress one fixed single-block (`0..=64` B) `input` at consecutive 64-bit
/// counters `start_counter.wrapping_add(i as u64)` for `i in 0..outputs.len()`.
pub(crate) fn compress_counter_range_on<const OUT: usize>(
    input: &[u8],
    start_counter: u64,
    key: &CVWords,
    flags: u8,
    outputs: &mut [[u8; OUT]],
    platform: Platform,
) {
    const { assert!(OUT == 16 || OUT == 32, "compress_counter_range output width must be 16 or 32") };
    assert!(input.len() <= crate::BLOCK_LEN, "single-block input must be <= 64 bytes, got {}", input.len());
    if outputs.is_empty() {
        return;
    }
    #[cfg(target_arch = "arm")]
    const CHUNK32: usize = 16;
    #[cfg(not(target_arch = "arm"))]
    const CHUNK32: usize = 256;
    #[cfg(target_arch = "arm")]
    const CHUNK64: usize = 16;
    #[cfg(not(target_arch = "arm"))]
    const CHUNK64: usize = 128;

    match input.len() {
        0 => compress_range0_on::<OUT>(start_counter, key, flags, outputs, platform),
        16 => compress_range16_on::<OUT>(input, start_counter, key, flags, outputs, platform),
        32 => compress_tiled_range::<32, CHUNK32, OUT>(input, start_counter, key, flags, outputs, platform),
        64 => compress_tiled_range::<64, CHUNK64, OUT>(input, start_counter, key, flags, outputs, platform),
        _ => {
            for (i, slot) in outputs.iter_mut().enumerate() {
                *slot = compress_one_at::<OUT>(input, start_counter.wrapping_add(i as u64), key, flags, platform);
            }
        }
    }
}

/// Compress zero-length (`0 B`) single-block inputs at consecutive 64-bit counters
/// `start_counter.wrapping_add(i as u64)` into 32-byte or 16-byte folded digests
/// using Round-0-hoisted `range0` kernels across non-`u32`-wrapping segments.
fn compress_range0_on<const OUT: usize>(start_counter: u64, key: &CVWords, flags: u8, outputs: &mut [[u8; OUT]], platform: Platform) {
    #[allow(unused_variables)]
    let root_flags = tweak_root_flags::<OUT>(flags);
    let mut offset = 0usize;
    while offset < outputs.len() {
        let cur_ctr = start_counter.wrapping_add(offset as u64);
        let seg_len = non_wrap_u32_len(cur_ctr, outputs.len() - offset);
        let seg_out = &mut outputs[offset..offset + seg_len];
        #[allow(unused_mut)]
        let mut done = 0usize;

        #[cfg(target_arch = "x86_64")]
        {
            if matches!(platform, Platform::AVX512) {
                for (w, kernel) in [
                    (32usize, ffi_x86::blake3_servil_avx512_tweak_range0_x32 as unsafe extern "sysv64" fn(u64, u64, *const u32, u32, *mut u8)),
                    (16usize, ffi_x86::blake3_servil_avx512_tweak_range0),
                ] {
                    let g = (seg_len - done) / w;
                    if g > 0 {
                        let ctr = cur_ctr.wrapping_add(done as u64);
                        crate::ran_kernel(kernel as *const ());
                        // Sound: `Platform::AVX512` verified AVX-512F+VL; `seg_out[done..]` covers
                        // `w * g` writable slots without `u32` counter wrap.
                        unsafe { kernel(ctr, g as u64, key.as_ptr(), root_flags, seg_out[done..].as_mut_ptr().cast()) };
                        done += g * w;
                    }
                }
            }
            if matches!(platform, Platform::AVX2 | Platform::AVX512) {
                let g9 = avx2_p9_groups(seg_len - done);
                if g9 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_tweak_range0_p9 as *const ());
                    // Sound: `Platform::AVX2`/`AVX512` verified AVX2; `seg_out[done..]` covers
                    // `9 * g9` writable slots without `u32` counter wrap.
                    unsafe {
                        ffi_x86::blake3_servil_avx2_tweak_range0_p9(ctr, g9 as u64, key.as_ptr(), root_flags, seg_out[done..].as_mut_ptr().cast());
                    }
                    done += g9 * 9;
                }
                let g8 = (seg_len - done) / 8;
                if g8 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_tweak_range0 as *const ());
                    // Sound: `Platform::AVX2`/`AVX512` verified AVX2; `seg_out[done..]` covers
                    // `8 * g8` writable slots without `u32` counter wrap.
                    unsafe {
                        ffi_x86::blake3_servil_avx2_tweak_range0(ctr, g8 as u64, key.as_ptr(), root_flags, seg_out[done..].as_mut_ptr().cast());
                    }
                    done += g8 * 8;
                }
                if done > 0 && seg_len - done >= X86_PACKED_OVERLAP_MIN {
                    let tail = seg_len - 8;
                    let ctr = cur_ctr.wrapping_add(tail as u64);
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_tweak_range0 as *const ());
                    // Sound: `done > 0` implies `seg_len >= 8`; overlapping lanes write identical bytes.
                    unsafe {
                        ffi_x86::blake3_servil_avx2_tweak_range0(ctr, 1, key.as_ptr(), root_flags, seg_out[tail..].as_mut_ptr().cast());
                    }
                    done = seg_len;
                }
            }
        }

        #[cfg(target_arch = "aarch64")]
        {
            if matches!(platform, Platform::SME2) {
                for (w, min_g, kernel) in [
                    (18usize, 4usize, ffi_sme2::blake3_servil_sme2_tweak_range0_h18 as unsafe extern "C" fn(u64, u64, *const u32, u32, *mut u8) -> u64),
                    (16usize, 1usize, ffi_sme2::blake3_servil_sme2_tweak_range0),
                ] {
                    let g = (seg_len - done) / w;
                    if g >= min_g {
                        let ctr = cur_ctr.wrapping_add(done as u64);
                        // Sound: `Platform::SME2` verified FEAT_SME2; kernel checks SVL == 16 and
                        // TPIDR2_EL0 before entering streaming mode; `seg_out[done..]` covers
                        // `w * g` writable slots without `u32` counter wrap.
                        let svl = unsafe { kernel(ctr, g as u64, key.as_ptr(), root_flags, seg_out[done..].as_mut_ptr().cast()) };
                        if svl == 16 {
                            crate::ran_kernel(kernel as *const ());
                            done += g * w;
                        }
                    }
                }
            }
            if matches!(platform, Platform::NEON | Platform::SME2) {
                let g11 = (seg_len - done) / 11;
                if g11 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_neon::blake3_servil_neon_p11_tweak_range0 as *const ());
                    // Sound: AArch64 NEON is architectural; `seg_out[done..]` covers
                    // `11 * g11` writable slots without `u32` counter wrap.
                    unsafe {
                        ffi_neon::blake3_servil_neon_p11_tweak_range0(ctr, g11 as u64, key.as_ptr(), root_flags, seg_out[done..].as_mut_ptr().cast());
                    }
                    done += g11 * 11;
                }
                if done > 0 && seg_len - done >= 4 {
                    let tail = seg_len - 11;
                    let ctr = cur_ctr.wrapping_add(tail as u64);
                    crate::ran_kernel(ffi_neon::blake3_servil_neon_p11_tweak_range0 as *const ());
                    // Sound: `done > 0` implies `seg_len >= 11`; overlapping lanes write identical bytes.
                    unsafe {
                        ffi_neon::blake3_servil_neon_p11_tweak_range0(ctr, 1, key.as_ptr(), root_flags, seg_out[tail..].as_mut_ptr().cast());
                    }
                    done = seg_len;
                }
            }
        }

        #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
        {
            let mut ctrs = [0u64; 16];
            let mve_flags = flags | CHUNK_START | CHUNK_END | ROOT;
            while seg_len - done >= 3 {
                let take = (seg_len - done).min(16);
                for (i, slot) in ctrs[..take].iter_mut().enumerate() {
                    *slot = cur_ctr.wrapping_add((done + i) as u64);
                }
                let got = crate::cortex_m::hash_packed_tweak_mve::<OUT>(&[], 0, &ctrs[..take], key, mve_flags, &mut seg_out[done..done + take]);
                if got == 0 {
                    break;
                }
                done += got;
            }
        }

        for i in done..seg_len {
            seg_out[i] = compress_one_at::<OUT>(&[], cur_ctr.wrapping_add(i as u64), key, flags, platform);
        }
        offset += seg_len;
    }
}

/// Constant-16-byte-input sequential counter-range dispatch using Round-0
/// Cols 1–3 hoisted `tweak_range16` kernels across non-`u32`-wrapping segments.
fn compress_range16_on<const OUT: usize>(input: &[u8], start_counter: u64, key: &CVWords, flags: u8, outputs: &mut [[u8; OUT]], platform: Platform) {
    let block: [u8; 16] = input.try_into().expect("len == 16");
    #[allow(unused_variables)]
    let input16 = [
        u32::from_le_bytes([block[0], block[1], block[2], block[3]]),
        u32::from_le_bytes([block[4], block[5], block[6], block[7]]),
        u32::from_le_bytes([block[8], block[9], block[10], block[11]]),
        u32::from_le_bytes([block[12], block[13], block[14], block[15]]),
    ];
    #[allow(unused_variables)]
    let root_flags = tweak_root_flags::<OUT>(flags);
    let mut offset = 0usize;
    while offset < outputs.len() {
        let cur_ctr = start_counter.wrapping_add(offset as u64);
        let seg_len = non_wrap_u32_len(cur_ctr, outputs.len() - offset);
        let seg_out = &mut outputs[offset..offset + seg_len];
        let mut done = 0usize;

        #[cfg(target_arch = "x86_64")]
        {
            if matches!(platform, Platform::AVX512) {
                for (w, kernel) in [
                    (32usize, ffi_x86::blake3_servil_avx512_tweak_range16_x32 as unsafe extern "sysv64" fn(*const u32, u64, u64, *const u32, u32, *mut u8)),
                    (16usize, ffi_x86::blake3_servil_avx512_tweak_range16),
                ] {
                    let g = (seg_len - done) / w;
                    if g > 0 {
                        let ctr = cur_ctr.wrapping_add(done as u64);
                        crate::ran_kernel(kernel as *const ());
                        // Sound: `Platform::AVX512` verified AVX-512F+VL; `input16` has 4 `u32`s,
                        // `seg_out[done..]` covers `w * g` writable slots without `u32` wrap.
                        unsafe { kernel(input16.as_ptr(), ctr, g as u64, key.as_ptr(), root_flags, seg_out[done..].as_mut_ptr().cast()) };
                        done += g * w;
                    }
                }
            }
            if matches!(platform, Platform::AVX2 | Platform::AVX512) {
                let g8 = (seg_len - done) / 8;
                if g8 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_tweak_range16 as *const ());
                    // Sound: `Platform::AVX2`/`AVX512` verified AVX2; `input16` has 4 `u32`s,
                    // `seg_out[done..]` covers `8 * g8` writable slots without `u32` wrap.
                    unsafe {
                        ffi_x86::blake3_servil_avx2_tweak_range16(
                            input16.as_ptr(),
                            ctr,
                            g8 as u64,
                            key.as_ptr(),
                            root_flags,
                            seg_out[done..].as_mut_ptr().cast(),
                        );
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
                    // TPIDR2_EL0 before entering streaming mode; `input16` has 4 `u32`s and
                    // `seg_out[done..]` covers `16 * g16` writable slots without `u32` wrap.
                    let svl = unsafe {
                        ffi_sme2::blake3_servil_sme2_tweak_range16(
                            input16.as_ptr(),
                            ctr,
                            g16 as u64,
                            key.as_ptr(),
                            root_flags,
                            seg_out[done..].as_mut_ptr().cast(),
                        )
                    };
                    if svl == 16 {
                        crate::ran_kernel(ffi_sme2::blake3_servil_sme2_tweak_range16 as *const ());
                        done += g16 * 16;
                    }
                }
            }
            if matches!(platform, Platform::NEON | Platform::SME2) {
                let g11 = (seg_len - done) / 11;
                if g11 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_neon::blake3_servil_neon_p11_tweak_range16 as *const ());
                    // Sound: AArch64 NEON is architectural; `input16` has 4 `u32`s and
                    // `seg_out[done..]` covers `11 * g11` writable slots without `u32` wrap.
                    unsafe {
                        ffi_neon::blake3_servil_neon_p11_tweak_range16(
                            input16.as_ptr(),
                            ctr,
                            g11 as u64,
                            key.as_ptr(),
                            root_flags,
                            seg_out[done..].as_mut_ptr().cast(),
                        );
                    }
                    done += g11 * 11;
                }
            }
        }

        #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
        {
            if seg_len - done >= 4 {
                let tile = [block; 16];
                let mut ctrs = [0u64; 16];
                while seg_len - done >= 4 {
                    let take = ((seg_len - done) & !3).min(16);
                    for (i, slot) in ctrs[..take].iter_mut().enumerate() {
                        *slot = cur_ctr.wrapping_add((done + i) as u64);
                    }
                    let got =
                        hash_packed_tweak_groups::<OUT>(tile[..take].as_flattened(), 16, &ctrs[..take], key, flags, &mut seg_out[done..done + take], platform);
                    if got == 0 {
                        break;
                    }
                    done += got;
                }
            }
        }

        let rem = seg_len - done;
        if rem > 0 {
            #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
            let use_padded = (4..=16).contains(&rem);
            #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
            let use_padded = false;
            if use_padded {
                let tile = [block; 16];
                let mut ctrs = [0u64; 16];
                for (i, slot) in ctrs[..rem].iter_mut().enumerate() {
                    *slot = cur_ctr.wrapping_add((done + i) as u64);
                }
                let got = hash_packed_tweak_groups::<OUT>(tile[..rem].as_flattened(), 16, &ctrs[..rem], key, flags, &mut seg_out[done..], platform);
                done += got;
            }
            for i in done..seg_len {
                seg_out[i] = compress_one_at::<OUT>(&block, cur_ctr.wrapping_add(i as u64), key, flags, platform);
            }
        }
        offset += seg_len;
    }
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn x86_tweak_chain16_strided_tail<const W: usize>(
    kernel: unsafe extern "sysv64" fn(*const u8, u64, *const u32, u64, *mut u8, u64),
    init: &[[u8; 16]],
    start_counter: u64,
    key: &CVWords,
    flags_steps_stride: u64,
    out: &mut [[u8; 16]],
) {
    let rem = out.len();
    assert!(rem > 0 && rem < W, "strided chain tail count must be in 1..{W}");
    use core::mem::MaybeUninit;
    let mut pad_in = [MaybeUninit::<[u8; 16]>::uninit(); W];
    pad_in[..rem].write_copy_of_slice(init);
    pad_in[rem..].fill(MaybeUninit::new([0; 16]));
    let mut pad_out = MaybeUninit::<[[u8; 16]; W]>::uninit();
    crate::ran_kernel(kernel as *const ());
    // Sound: caller verified the target ISA; `pad_in` holds `W` initialized
    // lanes and `pad_out` holds `W` writable slots wholly written by 1 group.
    unsafe {
        kernel(pad_in.as_ptr().cast(), 1, key.as_ptr(), flags_steps_stride, pad_out.as_mut_ptr().cast(), start_counter);
        out.copy_from_slice(&pad_out.assume_init_ref()[..rem]);
    }
}

/// Evaluate `steps` iterated 16-byte single-block compressions per lane where
/// lane `i` begins at 64-bit counter `start_counter.wrapping_add((i as u64) * u64::from(lane_stride))`
/// and increments its counter by `1` on each step, writing its final 16-byte
/// digest to `out[i]`.
pub(crate) fn compress_chains_16_strided_on(
    init: &[[u8; 16]],
    start_counter: u64,
    lane_stride: u32,
    steps: u32,
    key: &CVWords,
    flags: u8,
    out: &mut [[u8; 16]],
    platform: Platform,
) {
    assert_eq!(init.len(), out.len(), "init and out must have the same length");
    if out.is_empty() {
        return;
    }
    if steps == 0 {
        out.copy_from_slice(init);
        return;
    }
    #[allow(unused_variables)]
    let root_flags = flags | CHUNK_START | CHUNK_END | ROOT;
    #[allow(unused_variables)]
    let can_strided_kernel = steps < (1u32 << 24);
    #[allow(unused_variables)]
    let flags_steps_stride = u64::from(root_flags) | (u64::from(steps & 0x00FF_FFFF) << 8) | (u64::from(lane_stride) << 32);

    let mut offset = 0usize;
    while offset < out.len() {
        let cur_ctr = start_counter.wrapping_add((offset as u64).wrapping_mul(u64::from(lane_stride)));
        let lo = cur_ctr & 0xFFFF_FFFF;
        let step_span = u64::from(steps - 1);
        let fits_u32 = can_strided_kernel && lo + step_span <= u64::from(u32::MAX);
        if !fits_u32 {
            let mut state = init[offset];
            let mut ctr = cur_ctr;
            for _ in 0..steps {
                state = compress_one_at::<16>(&state, ctr, key, flags, platform);
                ctr = ctr.wrapping_add(1);
            }
            out[offset] = state;
            offset += 1;
            continue;
        }
        let budget = u64::from(u32::MAX) - lo - step_span;
        let max_lanes = if lane_stride == 0 { u64::MAX } else { (budget / u64::from(lane_stride)) + 1 };
        let seg_len = (out.len() - offset).min(usize::try_from(max_lanes).unwrap_or(usize::MAX));
        let seg_in = &init[offset..offset + seg_len];
        let seg_out = &mut out[offset..offset + seg_len];
        #[allow(unused_mut)]
        let mut done = 0usize;

        #[cfg(target_arch = "x86_64")]
        {
            let ctr_at = |i: usize| cur_ctr.wrapping_add((i as u64).wrapping_mul(u64::from(lane_stride)));
            if matches!(platform, Platform::AVX512) {
                let k32 = ffi_x86::blake3_servil_avx512_tweak_chain16_strided_x32;
                let k16 = ffi_x86::blake3_servil_avx512_tweak_chain16_strided;
                let k8 = ffi_x86::blake3_servil_avx2_tweak_chain16_strided;
                done = run_packed_x86(
                    seg_out,
                    platform,
                    crate::platform::wide_avx512(),
                    true,
                    |out, start, g| {
                        crate::ran_kernel(k32 as *const ());
                        // Sound: `Platform::AVX512` verified AVX-512F+VL; `seg_in`/`out` cover `32 * g` non-wrapping lanes.
                        unsafe {
                            k32(seg_in[start..].as_ptr().cast(), g as u64, key.as_ptr(), flags_steps_stride, out[start..].as_mut_ptr().cast(), ctr_at(start))
                        };
                    },
                    Some(|out: &mut [[u8; 16]]| x86_tweak_chain16_strided_tail::<32>(k32, seg_in, cur_ctr, key, flags_steps_stride, out)),
                    |out, start, g| {
                        crate::ran_kernel(k16 as *const ());
                        // Sound: `Platform::AVX512` verified AVX-512F+VL; `seg_in`/`out` cover `16 * g` non-wrapping lanes.
                        unsafe {
                            k16(seg_in[start..].as_ptr().cast(), g as u64, key.as_ptr(), flags_steps_stride, out[start..].as_mut_ptr().cast(), ctr_at(start))
                        };
                    },
                    |out| x86_tweak_chain16_strided_tail::<16>(k16, seg_in, cur_ctr, key, flags_steps_stride, out),
                    |out, start, g| {
                        crate::ran_kernel(k8 as *const ());
                        // Sound: `Platform::AVX512` guarantees AVX2; `seg_in`/`out` cover `8 * g` non-wrapping lanes.
                        unsafe {
                            k8(seg_in[start..].as_ptr().cast(), g as u64, key.as_ptr(), flags_steps_stride, out[start..].as_mut_ptr().cast(), ctr_at(start))
                        };
                    },
                    |out| x86_tweak_chain16_strided_tail::<8>(k8, seg_in, cur_ctr, key, flags_steps_stride, out),
                );
            } else if matches!(platform, Platform::AVX2) {
                let g9 = (seg_len - done) / 9;
                if g9 >= 2 {
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_tweak_chain16_strided_p9 as *const ());
                    // Sound: `Platform::AVX2` verified AVX2; slices cover `9 * g9` non-wrapping lanes.
                    unsafe {
                        ffi_x86::blake3_servil_avx2_tweak_chain16_strided_p9(
                            seg_in[done..].as_ptr().cast(),
                            g9 as u64,
                            key.as_ptr(),
                            flags_steps_stride,
                            seg_out[done..].as_mut_ptr().cast(),
                            ctr_at(done),
                        );
                    }
                    done += g9 * 9;
                }
                let k8 = ffi_x86::blake3_servil_avx2_tweak_chain16_strided;
                let g8 = (seg_len - done) / 8;
                if g8 > 0 {
                    crate::ran_kernel(k8 as *const ());
                    // Sound: `Platform::AVX2` verified AVX2; slices cover `8 * g8` non-wrapping lanes.
                    unsafe {
                        k8(seg_in[done..].as_ptr().cast(), g8 as u64, key.as_ptr(), flags_steps_stride, seg_out[done..].as_mut_ptr().cast(), ctr_at(done))
                    };
                    done += g8 * 8;
                }
                let rem = seg_len - done;
                let min_pad = if done > 0 { X86_PACKED_OVERLAP_MIN } else { X86_PACKED_PAD_MIN };
                if rem >= min_pad {
                    if done > 0 {
                        let tail = seg_len - 8;
                        crate::ran_kernel(k8 as *const ());
                        // Sound: `done > 0` guarantees `seg_len >= 8`; trailing lanes are non-wrapping.
                        unsafe { k8(seg_in[tail..].as_ptr().cast(), 1, key.as_ptr(), flags_steps_stride, seg_out[tail..].as_mut_ptr().cast(), ctr_at(tail)) };
                    } else {
                        x86_tweak_chain16_strided_tail::<8>(k8, &seg_in[done..], ctr_at(done), key, flags_steps_stride, &mut seg_out[done..]);
                    }
                    done += rem;
                }
            }
        }

        #[cfg(target_arch = "aarch64")]
        {
            let ctr_at = |i: usize| cur_ctr.wrapping_add((i as u64).wrapping_mul(u64::from(lane_stride)));
            if matches!(platform, Platform::SME2) {
                for (w, min_g, kernel) in [
                    (
                        18usize,
                        4usize,
                        ffi_sme2::blake3_servil_sme2_tweak_chain16_strided_h18 as unsafe extern "C" fn(*const u8, u64, *const u32, u64, *mut u8, u64) -> u64,
                    ),
                    (16usize, 1usize, ffi_sme2::blake3_servil_sme2_tweak_chain16_strided),
                ] {
                    let g = (seg_len - done) / w;
                    if g >= min_g {
                        // Sound: `Platform::SME2` verified FEAT_SME2; kernel checks SVL == 16 and
                        // TPIDR2_EL0 before entering streaming mode; slices cover `w * g` non-wrapping lanes.
                        let svl = unsafe {
                            kernel(
                                seg_in[done..].as_ptr().cast(),
                                g as u64,
                                key.as_ptr(),
                                flags_steps_stride,
                                seg_out[done..].as_mut_ptr().cast(),
                                ctr_at(done),
                            )
                        };
                        if svl == 16 {
                            crate::ran_kernel(kernel as *const ());
                            done += g * w;
                        }
                    }
                }
            }
            if matches!(platform, Platform::NEON | Platform::SME2) {
                let g11 = (seg_len - done) / 11;
                if g11 > 0 {
                    crate::ran_kernel(ffi_neon::blake3_servil_neon_p11_tweak_chain16_strided as *const ());
                    // Sound: AArch64 NEON is architectural; slices cover `11 * g11` non-wrapping lanes.
                    unsafe {
                        ffi_neon::blake3_servil_neon_p11_tweak_chain16_strided(
                            seg_in[done..].as_ptr().cast(),
                            g11 as u64,
                            key.as_ptr(),
                            flags_steps_stride,
                            seg_out[done..].as_mut_ptr().cast(),
                            ctr_at(done),
                        );
                    }
                    done += g11 * 11;
                }
            }
        }

        #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
        {
            let mut ctrs = [0u64; 16];
            while seg_len - done >= 4 {
                let take = ((seg_len - done) & !3).min(16);
                for (i, slot) in ctrs[..take].iter_mut().enumerate() {
                    *slot = cur_ctr.wrapping_add(((done + i) as u64).wrapping_mul(u64::from(lane_stride)));
                }
                let got =
                    crate::cortex_m::compress_chains_16_mve(&seg_in[done..done + take], &ctrs[..take], steps, key, root_flags, &mut seg_out[done..done + take]);
                if got == 0 {
                    break;
                }
                done += got;
            }
        }

        for i in done..seg_len {
            let mut state = seg_in[i];
            let mut ctr = cur_ctr.wrapping_add((i as u64).wrapping_mul(u64::from(lane_stride)));
            for _ in 0..steps {
                state = compress_one_at::<16>(&state, ctr, key, flags, platform);
                ctr = ctr.wrapping_add(1);
            }
            seg_out[i] = state;
        }
        offset += seg_len;
    }
}

/// Compress `inputs.len()` 32-byte single-block messages at consecutive 64-bit
/// counters `start_counter.wrapping_add(i as u64)` without materializing a
/// counter array.
pub(crate) fn compress_many_32_seq_on<const OUT: usize>(
    inputs: &[[u8; 32]],
    start_counter: u64,
    key: &CVWords,
    flags: u8,
    outputs: &mut [[u8; OUT]],
    platform: Platform,
) {
    const { assert!(OUT == 16 || OUT == 32, "compress_many_32_seq output width must be 16 or 32") };
    assert_eq!(inputs.len(), outputs.len(), "inputs and outputs must have the same length");
    if outputs.is_empty() {
        return;
    }
    #[allow(unused_variables)]
    let root_flags = tweak_root_flags::<OUT>(flags);
    let mut offset = 0usize;
    while offset < outputs.len() {
        let cur_ctr = start_counter.wrapping_add(offset as u64);
        let seg_len = non_wrap_u32_len(cur_ctr, outputs.len() - offset);
        let seg_in = &inputs[offset..offset + seg_len];
        let seg_out = &mut outputs[offset..offset + seg_len];
        let mut done = 0usize;

        #[cfg(target_arch = "x86_64")]
        {
            if matches!(platform, Platform::AVX512) {
                for (w, kernel) in [
                    (32usize, ffi_x86::blake3_servil_avx512_tweak_seq32_x32 as unsafe extern "sysv64" fn(*const u8, u64, u64, *const u32, u32, *mut u8)),
                    (16usize, ffi_x86::blake3_servil_avx512_tweak_seq32),
                ] {
                    let g = (seg_len - done) / w;
                    if g > 0 {
                        let ctr = cur_ctr.wrapping_add(done as u64);
                        crate::ran_kernel(kernel as *const ());
                        // Sound: `Platform::AVX512` verified AVX-512F+VL; slices cover `w * g` lanes
                        // without `u32` counter wrap.
                        unsafe { kernel(seg_in[done..].as_ptr().cast(), ctr, g as u64, key.as_ptr(), root_flags, seg_out[done..].as_mut_ptr().cast()) };
                        done += g * w;
                    }
                }
            }
            if matches!(platform, Platform::AVX2 | Platform::AVX512) {
                let g9 = avx2_p9_groups(seg_len - done);
                if g9 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_tweak_seq32_p9 as *const ());
                    // Sound: `Platform::AVX2`/`AVX512` verified AVX2; slices cover `9 * g9` lanes
                    // without `u32` counter wrap.
                    unsafe {
                        ffi_x86::blake3_servil_avx2_tweak_seq32_p9(
                            seg_in[done..].as_ptr().cast(),
                            ctr,
                            g9 as u64,
                            key.as_ptr(),
                            root_flags,
                            seg_out[done..].as_mut_ptr().cast(),
                        );
                    }
                    done += g9 * 9;
                }
                let g8 = (seg_len - done) / 8;
                if g8 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_tweak_seq32 as *const ());
                    // Sound: `Platform::AVX2`/`AVX512` verified AVX2; slices cover `8 * g8` lanes
                    // without `u32` counter wrap.
                    unsafe {
                        ffi_x86::blake3_servil_avx2_tweak_seq32(
                            seg_in[done..].as_ptr().cast(),
                            ctr,
                            g8 as u64,
                            key.as_ptr(),
                            root_flags,
                            seg_out[done..].as_mut_ptr().cast(),
                        );
                    }
                    done += g8 * 8;
                }
            }
        }

        #[cfg(target_arch = "aarch64")]
        {
            if matches!(platform, Platform::SME2) {
                for (w, min_g, kernel) in [
                    (
                        19usize,
                        4usize,
                        ffi_sme2::blake3_servil_sme2_tweak_seq32_h19 as unsafe extern "C" fn(*const u8, u64, u64, *const u32, u32, *mut u8) -> u64,
                    ),
                    (16usize, 1usize, ffi_sme2::blake3_servil_sme2_tweak_seq32),
                ] {
                    let g = (seg_len - done) / w;
                    if g >= min_g {
                        let ctr = cur_ctr.wrapping_add(done as u64);
                        // Sound: `Platform::SME2` verified FEAT_SME2; kernel checks SVL == 16 and
                        // TPIDR2_EL0 before entering streaming mode; slices cover `w * g` lanes
                        // without `u32` counter wrap.
                        let svl =
                            unsafe { kernel(seg_in[done..].as_ptr().cast(), ctr, g as u64, key.as_ptr(), root_flags, seg_out[done..].as_mut_ptr().cast()) };
                        if svl == 16 {
                            crate::ran_kernel(kernel as *const ());
                            done += g * w;
                        }
                    }
                }
            }
            if matches!(platform, Platform::NEON | Platform::SME2) {
                let g11 = (seg_len - done) / 11;
                if g11 > 0 {
                    let ctr = cur_ctr.wrapping_add(done as u64);
                    crate::ran_kernel(ffi_neon::blake3_servil_neon_p11_tweak_seq32 as *const ());
                    // Sound: AArch64 NEON is architectural; slices cover `11 * g11` lanes
                    // without `u32` counter wrap.
                    unsafe {
                        ffi_neon::blake3_servil_neon_p11_tweak_seq32(
                            seg_in[done..].as_ptr().cast(),
                            ctr,
                            g11 as u64,
                            key.as_ptr(),
                            root_flags,
                            seg_out[done..].as_mut_ptr().cast(),
                        );
                    }
                    done += g11 * 11;
                }
            }
        }

        #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
        {
            let mut ctrs = [0u64; 16];
            while seg_len - done >= 4 {
                let take = ((seg_len - done) & !3).min(16);
                for (i, slot) in ctrs[..take].iter_mut().enumerate() {
                    *slot = cur_ctr.wrapping_add((done + i) as u64);
                }
                let got = hash_packed_tweak_groups::<OUT>(
                    seg_in[done..done + take].as_flattened(),
                    32,
                    &ctrs[..take],
                    key,
                    flags,
                    &mut seg_out[done..done + take],
                    platform,
                );
                if got == 0 {
                    break;
                }
                done += got;
            }
        }

        let rem = seg_len - done;
        if rem > 0 {
            #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
            let use_padded = (3..=16).contains(&rem);
            #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
            let use_padded = false;
            if use_padded {
                let mut ctrs = [0u64; 16];
                for (i, slot) in ctrs[..rem].iter_mut().enumerate() {
                    *slot = cur_ctr.wrapping_add((done + i) as u64);
                }
                let got = hash_packed_tweak_groups::<OUT>(seg_in[done..].as_flattened(), 32, &ctrs[..rem], key, flags, &mut seg_out[done..], platform);
                done += got;
            }
            for i in done..seg_len {
                seg_out[i] = compress_one_at::<OUT>(&seg_in[i], cur_ctr.wrapping_add(i as u64), key, flags, platform);
            }
        }
        offset += seg_len;
    }
}

#[cfg(target_arch = "x86_64")]
type Chain16Fn = unsafe extern "sysv64" fn(*const u8, u64, *const u32, u64, *mut u8, *const u64);
#[cfg(target_arch = "aarch64")]
type Chain16Fn = unsafe extern "C" fn(*const u8, u64, *const u32, u64, *mut u8, *const u64);

// The same one-group ABI on x86 and NEON. Keep NEON scratch out of the
// common frame, and let x86 specialize the call for each kernel width.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[cfg_attr(target_arch = "x86_64", inline(always))]
#[cfg_attr(target_arch = "aarch64", inline(never))]
fn chain16_tail<const W: usize>(kernel: Chain16Fn, init: &[[u8; 16]], counters: &[u64], key: &CVWords, flags_and_steps: u64, out: &mut [[u8; 16]]) {
    let rem = out.len();
    assert!(rem > 0 && rem < W, "chain tail count must be in 1..{W}");
    use core::mem::MaybeUninit;
    // Write each lane once: copying over an already zeroed group adds work
    // to exactly the small batches this path is meant to accelerate.
    let mut pad_in = [MaybeUninit::uninit(); W];
    let mut pad_ctrs = [MaybeUninit::uninit(); W];
    pad_in[..rem].write_copy_of_slice(init);
    pad_in[rem..].fill(MaybeUninit::new([0; 16]));
    pad_ctrs[..rem].write_copy_of_slice(counters);
    pad_ctrs[rem..].fill(MaybeUninit::new(0));
    let mut pad_out = MaybeUninit::<[[u8; 16]; W]>::uninit();
    crate::ran_kernel(kernel as *const ());
    // Sound: callers select a verified W-lane kernel and nonzero steps.
    // Both inputs contain W initialized lanes. One group writes all W
    // digests, including the padded lanes, before we take the real prefix.
    unsafe {
        kernel(pad_in.as_ptr().cast(), 1, key.as_ptr(), flags_and_steps, pad_out.as_mut_ptr().cast(), pad_ctrs.as_ptr().cast());
        out.copy_from_slice(&pad_out.assume_init_ref()[..rem]);
    }
}

/// Evaluate `steps` iterated 16-byte single-block compressions per lane,
/// advancing each lane's 64-bit counter by `1` on each step.
pub(crate) fn compress_chains_16_on(init: &[[u8; 16]], base_counters: &[u64], steps: u32, key: &CVWords, flags: u8, out: &mut [[u8; 16]], platform: Platform) {
    assert_eq!(init.len(), out.len(), "init and out must have the same length");
    assert_eq!(base_counters.len(), out.len(), "base_counters and out must have the same length");
    if out.is_empty() {
        return;
    }
    if steps == 0 {
        out.copy_from_slice(init);
        return;
    }
    #[allow(unused_variables)]
    let root_flags = flags | CHUNK_START | CHUNK_END | ROOT;
    #[allow(unused_variables)]
    let flags_and_steps = u64::from(root_flags) | (u64::from(steps) << 32);
    #[allow(unused_mut)]
    let mut done = 0usize;

    #[cfg(target_arch = "x86_64")]
    {
        let k512_x32: Chain16Fn = ffi_x86::blake3_servil_avx512_tweak_chain16_x32;
        let k512: Chain16Fn = ffi_x86::blake3_servil_avx512_tweak_chain16;
        let kavx2: Chain16Fn = ffi_x86::blake3_servil_avx2_tweak_chain16;
        done += run_packed_x86(
            out,
            platform,
            crate::platform::wide_avx512(),
            true,
            |out, start, g| {
                crate::ran_kernel(k512_x32 as *const ());
                // Sound: `Platform::AVX512` verified AVX-512F+VL; slices cover `32 * g` lanes from `start`.
                unsafe {
                    k512_x32(
                        init[start..].as_ptr().cast(),
                        g as u64,
                        key.as_ptr(),
                        flags_and_steps,
                        out[start..].as_mut_ptr().cast(),
                        base_counters[start..].as_ptr(),
                    )
                };
            },
            Some(|out: &mut [[u8; 16]]| chain16_tail::<32>(k512_x32, init, base_counters, key, flags_and_steps, out)),
            |out, start, g| {
                crate::ran_kernel(k512 as *const ());
                // Sound: `Platform::AVX512` verified AVX-512F+VL; slices cover `16 * g` lanes from `start`.
                unsafe {
                    k512(
                        init[start..].as_ptr().cast(),
                        g as u64,
                        key.as_ptr(),
                        flags_and_steps,
                        out[start..].as_mut_ptr().cast(),
                        base_counters[start..].as_ptr(),
                    )
                };
            },
            |out| chain16_tail::<16>(k512, init, base_counters, key, flags_and_steps, out),
            |out, start, g| {
                crate::ran_kernel(kavx2 as *const ());
                // Sound: `Platform::AVX2`/`AVX512` verified AVX2; slices cover `8 * g` lanes from `start`.
                unsafe {
                    kavx2(
                        init[start..].as_ptr().cast(),
                        g as u64,
                        key.as_ptr(),
                        flags_and_steps,
                        out[start..].as_mut_ptr().cast(),
                        base_counters[start..].as_ptr(),
                    )
                };
            },
            |out| chain16_tail::<8>(kavx2, init, base_counters, key, flags_and_steps, out),
        );
    }

    #[cfg(target_arch = "aarch64")]
    {
        let ksme2 = ffi_sme2::blake3_servil_sme2_tweak_chain16;
        let kneon: Chain16Fn = ffi_neon::blake3_servil_neon_p11_tweak_chain16;
        done += run_packed_aarch64(
            out,
            platform,
            NEON_TWEAK_PAD_MIN,
            |out, g| {
                // Sound: `Platform::SME2` verified FEAT_SME2; kernel checks SVL == 16 and
                // TPIDR2_EL0 before entering streaming mode; slices cover `16 * g` lanes.
                let svl = unsafe { ksme2(init.as_ptr().cast(), g as u64, key.as_ptr(), flags_and_steps, out.as_mut_ptr().cast(), base_counters.as_ptr()) };
                if svl == 16 {
                    crate::ran_kernel(ksme2 as *const ());
                    true
                } else {
                    false
                }
            },
            |out, start, g| {
                crate::ran_kernel(kneon as *const ());
                // Sound: AArch64 NEON is architectural; slices cover `11 * g` lanes from `start`.
                unsafe {
                    kneon(
                        init[start..].as_ptr().cast(),
                        g as u64,
                        key.as_ptr(),
                        flags_and_steps,
                        out[start..].as_mut_ptr().cast(),
                        base_counters[start..].as_ptr(),
                    )
                };
            },
            |out| chain16_tail::<11>(kneon, init, base_counters, key, flags_and_steps, out),
        );
    }

    #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
    {
        done += crate::cortex_m::compress_chains_16_mve(&init[done..], &base_counters[done..], steps, key, root_flags, &mut out[done..]);
    }

    for i in done..out.len() {
        let mut state = init[i];
        let mut ctr = base_counters[i];
        for _ in 0..steps {
            state = compress_one_at::<16>(&state, ctr, key, flags, platform);
            ctr = ctr.wrapping_add(1);
        }
        out[i] = state;
    }
}

/// Argument block shared by x86-64 (`avx512_tweak_merkle16`, `avx2_tweak_merkle8`)
/// and AArch64 (`sme2_tweak_merkle16`, `neon_tweak_merkle8`) fused Merkle kernels.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[repr(C)]
struct MerkleBatchArgs {
    records: *const u8,
    indices: *const u32,
    leaf_counters: *const u64,
    node_base_ctrs: *const u64,
    key: *const u32,
    out: *mut u8,
    record_stride_bytes: u64,
    height: u64,
    level_stride: u64,
    flags: u64,
}

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const _: () = {
    assert!(core::mem::size_of::<MerkleBatchArgs>() == 80);
    assert!(core::mem::offset_of!(MerkleBatchArgs, records) == 0);
    assert!(core::mem::offset_of!(MerkleBatchArgs, indices) == 8);
    assert!(core::mem::offset_of!(MerkleBatchArgs, leaf_counters) == 16);
    assert!(core::mem::offset_of!(MerkleBatchArgs, node_base_ctrs) == 24);
    assert!(core::mem::offset_of!(MerkleBatchArgs, key) == 32);
    assert!(core::mem::offset_of!(MerkleBatchArgs, out) == 40);
    assert!(core::mem::offset_of!(MerkleBatchArgs, record_stride_bytes) == 48);
    assert!(core::mem::offset_of!(MerkleBatchArgs, height) == 56);
    assert!(core::mem::offset_of!(MerkleBatchArgs, level_stride) == 64);
    assert!(core::mem::offset_of!(MerkleBatchArgs, flags) == 72);
};

/// Argument block for `blake3_servil_sse41_merkle_path` (1-lane SSE4.1 auth-path walker).
#[cfg(target_arch = "x86_64")]
#[repr(C)]
struct MerklePathArgs {
    leaf_out: *mut u8,
    auth_path: *const u8,
    key: *const u32,
    height: u64,
    base_ctr: u64,
    level_stride: u64,
    leaf_index: u64,
    flags: u64,
}

#[cfg(target_arch = "x86_64")]
const _: () = {
    assert!(core::mem::size_of::<MerklePathArgs>() == 64);
    assert!(core::mem::offset_of!(MerklePathArgs, leaf_out) == 0);
    assert!(core::mem::offset_of!(MerklePathArgs, auth_path) == 8);
    assert!(core::mem::offset_of!(MerklePathArgs, key) == 16);
    assert!(core::mem::offset_of!(MerklePathArgs, height) == 24);
    assert!(core::mem::offset_of!(MerklePathArgs, base_ctr) == 32);
    assert!(core::mem::offset_of!(MerklePathArgs, level_stride) == 40);
    assert!(core::mem::offset_of!(MerklePathArgs, leaf_index) == 48);
    assert!(core::mem::offset_of!(MerklePathArgs, flags) == 56);
};

/// Return `true` iff every lane in `[0..count)` stays within a single `u32` low-counter
/// half across all `height` levels (so `t_hi` stays constant inside SIMD Merkle kernels).
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[inline]
fn merkle_batch_no_u32_wrap(node_base_ctrs: &[u64], indices: &[u32], height: usize, level_stride: u64) -> bool {
    if height == 0 {
        return true;
    }
    let Some(max_level_off) = u64::try_from(height - 1).ok().and_then(|h| h.checked_mul(level_stride)) else {
        return false;
    };
    if level_stride > u64::from(u32::MAX) || max_level_off > u64::from(u32::MAX) {
        return false;
    }
    for (&base, &idx) in node_base_ctrs.iter().zip(indices.iter()) {
        let base_lo = base & u64::from(u32::MAX);
        let max_idx_shift = u64::from(idx >> 1);
        if base_lo + max_level_off + max_idx_shift > u64::from(u32::MAX) {
            return false;
        }
    }
    true
}

/// Dispatch non-`u32`-wrapping groups of `W` parallel Merkle paths through
/// `invoke`, advancing `*done` while `invoke` reports success.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn run_merkle_groups<const W: usize>(
    records: &[[u8; 16]],
    record_stride: usize,
    stride_bytes: u64,
    height: usize,
    indices: &[u32],
    leaf_counters: Option<&[u64]>,
    node_base_counters: &[u64],
    level_stride: u64,
    key: &CVWords,
    root_flags: u64,
    out: &mut [[u8; 16]],
    done: &mut usize,
    mut invoke: impl FnMut(&MerkleBatchArgs, u64) -> bool,
) {
    let n = out.len();
    while n - *done >= W {
        let start = *done;
        let mut g = 0usize;
        while start + (g + 1) * W <= n
            && merkle_batch_no_u32_wrap(
                &node_base_counters[start + g * W..start + (g + 1) * W],
                &indices[start + g * W..start + (g + 1) * W],
                height,
                level_stride,
            )
        {
            g += 1;
        }
        if g == 0 {
            break;
        }
        let args = MerkleBatchArgs {
            records: records[start * record_stride..].as_ptr().cast(),
            indices: indices[start..].as_ptr(),
            leaf_counters: leaf_counters.map_or(core::ptr::null(), |lc| lc[start..].as_ptr()),
            node_base_ctrs: node_base_counters[start..].as_ptr(),
            key: key.as_ptr(),
            out: out[start..].as_mut_ptr().cast(),
            record_stride_bytes: stride_bytes,
            height: height as u64,
            level_stride,
            flags: root_flags,
        };
        if !invoke(&args, g as u64) {
            break;
        }
        *done += g * W;
    }
}

/// Fused scalar 32-byte Merkle path walker for wide-ALU x86-64 hosts (Zen 5):
/// keeps `key` and the running 16-byte `node` in registers across all `h` levels
/// with zero `Block` zeroing, zero per-level FFI, and `m[8..15] == 0` pruned.
#[cfg(target_arch = "x86_64")]
#[inline]
fn compress_merkle_path_x86_scalar(
    leaf: &[u8; 16],
    auth_path: &[[u8; 16]],
    leaf_index: u32,
    base_counter: u64,
    level_stride: u64,
    key: &CVWords,
    root_flags: u32,
) -> [u8; 16] {
    #[inline(always)]
    fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(x);
        s[d] = (s[d] ^ s[a]).rotate_right(16);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(12);
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(y);
        s[d] = (s[d] ^ s[a]).rotate_right(8);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(7);
    }
    #[inline(always)]
    fn round32(s: &mut [u32; 16], m: &[u32; 8], r: usize) {
        const P: [[u8; 16]; 7] = [
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
            [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
            [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
            [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
            [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
            [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
            [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
        ];
        let p = P[r];
        let mw = |k: u8| if k < 8 { m[usize::from(k)] } else { 0 };
        g(s, 0, 4, 8, 12, mw(p[0]), mw(p[1]));
        g(s, 1, 5, 9, 13, mw(p[2]), mw(p[3]));
        g(s, 2, 6, 10, 14, mw(p[4]), mw(p[5]));
        g(s, 3, 7, 11, 15, mw(p[6]), mw(p[7]));
        g(s, 0, 5, 10, 15, mw(p[8]), mw(p[9]));
        g(s, 1, 6, 11, 12, mw(p[10]), mw(p[11]));
        g(s, 2, 7, 8, 13, mw(p[12]), mw(p[13]));
        g(s, 3, 4, 9, 14, mw(p[14]), mw(p[15]));
    }
    let mut node = [
        u32::from_le_bytes([leaf[0], leaf[1], leaf[2], leaf[3]]),
        u32::from_le_bytes([leaf[4], leaf[5], leaf[6], leaf[7]]),
        u32::from_le_bytes([leaf[8], leaf[9], leaf[10], leaf[11]]),
        u32::from_le_bytes([leaf[12], leaf[13], leaf[14], leaf[15]]),
    ];
    let mut idx = leaf_index;
    let mut level_base = base_counter;
    for sib_bytes in auth_path {
        let sib = [
            u32::from_le_bytes([sib_bytes[0], sib_bytes[1], sib_bytes[2], sib_bytes[3]]),
            u32::from_le_bytes([sib_bytes[4], sib_bytes[5], sib_bytes[6], sib_bytes[7]]),
            u32::from_le_bytes([sib_bytes[8], sib_bytes[9], sib_bytes[10], sib_bytes[11]]),
            u32::from_le_bytes([sib_bytes[12], sib_bytes[13], sib_bytes[14], sib_bytes[15]]),
        ];
        let m = if (idx & 1) == 0 {
            [node[0], node[1], node[2], node[3], sib[0], sib[1], sib[2], sib[3]]
        } else {
            [sib[0], sib[1], sib[2], sib[3], node[0], node[1], node[2], node[3]]
        };
        idx >>= 1;
        let ctr = level_base.wrapping_add(u64::from(idx));
        level_base = level_base.wrapping_add(level_stride);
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
            u32::try_from(ctr & u64::from(u32::MAX)).expect("masked to u32"),
            u32::try_from(ctr >> 32).expect("shifted to u32"),
            32,
            root_flags,
        ];
        round32(&mut s, &m, 0);
        round32(&mut s, &m, 1);
        round32(&mut s, &m, 2);
        round32(&mut s, &m, 3);
        round32(&mut s, &m, 4);
        round32(&mut s, &m, 5);
        round32(&mut s, &m, 6);
        node = [s[0] ^ s[8], s[1] ^ s[9], s[2] ^ s[10], s[3] ^ s[11]];
    }
    let mut out = [0u8; 16];
    out[0..4].copy_from_slice(&node[0].to_le_bytes());
    out[4..8].copy_from_slice(&node[1].to_le_bytes());
    out[8..12].copy_from_slice(&node[2].to_le_bytes());
    out[12..16].copy_from_slice(&node[3].to_le_bytes());
    out
}

/// Walk a single binary Merkle authentication path of `auth_path.len()` 16-byte siblings.
pub(crate) fn compress_merkle_path_on(
    leaf: &[u8; 16],
    auth_path: &[[u8; 16]],
    leaf_index: u32,
    base_counter: u64,
    level_stride: u64,
    key: &CVWords,
    flags: u8,
    platform: Platform,
) -> [u8; 16] {
    if auth_path.is_empty() {
        return *leaf;
    }
    #[cfg(target_arch = "x86_64")]
    {
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        if matches!(platform, Platform::AVX512) && crate::platform::wide_avx512() {
            crate::ran_kernel(compress_merkle_path_x86_scalar as *const ());
            return compress_merkle_path_x86_scalar(leaf, auth_path, leaf_index, base_counter, level_stride, key, root_flags);
        }
        if matches!(platform, Platform::SSE41 | Platform::AVX2 | Platform::AVX512) {
            let mut node = *leaf;
            let args = MerklePathArgs {
                leaf_out: node.as_mut_ptr(),
                auth_path: auth_path.as_ptr().cast(),
                key: key.as_ptr(),
                height: auth_path.len() as u64,
                base_ctr: base_counter,
                level_stride,
                leaf_index: u64::from(leaf_index),
                flags: u64::from(root_flags),
            };
            crate::ran_kernel(ffi_x86::blake3_servil_sse41_merkle_path as *const ());
            // Sound: `Platform::SSE41`/`AVX2`/`AVX512` guarantees SSE4.1; `args` points to
            // valid `node` (16 B writable), `auth_path` (`height * 16` B readable), and `key` (32 B).
            unsafe {
                ffi_x86::blake3_servil_sse41_merkle_path(&raw const args);
            }
            return node;
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        if matches!(platform, Platform::NEON | Platform::SME2) {
            let mut node = *leaf;
            let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
            crate::ran_kernel(ffi_neon::blake3_servil_aarch64_merkle_path as *const ());
            // Sound: AArch64 integer kernel runs on every AArch64 core; `node` is 16 writable bytes,
            // `auth_path` holds `auth_path.len() * 16` readable bytes, and `key` holds 8 `u32` words.
            unsafe {
                ffi_neon::blake3_servil_aarch64_merkle_path(
                    node.as_mut_ptr(),
                    auth_path.as_ptr().cast(),
                    auth_path.len() as u64,
                    leaf_index,
                    base_counter,
                    level_stride,
                    key.as_ptr(),
                    root_flags,
                );
            }
            return node;
        }
    }
    #[allow(unreachable_code)]
    {
        let mut node = *leaf;
        let mut idx = leaf_index;
        let mut level_base = base_counter;
        let mut pair = [0u8; 32];
        for sib in auth_path {
            if (idx & 1) == 0 {
                pair[..16].copy_from_slice(&node);
                pair[16..].copy_from_slice(sib);
            } else {
                pair[..16].copy_from_slice(sib);
                pair[16..].copy_from_slice(&node);
            }
            idx >>= 1;
            let ctr = level_base.wrapping_add(u64::from(idx));
            level_base = level_base.wrapping_add(level_stride);
            node = compress_one_at::<16>(&pair, ctr, key, flags, platform);
        }
        node
    }
}

/// Walk `out.len()` parallel binary Merkle paths stored at fixed `record_stride` slots in `records`.
pub(crate) fn compress_merkle_paths_on(
    records: &[[u8; 16]],
    record_stride: usize,
    height: usize,
    indices: &[u32],
    leaf_counters: Option<&[u64]>,
    node_base_counters: &[u64],
    level_stride: u64,
    key: &CVWords,
    flags: u8,
    out: &mut [[u8; 16]],
    platform: Platform,
) {
    let n = out.len();
    assert_eq!(indices.len(), n, "indices length must match out length");
    assert_eq!(node_base_counters.len(), n, "node_base_counters length must match out length");
    if let Some(lc) = leaf_counters {
        assert_eq!(lc.len(), n, "leaf_counters length must match out length");
    }
    if n == 0 {
        return;
    }
    let min_stride = height.checked_add(1).expect("merkle height overflow");
    assert!(record_stride >= min_stride, "record_stride {record_stride} must be >= height + 1 ({min_stride})");
    let needed = (n - 1).checked_mul(record_stride).and_then(|v| v.checked_add(min_stride)).expect("records slice length overflow");
    assert!(records.len() >= needed, "records length {} < required {}", records.len(), needed);

    #[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64", all(target_arch = "arm", blake3_cortex_m_mve))), allow(unused_mut))]
    let mut done = 0usize;

    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    let root_flags = u64::from(flags | CHUNK_START | CHUNK_END | ROOT);
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    let stride_bytes = if n >= 8 { u64::try_from(record_stride.checked_mul(16).expect("stride bytes overflow")).expect("stride fits u64") } else { 0 };

    #[cfg(target_arch = "x86_64")]
    {
        if matches!(platform, Platform::AVX512) {
            run_merkle_groups::<16>(
                records,
                record_stride,
                stride_bytes,
                height,
                indices,
                leaf_counters,
                node_base_counters,
                level_stride,
                key,
                root_flags,
                out,
                &mut done,
                |args, g| {
                    crate::ran_kernel(ffi_x86::blake3_servil_avx512_tweak_merkle16 as *const ());
                    // Sound: `Platform::AVX512` verified AVX-512F+VL; all slices cover `16 * g` lanes
                    // and `merkle_batch_no_u32_wrap` verified no `u32` counter wrap across `height`.
                    unsafe { ffi_x86::blake3_servil_avx512_tweak_merkle16(args, g) };
                    true
                },
            );
        }
        if matches!(platform, Platform::AVX2 | Platform::AVX512) {
            run_merkle_groups::<8>(
                records,
                record_stride,
                stride_bytes,
                height,
                indices,
                leaf_counters,
                node_base_counters,
                level_stride,
                key,
                root_flags,
                out,
                &mut done,
                |args, g| {
                    crate::ran_kernel(ffi_x86::blake3_servil_avx2_tweak_merkle8 as *const ());
                    // Sound: `Platform::AVX2`/`AVX512` verified AVX2; all slices cover `8 * g` lanes
                    // and `merkle_batch_no_u32_wrap` verified no `u32` counter wrap across `height`.
                    unsafe { ffi_x86::blake3_servil_avx2_tweak_merkle8(args, g) };
                    true
                },
            );
        }
    }

    #[cfg(target_arch = "aarch64")]
    {
        if matches!(platform, Platform::SME2) {
            run_merkle_groups::<16>(
                records,
                record_stride,
                stride_bytes,
                height,
                indices,
                leaf_counters,
                node_base_counters,
                level_stride,
                key,
                root_flags,
                out,
                &mut done,
                |args, g| {
                    // Sound: `Platform::SME2` verified FEAT_SME2; kernel checks SVL == 16 and
                    // TPIDR2_EL0 before entering streaming mode; slices cover `16 * g` lanes
                    // and `merkle_batch_no_u32_wrap` verified no `u32` counter wrap across `height`.
                    let svl = unsafe { ffi_sme2::blake3_servil_sme2_tweak_merkle16(args, g) };
                    if svl == 16 {
                        crate::ran_kernel(ffi_sme2::blake3_servil_sme2_tweak_merkle16 as *const ());
                        true
                    } else {
                        false
                    }
                },
            );
        }
        if matches!(platform, Platform::NEON | Platform::SME2) {
            run_merkle_groups::<8>(
                records,
                record_stride,
                stride_bytes,
                height,
                indices,
                leaf_counters,
                node_base_counters,
                level_stride,
                key,
                root_flags,
                out,
                &mut done,
                |args, g| {
                    crate::ran_kernel(ffi_neon::blake3_servil_neon_tweak_merkle8 as *const ());
                    // Sound: AArch64 NEON is architectural; all slices cover `8 * g` lanes
                    // and `merkle_batch_no_u32_wrap` verified no `u32` counter wrap across `height`.
                    unsafe { ffi_neon::blake3_servil_neon_tweak_merkle8(args, g) };
                    true
                },
            );
        }
    }

    #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
    {
        done += crate::cortex_m::compress_merkle_paths_mve(
            records,
            record_stride,
            height,
            indices,
            leaf_counters,
            node_base_counters,
            level_stride,
            key,
            flags | CHUNK_START | CHUNK_END | ROOT,
            out,
        );
    }

    for i in done..n {
        let base = i * record_stride;
        let leaf = if let Some(lc) = leaf_counters { compress_one_at::<16>(&records[base], lc[i], key, flags, platform) } else { records[base] };
        out[i] = compress_merkle_path_on(&leaf, &records[base + 1..base + 1 + height], indices[i], node_base_counters[i], level_stride, key, flags, platform);
    }
}

#[cfg(target_arch = "x86_64")]
mod ffi_x86 {
    unsafe extern "sysv64" {
        pub fn blake3_servil_avx512_tweak_chain16_x32(input: *const u8, groups: u64, key: *const u32, flags_and_steps: u64, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx512_tweak_chain16(input: *const u8, groups: u64, key: *const u32, flags_and_steps: u64, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_avx2_tweak_chain16(input: *const u8, groups: u64, key: *const u32, flags_and_steps: u64, out: *mut u8, counters: *const u64);

        pub fn blake3_servil_avx512_tweak_chain16_strided_x32(
            input: *const u8,
            groups: u64,
            key: *const u32,
            flags_steps_stride: u64,
            out: *mut u8,
            start_ctr: u64,
        );
        pub fn blake3_servil_avx512_tweak_chain16_strided(
            input: *const u8,
            groups: u64,
            key: *const u32,
            flags_steps_stride: u64,
            out: *mut u8,
            start_ctr: u64,
        );
        pub fn blake3_servil_avx2_tweak_chain16_strided_p9(
            input: *const u8,
            groups: u64,
            key: *const u32,
            flags_steps_stride: u64,
            out: *mut u8,
            start_ctr: u64,
        );
        pub fn blake3_servil_avx2_tweak_chain16_strided(input: *const u8, groups: u64, key: *const u32, flags_steps_stride: u64, out: *mut u8, start_ctr: u64);

        pub fn blake3_servil_avx512_tweak_range0_x32(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx512_tweak_range0(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx2_tweak_range0_p9(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx2_tweak_range0(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);

        pub fn blake3_servil_avx512_tweak_range16_x32(input16: *const u32, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx512_tweak_range16(input16: *const u32, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx2_tweak_range16(input16: *const u32, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);

        pub fn blake3_servil_avx512_tweak_seq32_x32(inputs: *const u8, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx512_tweak_seq32(inputs: *const u8, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx2_tweak_seq32_p9(inputs: *const u8, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_avx2_tweak_seq32(inputs: *const u8, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);

        pub fn blake3_servil_avx512_tweak_merkle16(args: *const super::MerkleBatchArgs, groups: u64);
        pub fn blake3_servil_avx2_tweak_merkle8(args: *const super::MerkleBatchArgs, groups: u64);
        pub fn blake3_servil_sse41_merkle_path(args: *const super::MerklePathArgs);
    }
}

#[cfg(target_arch = "aarch64")]
mod ffi_sme2 {
    unsafe extern "C" {
        pub fn blake3_servil_sme2_tweak_merkle16(args: *const super::MerkleBatchArgs, groups: u64) -> u64;
        pub fn blake3_servil_sme2_tweak_chain16(
            input: *const u8,
            groups: u64,
            key: *const u32,
            flags_and_steps: u64,
            out: *mut u8,
            counters: *const u64,
        ) -> u64;
        pub fn blake3_servil_sme2_tweak_chain16_strided(
            input: *const u8,
            groups: u64,
            key: *const u32,
            flags_steps_stride: u64,
            out: *mut u8,
            start_ctr: u64,
        ) -> u64;
        pub fn blake3_servil_sme2_tweak_chain16_strided_h18(
            input: *const u8,
            groups: u64,
            key: *const u32,
            flags_steps_stride: u64,
            out: *mut u8,
            start_ctr: u64,
        ) -> u64;
        pub fn blake3_servil_sme2_tweak_range0(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64;
        pub fn blake3_servil_sme2_tweak_range0_h18(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64;
        pub fn blake3_servil_sme2_tweak_range16(input16: *const u32, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64;
        pub fn blake3_servil_sme2_tweak_seq32(inputs: *const u8, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64;
        pub fn blake3_servil_sme2_tweak_seq32_h19(inputs: *const u8, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64;
    }
}

#[cfg(target_arch = "aarch64")]
mod ffi_neon {
    unsafe extern "C" {
        pub fn blake3_servil_neon_p11_tweak_chain16(input: *const u8, groups: u64, key: *const u32, flags_and_steps: u64, out: *mut u8, counters: *const u64);
        pub fn blake3_servil_neon_p11_tweak_chain16_strided(
            input: *const u8,
            groups: u64,
            key: *const u32,
            flags_steps_stride: u64,
            out: *mut u8,
            start_ctr: u64,
        );
        pub fn blake3_servil_neon_p11_tweak_range0(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_neon_p11_tweak_range16(input16: *const u32, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_neon_p11_tweak_seq32(inputs: *const u8, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8);
        pub fn blake3_servil_aarch64_merkle_path(
            leaf_out: *mut u8,
            auth_path: *const u8,
            height: u64,
            leaf_index: u32,
            base_ctr: u64,
            level_stride: u64,
            key: *const u32,
            flags: u32,
        );
        pub fn blake3_servil_neon_tweak_merkle8(args: *const super::MerkleBatchArgs, groups: u64);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ffi_packed::tests::ref_compress_at;
    use crate::{Mode, OUT_LEN};

    #[test]
    fn compress_at_counter_range_and_chains_16_match_reference_and_standard_xof() {
        crate::initialize();
        let key = [0x3Cu8; 32];
        let mut key_words = [0u32; 8];
        for (w, ch) in key_words.iter_mut().zip(key.chunks_exact(4)) {
            *w = u32::from_le_bytes(ch.try_into().unwrap());
        }
        let th = crate::throughput::TreeHasher::new(Mode::Keyed(&key));
        let th_core = crate::throughput::TreeHasher::new(Mode::Keyed(&key)).on_this_core();
        for len in [0usize, 1, 15, 16, 31, 32, 48, 64] {
            let mut input = std::vec![0u8; len];
            for (j, b) in input.iter_mut().enumerate() {
                *b = (j.wrapping_mul(37) ^ 0x5A) as u8;
            }
            // Test t = 2^58 - 1 boundary for compress_at against official keyed XOF seek!
            let boundary_t = (1u64 << 58) - 1;
            let got = th.compress_at(&input, boundary_t);
            let mut xof = blake3::Hasher::new_keyed(&key);
            xof.update(&input);
            let mut reader = xof.finalize_xof();
            reader.set_position(boundary_t * 64);
            let mut xof_out = [0u8; 32];
            reader.fill(&mut xof_out);
            assert_eq!(*got.as_bytes(), xof_out, "compress_at boundary t=2^58-1 len={len}");

            for start in [((0x4u64) << 54) | (0x60u64 << 46), 0xFFFF_FFFAu64, u64::MAX - 127] {
                for count in [0usize, 1, 3, 8, 11, 16, 32, 67, 129, 257] {
                    for hasher in [&th, &th_core] {
                        let mut out32 = std::vec![[0u8; OUT_LEN]; count];
                        hasher.compress_counter_range(&input, start, &mut out32);
                        for i in 0..count {
                            let c = start.wrapping_add(i as u64);
                            let want = ref_compress_at(&key_words, crate::KEYED_HASH, &input, c);
                            assert_eq!(out32[i], want, "counter_range len={len} count={count} i={i}");
                        }
                    }
                }
            }
        }

        // Test compress_chains_16_trunc16 across steps in {0, 1, 3, 7}, counts incl. 17/19/31/33/38/67,
        // and counters wrapping u32::MAX!
        for count in [0usize, 1, 2, 3, 4, 8, 11, 16, 17, 19, 20, 31, 32, 33, 38, 64, 67] {
            let mut init = std::vec![[0u8; 16]; count];
            let mut bases = std::vec![0u64; count];
            for i in 0..count {
                for j in 0..16 {
                    init[i][j] = (i.wrapping_mul(19).wrapping_add(j.wrapping_mul(7))) as u8;
                }
                bases[i] = if i % 5 == 0 { 0x0001_0000_FFFF_FFFEu64.wrapping_add((i % 3) as u64) } else { ((0x9u64) << 54) | ((i as u64) << 2) };
            }
            for steps in [0u32, 1, 3, 7] {
                for hasher in [&th, &th_core] {
                    let mut got = std::vec![[0u8; 16]; count];
                    hasher.compress_chains_16_trunc16(&init, &bases, steps, &mut got);
                    for i in 0..count {
                        let mut st = init[i];
                        let mut c = bases[i];
                        for _ in 0..steps {
                            let full = ref_compress_at(&key_words, crate::KEYED_HASH, &st, c);
                            st.copy_from_slice(&full[..16]);
                            c = c.wrapping_add(1);
                        }
                        assert_eq!(got[i], st, "chains_16 count={count} steps={steps} i={i}");
                    }
                }
            }
        }
    }

    #[test]
    fn compress_chains_16_strided_matches_reference_across_strides_steps_and_wrap() {
        crate::initialize();
        let key = [0x7Eu8; 32];
        let mut key_words = [0u32; 8];
        for (w, ch) in key_words.iter_mut().zip(key.chunks_exact(4)) {
            *w = u32::from_le_bytes(ch.try_into().unwrap());
        }
        let th = crate::throughput::TreeHasher::new(Mode::Keyed(&key));
        let th_core = crate::throughput::TreeHasher::new(Mode::Keyed(&key)).on_this_core();
        for start in [((0x9u64) << 54) | (0x60u64 << 46), 0x0001_0000_FFFF_FFCCu64, 0x0001_0000_FFFF_FFFEu64] {
            for stride in [0u32, 1, 4, 7] {
                for steps in [0u32, 1, 3] {
                    for count in [0usize, 1, 2, 3, 7, 8, 9, 11, 16, 17, 18, 19, 22, 31, 32, 33, 38, 48, 64, 67, 68, 70, 105] {
                        let mut init = std::vec![[0u8; 16]; count];
                        for i in 0..count {
                            for j in 0..16 {
                                init[i][j] = (i.wrapping_mul(43).wrapping_add(j.wrapping_mul(11)) ^ 0x3C) as u8;
                            }
                        }
                        for hasher in [&th, &th_core] {
                            let mut got = std::vec![[0u8; 16]; count];
                            hasher.compress_chains_16_strided_trunc16(&init, start, stride, steps, &mut got);
                            for i in 0..count {
                                let mut st = init[i];
                                let mut c = start.wrapping_add((i as u64).wrapping_mul(u64::from(stride)));
                                for _ in 0..steps {
                                    let full = ref_compress_at(&key_words, crate::KEYED_HASH, &st, c);
                                    st.copy_from_slice(&full[..16]);
                                    c = c.wrapping_add(1);
                                }
                                assert_eq!(got[i], st, "strided start={start:#x} stride={stride} steps={steps} count={count} i={i}");
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn compress_many_32_sequential_matches_reference_across_counts_and_wrap() {
        crate::initialize();
        let key = [0x91u8; 32];
        let mut key_words = [0u32; 8];
        for (w, ch) in key_words.iter_mut().zip(key.chunks_exact(4)) {
            *w = u32::from_le_bytes(ch.try_into().unwrap());
        }
        let th = crate::throughput::TreeHasher::new(Mode::Keyed(&key));
        let th_core = crate::throughput::TreeHasher::new(Mode::Keyed(&key)).on_this_core();
        for start in [((0x6u64) << 54) | (0x60u64 << 46), 0x0001_0000_FFFF_FFFAu64] {
            for count in [0usize, 1, 2, 3, 7, 8, 9, 11, 16, 17, 20, 22, 31, 32, 33, 40, 48, 64, 67] {
                let mut inputs = std::vec![[0u8; 32]; count];
                for i in 0..count {
                    for j in 0..32 {
                        inputs[i][j] = (i.wrapping_mul(53).wrapping_add(j.wrapping_mul(13)) ^ 0x5A) as u8;
                    }
                }
                for hasher in [&th, &th_core] {
                    let mut out16 = std::vec![[0u8; 16]; count];
                    hasher.compress_many_32_sequential_trunc16(&inputs, start, &mut out16);
                    for i in 0..count {
                        let want = ref_compress_at(&key_words, crate::KEYED_HASH, &inputs[i], start.wrapping_add(i as u64));
                        assert_eq!(out16[i], want[..16], "seq32_t16 start={start:#x} count={count} i={i}");
                    }
                }
            }
        }
    }

    #[test]
    fn compress_range0_and_seq32_p9_match_reference_across_platforms_and_wraps() {
        crate::initialize();
        let key = [0x5Du8; 32];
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

        let starts: [u64; 3] = [0, ((0x4u64) << 54) | (123u64 << 14), 0x0000_0001_FFFF_FFFBu64];
        for platform in &platforms {
            for start in starts {
                for count in [0usize, 1, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 22, 31, 32, 33, 47, 48, 64, 67, 99] {
                    let mut out32 = std::vec![[0u8; 32]; count];
                    compress_counter_range_on::<32>(&[], start, &key_words, crate::KEYED_HASH, &mut out32, *platform);
                    let mut out16 = std::vec![[0u8; 16]; count];
                    compress_counter_range_on::<16>(&[], start, &key_words, crate::KEYED_HASH, &mut out16, *platform);
                    for i in 0..count {
                        let want = ref_compress_at(&key_words, crate::KEYED_HASH, &[], start.wrapping_add(i as u64));
                        assert_eq!(out32[i], want, "range0_32 platform={platform:?} start={start:#x} count={count} i={i}");
                        assert_eq!(out16[i], want[..16], "range0_16 platform={platform:?} start={start:#x} count={count} i={i}");
                    }
                }
            }
        }

        // Verify `compress_many_32_sequential_on` on every platform (exercises avx2_tweak_seq32_p9
        // for 9-lane multiples on Platform::AVX2 plus wrap boundary).
        for platform in &platforms {
            for start in [((0x6u64) << 54) | (7u64 << 19), 0x0000_0002_FFFF_FFF9u64] {
                for count in [0usize, 1, 8, 9, 10, 16, 17, 18, 19, 27, 32, 36, 45] {
                    let mut inputs = std::vec![[0u8; 32]; count];
                    for i in 0..count {
                        for j in 0..32 {
                            inputs[i][j] = (i.wrapping_mul(37).wrapping_add(j.wrapping_mul(17)) ^ 0xA3) as u8;
                        }
                    }
                    let mut out32 = std::vec![[0u8; 32]; count];
                    compress_many_32_seq_on::<32>(&inputs, start, &key_words, crate::KEYED_HASH, &mut out32, *platform);
                    let mut out16 = std::vec![[0u8; 16]; count];
                    compress_many_32_seq_on::<16>(&inputs, start, &key_words, crate::KEYED_HASH, &mut out16, *platform);
                    for i in 0..count {
                        let want = ref_compress_at(&key_words, crate::KEYED_HASH, &inputs[i], start.wrapping_add(i as u64));
                        assert_eq!(out32[i], want, "seq32_32 platform={platform:?} start={start:#x} count={count} i={i}");
                        assert_eq!(out16[i], want[..16], "seq32_16 platform={platform:?} start={start:#x} count={count} i={i}");
                    }
                }
            }
        }

        // Public TreeHasher::compress_counter_range(&[], ...) API + causal SIMD dispatch witness:
        // on x86-64 (AVX2/AVX-512) and AArch64 (NEON/SME2), 64-lane empty-input range must stay
        // on SIMD `range0` kernels (at most 1 trailing scalar fallback vs 64 on pre-range0 code).
        let th = crate::throughput::TreeHasher::new(Mode::Keyed(&key));
        let mut pub32 = std::vec![[0u8; 32]; 64];
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        let scalar_before = crate::COUNTED.with(|c| c[crate::Counted::CompressInPlace as usize].get());
        th.compress_counter_range(&[], (0x8u64) << 54, &mut pub32);
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        {
            let scalar_after = crate::COUNTED.with(|c| c[crate::Counted::CompressInPlace as usize].get());
            let det = Platform::detect();
            #[cfg(target_arch = "x86_64")]
            let has_simd_range0 = matches!(det, Platform::AVX512 | Platform::AVX2);
            #[cfg(target_arch = "aarch64")]
            let has_simd_range0 = matches!(det, Platform::SME2 | Platform::NEON);
            if has_simd_range0 {
                assert_eq!(
                    scalar_after - scalar_before,
                    0,
                    "64-lane range0 fell back to {} scalar CompressInPlace calls on {det:?} (expected 0)",
                    scalar_after - scalar_before
                );
            }
            #[cfg(target_arch = "x86_64")]
            if let Some(avx2) = Platform::avx2() {
                // Verify residue-optimal AVX2 p9+p8 packing never strands scalar tails on 16/24/32/64.
                for count in [16usize, 24, 32, 64] {
                    let mut out = std::vec![[0u8; 32]; count];
                    let before = crate::COUNTED.with(|c| c[crate::Counted::CompressInPlace as usize].get());
                    compress_counter_range_on::<32>(&[], (0x4u64) << 54, &key_words, crate::KEYED_HASH, &mut out, avx2);
                    let after = crate::COUNTED.with(|c| c[crate::Counted::CompressInPlace as usize].get());
                    assert_eq!(after - before, 0, "AVX2 range0 count={count} fell back to {} scalar calls", after - before);
                }
            }
        }
        for (i, got) in pub32.iter().enumerate() {
            let want = ref_compress_at(&key_words, crate::KEYED_HASH, &[], ((0x8u64) << 54) + i as u64);
            assert_eq!(*got, want, "TreeHasher range0 i={i}");
        }
    }

    #[test]
    fn merkle_path_and_paths_match_reference_across_platforms_and_wrap() {
        crate::initialize();
        let key = [0x5Du8; 32];
        let mut key_words = [0u32; 8];
        for (w, ch) in key_words.iter_mut().zip(key.chunks_exact(4)) {
            *w = u32::from_le_bytes(ch.try_into().unwrap());
        }
        let ref_path = |leaf: &[u8; 16], auth: &[[u8; 16]], idx_in: u32, base_ctr: u64, level_stride: u64| -> [u8; 16] {
            let mut cur = *leaf;
            let mut idx = idx_in;
            let mut lbase = base_ctr;
            let mut pair = [0u8; 32];
            for sib in auth {
                if (idx & 1) == 0 {
                    pair[..16].copy_from_slice(&cur);
                    pair[16..].copy_from_slice(sib);
                } else {
                    pair[..16].copy_from_slice(sib);
                    pair[16..].copy_from_slice(&cur);
                }
                idx >>= 1;
                let ctr = lbase.wrapping_add(u64::from(idx));
                lbase = lbase.wrapping_add(level_stride);
                let full = ref_compress_at(&key_words, crate::KEYED_HASH, &pair, ctr);
                cur.copy_from_slice(&full[..16]);
            }
            cur
        };

        let mut platforms = std::vec![Platform::detect()];
        #[cfg(target_arch = "x86_64")]
        {
            if let Some(p) = Platform::avx2() {
                platforms.push(p);
            }
            if let Some(p) = Platform::sse41() {
                platforms.push(p);
            }
        }
        #[cfg(target_arch = "aarch64")]
        {
            platforms.push(Platform::NEON);
        }

        // 1. Single-path compress_merkle_path_on across all platforms, heights 0..14, and u32 wrap.
        for platform in &platforms {
            for height in [0usize, 1, 2, 8, 14] {
                let leaf = [0x33u8; 16];
                let mut auth = std::vec![[0u8; 16]; height];
                for (h, slot) in auth.iter_mut().enumerate() {
                    for (j, b) in slot.iter_mut().enumerate() {
                        *b = (h.wrapping_mul(41).wrapping_add(j.wrapping_mul(19)) ^ 0x7E) as u8;
                    }
                }
                for (base_ctr, stride) in [(((0xBu64) << 54) | (1u64 << 14), 1u64 << 14), (0x0000_0001_FFFF_FFE0u64, 16u64)] {
                    for idx in [0u32, 1, 5, 0x2AAA, 0x3FFF] {
                        let got = compress_merkle_path_on(&leaf, &auth, idx, base_ctr, stride, &key_words, crate::KEYED_HASH, *platform);
                        let want = ref_path(&leaf, &auth, idx, base_ctr, stride);
                        assert_eq!(got, want, "merkle_path platform={platform:?} h={height} idx={idx} base={base_ctr:#x}");
                    }
                }
            }
        }

        // 2. Batched compress_merkle_paths_on across counts, heights, strides, with/without leaf hash, and u32 wrap.
        for platform in &platforms {
            for count in [0usize, 1, 4, 7, 8, 9, 15, 16, 17, 24, 32] {
                for height in [0usize, 1, 2, 11] {
                    let record_stride = height + 2;
                    let mut records = std::vec![[0u8; 16]; count * record_stride];
                    for (s, slot) in records.iter_mut().enumerate() {
                        for (j, b) in slot.iter_mut().enumerate() {
                            *b = (s.wrapping_mul(29).wrapping_add(j.wrapping_mul(13)) ^ 0xC3) as u8;
                        }
                    }
                    let indices: std::vec::Vec<u32> = (0..count).map(|i| ((i as u32).wrapping_mul(137).wrapping_add(5)) & 0x7FF).collect();
                    let leaf_ctrs: std::vec::Vec<u64> = (0..count).map(|i| ((0x5u64) << 54) | ((i as u64) << 11) | u64::from(indices[i])).collect();
                    for wrap in [false, true] {
                        let level_stride = 1u64 << 11;
                        let node_bases: std::vec::Vec<u64> = (0..count)
                            .map(|i| {
                                if wrap && i == count.saturating_sub(1) {
                                    0x0000_0003_FFFF_F000u64
                                } else {
                                    ((0x6u64) << 54) | ((i as u64) << 15) | (1u64 << 11)
                                }
                            })
                            .collect();
                        for with_leaf in [false, true] {
                            let lc = if with_leaf { Some(leaf_ctrs.as_slice()) } else { None };
                            let mut out = std::vec![[0u8; 16]; count];
                            compress_merkle_paths_on(
                                &records,
                                record_stride,
                                height,
                                &indices,
                                lc,
                                &node_bases,
                                level_stride,
                                &key_words,
                                crate::KEYED_HASH,
                                &mut out,
                                *platform,
                            );
                            for i in 0..count {
                                let base = i * record_stride;
                                let leaf = if with_leaf {
                                    let f = ref_compress_at(&key_words, crate::KEYED_HASH, &records[base], leaf_ctrs[i]);
                                    f[..16].try_into().unwrap()
                                } else {
                                    records[base]
                                };
                                let want = ref_path(&leaf, &records[base + 1..base + 1 + height], indices[i], node_bases[i], level_stride);
                                assert_eq!(out[i], want, "merkle_paths platform={platform:?} n={count} h={height} leaf={with_leaf} wrap={wrap} i={i}");
                            }
                        }
                    }
                }
            }
        }

        // 3. Public TreeHasher APIs + causal witness (zero CompressInPlace on 16-lane FORS & 14-level HT on SIMD hosts).
        let th = crate::throughput::TreeHasher::new(Mode::Keyed(&key)).on_this_core();
        let leaf = [0xABu8; 16];
        let auth = [[0xCDu8; 16]; 14];
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        let before_p = crate::COUNTED.with(|c| c[crate::Counted::CompressInPlace as usize].get());
        let root = th.compress_merkle_path_trunc16(&leaf, &auth, 0x1234, ((0xBu64) << 54) | (1u64 << 14), 1u64 << 14);
        assert_eq!(root, ref_path(&leaf, &auth, 0x1234, ((0xBu64) << 54) | (1u64 << 14), 1u64 << 14));
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        {
            let after_p = crate::COUNTED.with(|c| c[crate::Counted::CompressInPlace as usize].get());
            assert_eq!(after_p - before_p, 0, "fused merkle_path fell back to CompressInPlace");
        }

        let records = [[0x42u8; 16]; 16 * 12];
        let indices = [0u32, 1, 2, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 1365, 682, 2047, 1024];
        let leaf_ctrs: [u64; 16] = core::array::from_fn(|i| ((0x5u64) << 54) | ((i as u64) << 11) | u64::from(indices[i]));
        let node_bases: [u64; 16] = core::array::from_fn(|i| ((0x6u64) << 54) | ((i as u64) << 15) | (1u64 << 11));
        let mut out16 = [[0u8; 16]; 16];
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        let before_b = crate::COUNTED.with(|c| c[crate::Counted::CompressInPlace as usize].get());
        th.compress_merkle_paths_trunc16(&records, 12, 11, &indices, Some(&leaf_ctrs), &node_bases, 1u64 << 11, &mut out16);
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        {
            let after_b = crate::COUNTED.with(|c| c[crate::Counted::CompressInPlace as usize].get());
            let det = Platform::detect();
            #[cfg(target_arch = "x86_64")]
            let has_batch_merkle = matches!(det, Platform::AVX512 | Platform::AVX2);
            #[cfg(target_arch = "aarch64")]
            let has_batch_merkle = matches!(det, Platform::SME2 | Platform::NEON);
            if has_batch_merkle {
                assert_eq!(after_b - before_b, 0, "16-lane FORS merkle_paths fell back to CompressInPlace on {det:?}");
            }
        }
        for i in 0..16 {
            let f = ref_compress_at(&key_words, crate::KEYED_HASH, &records[i * 12], leaf_ctrs[i]);
            let want = ref_path(f[..16].try_into().unwrap(), &records[i * 12 + 1..i * 12 + 12], indices[i], node_bases[i], 1u64 << 11);
            assert_eq!(out16[i], want, "TreeHasher FORS 16x11 i={i}");
        }

        // 4. Exercise >= 76-lane batches (triggers Apple SME2 sep-hybrid h18/h19 & AVX2 p9+p8 Frobenius).
        for count in [72usize, 76, 95, 113, 144] {
            let mut r0_out = std::vec![[0u8; 32]; count];
            let th_bulk = crate::throughput::TreeHasher::new(Mode::Keyed(&key));
            th_bulk.compress_counter_range(&[], (0x8u64) << 54, &mut r0_out);
            for (i, got) in r0_out.iter().enumerate() {
                assert_eq!(*got, ref_compress_at(&key_words, crate::KEYED_HASH, &[], ((0x8u64) << 54) + i as u64));
            }
            let in16: std::vec::Vec<[u8; 16]> = (0..count).map(|i| [(i as u8).wrapping_mul(17); 16]).collect();
            let mut ch_out = std::vec![[0u8; 16]; count];
            th_bulk.compress_chains_16_strided_trunc16(&in16, (0x9u64) << 54, 4, 4, &mut ch_out);
            for i in 0..count {
                let mut st = in16[i];
                for s in 0..4u64 {
                    let f = ref_compress_at(&key_words, crate::KEYED_HASH, &st, ((0x9u64) << 54) + (i as u64) * 4 + s);
                    st.copy_from_slice(&f[..16]);
                }
                assert_eq!(ch_out[i], st, "strided h18 count={count} i={i}");
            }
            let in32: std::vec::Vec<[u8; 32]> = (0..count).map(|i| [(i as u8).wrapping_mul(23); 32]).collect();
            let mut s32_out = std::vec![[0u8; 16]; count];
            th_bulk.compress_many_32_sequential_trunc16(&in32, (0x6u64) << 54, &mut s32_out);
            for i in 0..count {
                let f = ref_compress_at(&key_words, crate::KEYED_HASH, &in32[i], ((0x6u64) << 54) + i as u64);
                assert_eq!(s32_out[i], f[..16], "seq32 h19 count={count} i={i}");
            }
            let in64: std::vec::Vec<[u8; 64]> = (0..count).map(|i| [(i as u8).wrapping_mul(31); 64]).collect();
            let ctrs64: std::vec::Vec<u64> = (0..count).map(|i| ((0xAu64) << 54) | ((i as u64) * 3)).collect();
            let mut q64_out = std::vec![[0u8; 16]; count];
            th_bulk.compress_many_at_trunc16(&in64, &ctrs64, &mut q64_out);
            for i in 0..count {
                let f = ref_compress_at(&key_words, crate::KEYED_HASH, &in64[i], ctrs64[i]);
                assert_eq!(q64_out[i], f[..16], "packed_tweak64 h19 count={count} i={i}");
            }
        }
        let th_bulk = crate::throughput::TreeHasher::new(Mode::Keyed(&key));
        let mut out16_bulk = [[0u8; 16]; 16];
        th_bulk.compress_merkle_paths_trunc16(&records, 12, 11, &indices, Some(&leaf_ctrs), &node_bases, 1u64 << 11, &mut out16_bulk);
        assert_eq!(out16_bulk, out16, "bulk SME2 FORS 16x11 mismatch vs on_this_core");
    }

    #[test]
    fn merkle_paths_single_lane_ignores_unused_stride_bytes() {
        crate::initialize();
        let th = crate::throughput::TreeHasher::new(Mode::Plain);
        let leaf = [42u8; 16];
        let mut out = [[0u8; 16]];
        // Single lane (n == 1, height == 0) satisfies the documented contract even with
        // record_stride == usize::MAX; byte stride is only used by >= 8-lane SIMD batches.
        th.compress_merkle_paths_trunc16(&[leaf], usize::MAX, 0, &[0], None, &[0], 0, &mut out);
        assert_eq!(out, [leaf]);

        let mut out_hashed = [[0u8; 16]];
        th.compress_merkle_paths_trunc16(&[leaf], usize::MAX, 0, &[0], Some(&[7]), &[0], 0, &mut out_hashed);
        assert_eq!(out_hashed[0], th.compress_at(&leaf, 7).as_bytes()[..16]);
    }
}
