//! FFI for wide AVX-512 kernels (`k32`, `p32`, `p16`). Arithmetic, transposition,
//! counter setup and output stores are all in generated assembly.
//! The ABI matches the AArch64 kernel family; see the generator's contract.
use crate::{BLOCK_LEN, CVWords, IncrementCounter, OUT_LEN};

unsafe extern "sysv64" {
    fn blake3_servil_avx512_k32(inputs: *const *const u8, blocks: u64, key: *const u32, counter: u64, packed_flags: u64, out: *mut u8);
    fn blake3_servil_avx512_p32(inputs: *const *const u8, blocks: u64, key: *const u32, counter: u64, packed_flags: u64, out: *mut u8);
    fn blake3_servil_avx512_p16(inputs: *const *const u8, blocks: u64, key: *const u32, counter: u64, packed_flags: u64, out: *mut u8);
}

/// Raw-pointer 32-input entry supporting `.Lindices32` table `0..=3`
/// (`0` = `0..31`, `1` = `i % 2`, `2` = `i % 4`, `3` = `i % 8`).
///
/// # Safety
/// Caller verified AVX-512F; `inputs` points to 32 readable pointers each
/// reaching `blocks * BLOCK_LEN` readable bytes; `blocks` in `1..=16`;
/// `table <= 3`; `out` holds `32 * OUT_LEN` writable bytes.
#[inline(always)]
pub(crate) unsafe fn hash32_raw(
    inputs: *const *const u8,
    blocks: u64,
    key: &CVWords,
    counter: u64,
    increment: IncrementCounter,
    table: u8,
    flags: u8,
    start: u8,
    end: u8,
    out: *mut u8,
) {
    // Debug-only: internal hot-path raw FFI entry; callers guarantee `blocks in 1..=16` and `table <= 3`.
    debug_assert!((1..=16).contains(&blocks) && table <= 3);
    type Kernel = unsafe extern "sysv64" fn(*const *const u8, u64, *const u32, u64, u64, *mut u8);
    let kernel: Kernel = if increment.yes() { blake3_servil_avx512_k32 } else { blake3_servil_avx512_p32 };
    let packed = flags as u64 | (start as u64) << 8 | (end as u64) << 16 | (BLOCK_LEN as u64) << 24 | (table as u64) << 32;
    crate::ran_kernel_width(kernel as *const (), 32);
    // Sound: invariants documented on `hash32_raw`.
    unsafe { kernel(inputs, blocks, key.as_ptr(), counter, packed, out) };
}

/// Raw-pointer 16-input entry (`p16`), optionally adding `.Lindices32` table
/// `table` (`0` = fixed counter, `1` = `i % 2`, `2` = `i % 4`, `3` = `i % 8`;
/// `table > 0` requires `counter == 0` so no 32-bit counter carry occurs).
///
/// # Safety
/// Caller verified AVX-512F; `inputs` points to 16 readable pointers each
/// reaching `blocks * BLOCK_LEN` readable bytes; `blocks` in `1..=16`;
/// `table <= 3` (with `counter == 0` if `table > 0`); `out` holds `16 * OUT_LEN`
/// writable bytes.
#[inline(always)]
pub(crate) unsafe fn hash16_raw(inputs: *const *const u8, blocks: u64, key: &CVWords, counter: u64, table: u8, flags: u8, start: u8, end: u8, out: *mut u8) {
    // Debug-only: internal hot-path raw FFI entry; callers guarantee bounds and `counter == 0` for `table > 0`.
    debug_assert!((1..=16).contains(&blocks) && table <= 3 && (table == 0 || counter == 0));
    let packed = flags as u64 | (start as u64) << 8 | (end as u64) << 16 | (BLOCK_LEN as u64) << 24 | (table as u64) << 32;
    crate::ran_kernel_width(blake3_servil_avx512_p16 as *const (), 16);
    // Sound: invariants documented on `hash16_raw`.
    unsafe { blake3_servil_avx512_p16(inputs, blocks, key.as_ptr(), counter, packed, out) };
}

/// Exactly 32 inputs, each 1..=16 whole blocks, and space for their CVs.
/// Caller has detected AVX-512F. Initial counter increments wrap as u64.
pub(crate) unsafe fn hash32<const N: usize>(
    inputs: &[&[u8; N]],
    key: &CVWords,
    counter: u64,
    increment: IncrementCounter,
    flags: u8,
    start: u8,
    end: u8,
    out: &mut [u8],
) {
    const {
        assert!(N > 0 && N <= 1024 && N % BLOCK_LEN == 0);
    }
    assert_eq!(inputs.len(), 32);
    assert!(out.len() >= 32 * OUT_LEN);
    type Kernel = unsafe extern "sysv64" fn(*const *const u8, u64, *const u32, u64, u64, *mut u8);
    let kernel: Kernel = if increment.yes() { blake3_servil_avx512_k32 } else { blake3_servil_avx512_p32 };
    // Non-faulting stream-position heuristic (not a next-tile readability
    // precondition): enable cross-tile `prefetcht0` once past the first 64 KiB.
    let cross_tile_pf = u64::from(N == crate::CHUNK_LEN && increment.yes() && counter >= 64) << 34;
    let packed = flags as u64 | (start as u64) << 8 | (end as u64) << 16 | (BLOCK_LEN as u64) << 24 | cross_tile_pf;
    crate::ran_kernel_width(kernel as *const (), 32);
    // Sound: every input points at N readable bytes, the key has 8 words,
    // and the bounds above provide 32 outputs. The caller detected AVX-512.
    unsafe { kernel(inputs.as_ptr().cast(), (N / BLOCK_LEN) as u64, key.as_ptr(), counter, packed, out.as_mut_ptr()) };
}

/// Fixed-counter 16-input parent-node entry with the same bounds and raw ABI as
/// `hash32`. Caller detected AVX-512F. Startup uses the same chained control as
/// the other wide entries, with a sixteen-output final case.
pub(crate) unsafe fn hash16<const N: usize>(inputs: &[&[u8; N]], key: &CVWords, counter: u64, flags: u8, start: u8, end: u8, out: &mut [u8]) {
    const {
        assert!(N > 0 && N <= 1024 && N % BLOCK_LEN == 0);
    }
    assert_eq!(inputs.len(), 16);
    assert!(out.len() >= 16 * OUT_LEN);
    let packed = flags as u64 | (start as u64) << 8 | (end as u64) << 16 | (BLOCK_LEN as u64) << 24;
    crate::ran_kernel_width(blake3_servil_avx512_p16 as *const (), 16);
    // Sound: exactly sixteen readable inputs and room for sixteen CVs;
    // the caller supplies the ISA and the key's eight words.
    unsafe { blake3_servil_avx512_p16(inputs.as_ptr().cast(), (N / BLOCK_LEN) as u64, key.as_ptr(), counter, packed, out.as_mut_ptr()) };
}

#[cfg(test)]
pub(crate) fn parent_entry() -> *const () {
    blake3_servil_avx512_p16 as *const ()
}

#[cfg(test)]
pub(crate) fn entries() -> [(&'static str, *const ()); 3] {
    [
        ("AVX-512 k32", blake3_servil_avx512_k32 as *const ()),
        ("AVX-512 p32", blake3_servil_avx512_p32 as *const ()),
        ("AVX-512 p16", blake3_servil_avx512_p16 as *const ()),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec::Vec;

    fn check<const N: usize>() {
        let mut data = vec![[0u8; N]; 32];
        let mut seed = 0xfedcba9876543210u64;
        for row in &mut data {
            for b in row {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                *b = seed as u8;
            }
        }
        let refs: Vec<_> = data.iter().collect();
        for counter in [0, u32::MAX as u64 - 15, 1u64 << 32, u64::MAX - 15] {
            for inc in [IncrementCounter::No, IncrementCounter::Yes] {
                for (flags, start, end) in [(0, 1, 2), (16, 1, 10), (4, 0, 8), (32, 1, 2), (64, 1, 10), (0xa5, 0x5a, 0xff)] {
                    let key = [0x12345678, 0x87654321, 2, 3, 4, 5, 6, 0xfedcba98];
                    let mut got = [0xa5u8; 32 * OUT_LEN + 1];
                    unsafe {
                        hash32(&refs, &key, counter, inc, flags, start, end, &mut got);
                    }
                    if !inc.yes() {
                        let mut got16 = [0xa5u8; 16 * OUT_LEN + 1];
                        unsafe { hash16(&refs[..16], &key, counter, flags, start, end, &mut got16) };
                        assert_eq!(&got16[..16 * OUT_LEN], &got[..16 * OUT_LEN], "p16 N={N} counter={counter} flags={flags}");
                        assert_eq!(got16[16 * OUT_LEN], 0xa5, "p16 output canary");
                    }
                    for (i, input) in refs.iter().enumerate() {
                        let mut cv = key;
                        let c = counter.wrapping_add(if inc.yes() { i as u64 } else { 0 });
                        for (b, block) in input.chunks_exact(BLOCK_LEN).enumerate() {
                            crate::platform::Platform::SSE41.compress_in_place(
                                &mut cv,
                                block.try_into().unwrap(),
                                BLOCK_LEN as u8,
                                c,
                                flags | if b == 0 { start } else { 0 } | if b + 1 == N / BLOCK_LEN { end } else { 0 },
                            );
                        }
                        for w in 0..8 {
                            assert_eq!(&got[i * OUT_LEN + 4 * w..][..4], &cv[w].to_le_bytes(), "N={N} counter={c} flags={flags}");
                        }
                    }
                    assert_eq!(got[32 * OUT_LEN], 0xa5, "output canary");
                }
            }
        }
    }

    #[test]
    fn randomized_counters_flags_and_block_counts() {
        if !crate::platform::avx512_detected() {
            return;
        }
        check::<64>();
        check::<128>();
        check::<192>();
        check::<256>();
        check::<320>();
        check::<384>();
        check::<448>();
        check::<512>();
        check::<576>();
        check::<640>();
        check::<704>();
        check::<768>();
        check::<832>();
        check::<896>();
        check::<960>();
        check::<1024>();
    }

    #[test]
    fn parent16_unaligned_overlapping_output() {
        if !crate::platform::avx512_detected() {
            return;
        }
        for blocks in [1, 16] {
            let n = blocks * BLOCK_LEN;
            let mut input = vec![0u8; 1 + 16 * n];
            crate::test::paint_test_input(&mut input[1..]);
            let original = input.clone();
            let key = *crate::IV;
            let counter = u64::MAX;
            let mut want = [0u8; 16 * OUT_LEN];
            for i in 0..16 {
                let mut cv = key;
                for b in 0..blocks {
                    let at = 1 + i * n + b * BLOCK_LEN;
                    crate::platform::Platform::SSE41.compress_in_place(
                        &mut cv,
                        input[at..at + BLOCK_LEN].try_into().unwrap(),
                        BLOCK_LEN as u8,
                        counter,
                        16 | if b == 0 { 1 } else { 0 } | if b + 1 == blocks { 2 } else { 0 },
                    );
                }
                for w in 0..8 {
                    want[i * OUT_LEN + 4 * w..][..4].copy_from_slice(&cv[w].to_le_bytes());
                }
            }
            let pointers: [*const u8; 16] = core::array::from_fn(|i| input[1 + i * n..].as_ptr());
            unsafe {
                blake3_servil_avx512_p16(
                    pointers.as_ptr(),
                    blocks as u64,
                    key.as_ptr(),
                    counter,
                    16 | (1 << 8) | (2 << 16) | (64 << 24),
                    input.as_mut_ptr().add(1),
                )
            };
            assert_eq!(&input[1..1 + 16 * OUT_LEN], &want);
            assert_eq!(input[0], original[0]);
            assert_eq!(&input[1 + 16 * OUT_LEN..], &original[1 + 16 * OUT_LEN..]);
        }
    }

    #[test]
    fn short_last_blocks_unaligned_and_overlapping_output() {
        if !crate::platform::avx512_detected() {
            return;
        }
        for blocks in [1, 2, 16] {
            let n = blocks * BLOCK_LEN;
            for last_len in [0, 1, 31, 63, 64] {
                // Every input starts one byte past alignment. Compute the
                // reference first, then overwrite the input with the digests.
                let mut data = vec![0u8; 1 + 32 * n];
                for (i, b) in data[1..].iter_mut().enumerate() {
                    *b = ((i * 13 + i / 251) % 251) as u8;
                }
                for i in 0..32 {
                    data[1 + i * n + (blocks - 1) * BLOCK_LEN + last_len..1 + (i + 1) * n].fill(0);
                }
                for inc in [false, true] {
                    let mut input = data.clone();
                    let key = [11, 22, 33, 44, 55, 66, 77, 88];
                    let counter = u32::MAX as u64 - 15;
                    let mut want = [0u8; 32 * OUT_LEN];
                    for i in 0..32 {
                        let mut cv = key;
                        for b in 0..blocks {
                            let at = 1 + i * n + b * BLOCK_LEN;
                            crate::platform::Platform::SSE41.compress_in_place(
                                &mut cv,
                                input[at..at + BLOCK_LEN].try_into().unwrap(),
                                if b + 1 == blocks { last_len as u8 } else { BLOCK_LEN as u8 },
                                counter + if inc { i as u64 } else { 0 },
                                16 | if b == 0 { 1 } else { 0 } | if b + 1 == blocks { 10 } else { 0 },
                            );
                        }
                        for w in 0..8 {
                            want[i * OUT_LEN + 4 * w..][..4].copy_from_slice(&cv[w].to_le_bytes());
                        }
                    }
                    let pointers: [*const u8; 32] = core::array::from_fn(|i| input[1 + i * n..].as_ptr());
                    let packed = 16 | (1 << 8) | (10 << 16) | ((last_len as u64) << 24);
                    unsafe {
                        let kernel = if inc { blake3_servil_avx512_k32 } else { blake3_servil_avx512_p32 };
                        kernel(pointers.as_ptr(), blocks as u64, key.as_ptr(), counter, packed, input.as_mut_ptr().add(1));
                    }
                    assert_eq!(&input[1..1 + 32 * OUT_LEN], &want, "blocks={blocks} last_len={last_len} increment={inc}");
                    assert_eq!(input[0], data[0], "leading canary");
                    assert_eq!(&input[1 + 32 * OUT_LEN..], &data[1 + 32 * OUT_LEN..], "trailing input untouched");
                }
            }
        }
    }

    #[test]
    fn k32_cross_tile_prefetch_bit_matches_reference() {
        if !crate::platform::avx512_detected() {
            return;
        }
        let blocks = 16usize;
        let n = blocks * BLOCK_LEN;
        let mut data = vec![0u8; 64 * n];
        for (i, b) in data.iter_mut().enumerate() {
            *b = ((i * 29 + i / 251) % 251) as u8;
        }
        let key = [11, 22, 33, 44, 55, 66, 77, 88];
        let counter = 64u64;
        let mut want = [0u8; 32 * OUT_LEN];
        for i in 0..32 {
            let mut cv = key;
            for b in 0..blocks {
                let at = i * n + b * BLOCK_LEN;
                crate::platform::Platform::SSE41.compress_in_place(
                    &mut cv,
                    data[at..at + BLOCK_LEN].try_into().unwrap(),
                    BLOCK_LEN as u8,
                    counter + i as u64,
                    if b == 0 { 1 } else { 0 } | if b + 1 == blocks { 2 } else { 0 },
                );
            }
            for w in 0..8 {
                want[i * OUT_LEN + 4 * w..][..4].copy_from_slice(&cv[w].to_le_bytes());
            }
        }
        let pointers: [*const u8; 32] = core::array::from_fn(|i| data[i * n..].as_ptr());
        let packed = (1 << 8) | (2 << 16) | ((BLOCK_LEN as u64) << 24);
        for pf_bit in [0u64, 1u64 << 34] {
            let mut out = [0u8; 32 * OUT_LEN];
            // Sound: `pointers` names 32 full chunks inside `data`, `key` is 8 words, and `out` is 32 CVs.
            unsafe {
                blake3_servil_avx512_k32(pointers.as_ptr(), blocks as u64, key.as_ptr(), counter, packed | pf_bit, out.as_mut_ptr());
            }
            assert_eq!(out, want, "pf_bit={pf_bit:#x}");
        }
    }

    #[test]
    fn k32_mod_tables_match_reference() {
        if !crate::platform::avx512_detected() {
            return;
        }
        let mut data = vec![[0u8; 1024]; 64];
        for (i, chunk) in data.iter_mut().enumerate() {
            for (j, b) in chunk.iter_mut().enumerate() {
                *b = ((i * 37 + j * 13 + 7) & 0xff) as u8;
            }
        }
        let ptrs: [*const u8; 32] = core::array::from_fn(|i| data[i].as_ptr());
        let key = [0x12345678, 0x87654321, 2, 3, 4, 5, 6, 0xfedcba98];
        for (table, modulus) in [(0u8, 32usize), (1, 2), (2, 4), (3, 8)] {
            for counter in [0u64, u32::MAX as u64 - 3, u64::MAX - 3] {
                let mut want = [0u8; 32 * OUT_LEN];
                for (i, chunk) in data[..32].iter().enumerate() {
                    let mut cv = key;
                    let c = counter.wrapping_add((i % modulus) as u64);
                    for (b, block) in chunk.chunks_exact(BLOCK_LEN).enumerate() {
                        crate::platform::Platform::SSE41.compress_in_place(
                            &mut cv,
                            block.try_into().unwrap(),
                            BLOCK_LEN as u8,
                            c,
                            16 | if b == 0 { 1 } else { 0 } | if b + 1 == 16 { 2 } else { 0 },
                        );
                    }
                    for w in 0..8 {
                        want[i * OUT_LEN + 4 * w..][..4].copy_from_slice(&cv[w].to_le_bytes());
                    }
                }
                let mut got = [0xa5u8; 32 * OUT_LEN + 1];
                // Sound: `ptrs` names 32 full chunks inside `data`, `key` is 8 words, `got` has 32 CVs + canary.
                unsafe {
                    hash32_raw(ptrs.as_ptr(), 16, &key, counter, IncrementCounter::Yes, table, 16, 1, 2, got.as_mut_ptr());
                }
                assert_eq!(&got[..32 * OUT_LEN], &want, "k32 table={table} counter={counter}");
                assert_eq!(got[32 * OUT_LEN], 0xa5, "output canary");
                // Also test packed_flags bit 34 (cross-tile prefetch) set alongside bits 33:32 (mod table)
                // to verify masking isolates table index from bit 34 on both k32 and p16.
                let packed_pf = 16u64 | (1 << 8) | (2 << 16) | ((BLOCK_LEN as u64) << 24) | ((table as u64) << 32) | (1u64 << 34);
                let mut got_pf = [0xa5u8; 32 * OUT_LEN + 1];
                // Sound: `ptrs` names 32 full chunks inside `data` (64 chunks allocated so +32000 prefetch stays in-bounds).
                unsafe {
                    blake3_servil_avx512_k32(ptrs.as_ptr(), 16, key.as_ptr(), counter, packed_pf, got_pf.as_mut_ptr());
                }
                assert_eq!(&got_pf[..32 * OUT_LEN], &want, "k32+pf table={table} counter={counter}");
                assert_eq!(got_pf[32 * OUT_LEN], 0xa5, "k32+pf output canary");
                if counter == 0 {
                    for extra in [0u64, 1u64 << 34] {
                        let packed16 = 16u64 | (1 << 8) | (2 << 16) | ((BLOCK_LEN as u64) << 24) | ((table as u64) << 32) | extra;
                        let mut got16 = [0xa5u8; 16 * OUT_LEN + 1];
                        // Sound: `ptrs` names 16 full chunks, `key` is 8 words, `got16` has 16 CVs + canary.
                        unsafe {
                            blake3_servil_avx512_p16(ptrs.as_ptr(), 16, key.as_ptr(), 0, packed16, got16.as_mut_ptr());
                        }
                        if table > 0 {
                            assert_eq!(&got16[..16 * OUT_LEN], &want[..16 * OUT_LEN], "p16 table={table} extra={extra:#x}");
                        }
                        assert_eq!(got16[16 * OUT_LEN], 0xa5, "p16 output canary");
                    }
                    if table > 0 {
                        let mut got16 = [0xa5u8; 16 * OUT_LEN + 1];
                        // Sound: `ptrs` names 16 full chunks, `key` is 8 words, `got16` has 16 CVs + canary.
                        unsafe {
                            hash16_raw(ptrs.as_ptr(), 16, &key, 0, table, 16, 1, 2, got16.as_mut_ptr());
                        }
                        assert_eq!(&got16[..16 * OUT_LEN], &want[..16 * OUT_LEN], "hash16_raw table={table}");
                        assert_eq!(got16[16 * OUT_LEN], 0xa5, "hash16_raw output canary");
                    }
                }
            }
        }
    }

    include!("ffi_avx512_32_guard_tests.rs");
}
