use crate::{BLOCK_LEN, CVWords, IncrementCounter, OUT_LEN};

// Unsafe because this may only be called on platforms supporting AVX-512.
pub unsafe fn compress_in_place(cv: &mut CVWords, block: &[u8; BLOCK_LEN], block_len: u8, counter: u64, flags: u8) {
    // Sound: caller verified AVX-512F+VL support; `cv` and `block` are valid non-overlapping fixed-size references.
    unsafe { ffi::blake3_servil_compress_in_place_avx512(cv.as_mut_ptr(), block.as_ptr(), block_len, counter, flags) }
}

// Unsafe because this may only be called on platforms supporting AVX-512.
pub unsafe fn compress_xof(cv: &CVWords, block: &[u8; BLOCK_LEN], block_len: u8, counter: u64, flags: u8) -> [u8; 64] {
    // Sound: caller verified AVX-512F+VL support; `cv`, `block`, and `out` are valid non-overlapping fixed-size buffers.
    unsafe {
        let mut out = [0u8; 64];
        ffi::blake3_servil_compress_xof_avx512(cv.as_ptr(), block.as_ptr(), block_len, counter, flags, out.as_mut_ptr());
        out
    }
}

// Unsafe because this may only be called on platforms supporting AVX-512.
pub unsafe fn hash_many<const N: usize>(
    inputs: &[&[u8; N]],
    key: &CVWords,
    counter: u64,
    increment_counter: IncrementCounter,
    flags: u8,
    flags_start: u8,
    flags_end: u8,
    out: &mut [u8],
) {
    const { assert!(N > 0 && N % BLOCK_LEN == 0, "hash_many inputs are whole blocks") };
    // Sound: caller verified AVX-512F+VL support; `inputs` holds valid `N`-byte pointers and `out` is checked below to hold `inputs.len() * OUT_LEN` bytes.
    unsafe {
        // Check `out` capacity before calling assembly without multiplying
        // `inputs.len()`.
        assert!(inputs.len() <= out.len() / OUT_LEN);
        // Linux, on a CPU where they pay (platform::wide_avx512): groups of
        // 32 whole chunks take the 32-input kernel, and groups of 16 parent
        // nodes the 16-input one; the rest, every other shape, and every
        // other CPU, the older kernel (BLAKE3 #119/#125).
        let (inputs, counter, out) = {
            let wide = crate::platform::wide_avx512();
            let done = if wide && N == crate::CHUNK_LEN {
                // Bounded iterators own progress, rather than a mutable
                // arithmetic cursor. Every call gets exactly one output group.
                for (group, (batch, outputs)) in inputs.chunks_exact(32).zip(out.chunks_exact_mut(32 * OUT_LEN)).enumerate() {
                    let first = group * 32;
                    crate::avx512_32::hash32(
                        batch,
                        key,
                        counter.wrapping_add(if increment_counter.yes() { first as u64 } else { 0 }),
                        increment_counter,
                        flags,
                        flags_start,
                        flags_end,
                        outputs,
                    );
                }
                let done = inputs.len() / 32 * 32;
                // The old assembly's zero-input path still initializes counters
                // and visits its smaller-width entry points. Do not enter it
                // when the new kernel has already consumed the entire slice.
                if done == inputs.len() {
                    return;
                }
                done
            } else if wide && N == BLOCK_LEN && !increment_counter.yes() && flags & crate::PARENT != 0 {
                // Parent nodes only, not batches of short roots.
                for (batch, outputs) in inputs.chunks_exact(16).zip(out.chunks_exact_mut(16 * OUT_LEN)) {
                    crate::avx512_32::hash16(batch, key, counter, flags, flags_start, flags_end, outputs);
                }
                let done = inputs.len() / 16 * 16;
                if done == inputs.len() {
                    return;
                }
                done
            } else {
                0
            };
            (&inputs[done..], counter.wrapping_add(if increment_counter.yes() { done as u64 } else { 0 }), &mut out[done * OUT_LEN..])
        };
        crate::ran_kernel_width(ffi::blake3_servil_hash_many_avx512 as *const (), inputs.len());
        ffi::blake3_servil_hash_many_avx512(
            inputs.as_ptr() as *const *const u8,
            inputs.len(),
            N / BLOCK_LEN,
            key.as_ptr(),
            counter,
            increment_counter.yes(),
            flags,
            flags_start,
            flags_end,
            out.as_mut_ptr(),
        )
    }
}

/// The most blocks one call of the AVX-512 extended-output kernel makes:
/// its proof covers 1 to 32 (tools/verify/prove_x86.py, xof_many), so a
/// longer output takes one call per 32 blocks and every call stays within
/// what is proved (#163).
pub const XOF_PROVED_BLOCKS: usize = 32;

// Unsafe because this may only be called on platforms supporting AVX-512.
pub unsafe fn xof_many(cv: &CVWords, block: &[u8; BLOCK_LEN], block_len: u8, counter: u64, flags: u8, out: &mut [u8]) {
    assert_eq!(0, out.len() % BLOCK_LEN, "whole blocks only");
    #[cfg(unix)]
    let (counter, out) = {
        let groups = out.len() / (32 * BLOCK_LEN);
        if groups > 0 {
            let done = groups * (32 * BLOCK_LEN);
            let len_flags = u64::from(block_len) | (u64::from(flags) << 8);
            // Sound: caller verified AVX-512F+VL support; `cv` holds 8 u32s, `block` holds
            // 64 bytes, and `out[..done]` holds `groups * 2048` writable bytes.
            crate::ran_kernel(ffi::blake3_servil_xof_many32_avx512 as *const ());
            unsafe { ffi::blake3_servil_xof_many32_avx512(cv.as_ptr(), block.as_ptr(), len_flags, counter, groups, out.as_mut_ptr()) };
            (counter.wrapping_add((groups * 32) as u64), &mut out[done..])
        } else {
            (counter, out)
        }
    };
    for (i, part) in out.chunks_mut(XOF_PROVED_BLOCKS * BLOCK_LEN).enumerate() {
        let blocks = part.len() / BLOCK_LEN;
        assert!((1..=XOF_PROVED_BLOCKS).contains(&blocks), "a call within the proof's 1 to 32 blocks");
        let at = counter.wrapping_add((i * XOF_PROVED_BLOCKS) as u64);
        // Sound: caller verified AVX-512F+VL support; `part` holds `blocks * BLOCK_LEN` writable bytes within the proved 1..=32 range.
        unsafe { ffi::blake3_servil_xof_many_avx512(cv.as_ptr(), block.as_ptr(), block_len, at, flags, part.as_mut_ptr(), blocks) };
    }
}

pub mod ffi {
    unsafe extern "sysv64" {
        pub fn blake3_servil_compress_in_place_avx512(cv: *mut u32, block: *const u8, block_len: u8, counter: u64, flags: u8);
        pub fn blake3_servil_compress_xof_avx512(cv: *const u32, block: *const u8, block_len: u8, counter: u64, flags: u8, out: *mut u8);
        pub fn blake3_servil_hash_many_avx512(
            inputs: *const *const u8,
            num_inputs: usize,
            blocks: usize,
            key: *const u32,
            counter: u64,
            increment_counter: bool,
            flags: u8,
            flags_start: u8,
            flags_end: u8,
            out: *mut u8,
        );
        pub fn blake3_servil_xof_many_avx512(cv: *const u32, block: *const u8, block_len: u8, counter: u64, flags: u8, out: *mut u8, outblocks: usize);
        #[cfg(unix)]
        pub fn blake3_servil_xof_many32_avx512(cv: *const u32, block: *const u8, len_flags: u64, counter: u64, groups: usize, out: *mut u8);
    }
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn test_xof_many32_matches_reference_including_counter_wrap() {
        let Some(crate::platform::Platform::AVX512) = crate::platform::Platform::avx512() else {
            return;
        };
        let cv = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
        let mut block = [0u8; BLOCK_LEN];
        for (i, b) in block.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(17).wrapping_add(3);
        }
        for counter in [0u64, 1, (u32::MAX as u64) - 17, (u32::MAX as u64) - 1, u64::MAX - 5] {
            for nblocks in [32usize, 33, 64, 65, 96] {
                let mut got = vec![0u8; nblocks * BLOCK_LEN];
                #[cfg(unix)]
                crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                // Sound: AVX-512 verified above.
                unsafe { xof_many(&cv, &block, 47, counter, crate::CHUNK_START | crate::CHUNK_END | crate::ROOT, &mut got) };
                #[cfg(unix)]
                {
                    let xof32 = ffi::blake3_servil_xof_many32_avx512 as *const () as usize;
                    let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                    assert!(ran.contains(&xof32), "nblocks={nblocks} must dispatch through blake3_servil_xof_many32_avx512");
                }
                for b in 0..nblocks {
                    let want = crate::test_support::official::compress_xof(
                        &cv,
                        &block,
                        47,
                        counter.wrapping_add(b as u64),
                        crate::CHUNK_START | crate::CHUNK_END | crate::ROOT,
                    );
                    assert_eq!(&got[b * BLOCK_LEN..(b + 1) * BLOCK_LEN], &want[..], "counter={counter:#x} nblocks={nblocks} b={b}");
                }
            }
        }
    }

    #[test]
    fn test_wide_dispatch_groups_tails_and_bounds() {
        if !crate::platform::avx512_detected() {
            return;
        }
        let mut data = std::vec![[0u8; crate::CHUNK_LEN]; 65];
        crate::test::paint_test_input(data.as_flattened_mut());
        let inputs: std::vec::Vec<_> = data.iter().collect();
        let counter = u64::MAX - 15;
        let key = crate::IV;
        let legacy = ffi::blake3_servil_hash_many_avx512 as *const () as usize;
        let wide = crate::platform::wide_avx512();
        for increment in [IncrementCounter::No, IncrementCounter::Yes] {
            for n in [0, 1, 16, 31, 32, 33, 64, 65] {
                let mut out = std::vec![0xa5u8; n * OUT_LEN + 1];
                crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                unsafe { hash_many(&inputs[..n], key, counter, increment, crate::KEYED_HASH, crate::CHUNK_START, crate::CHUNK_END, &mut out) };
                let mut expected_entries = std::collections::BTreeSet::new();
                if wide && n >= 32 {
                    let entry = crate::avx512_32::entries()[if increment.yes() { 0 } else { 1 }].1;
                    expected_entries.insert(entry as usize);
                }
                if !wide || n % 32 != 0 {
                    expected_entries.insert(legacy);
                }
                assert_eq!(crate::RAN_ENTRIES.with(|r| r.borrow().clone()), expected_entries, "dispatch for {n} inputs");
                for (i, &input) in inputs[..n].iter().enumerate() {
                    let mut expected = [0u8; OUT_LEN];
                    crate::platform::Platform::SSE41.hash_many(
                        &[input],
                        key,
                        counter.wrapping_add(if increment.yes() { i as u64 } else { 0 }),
                        crate::IncrementCounter::No,
                        crate::KEYED_HASH,
                        crate::CHUNK_START,
                        crate::CHUNK_END,
                        &mut expected,
                    );
                    assert_eq!(&out[i * OUT_LEN..][..OUT_LEN], &expected);
                }
                assert_eq!(out[n * OUT_LEN], 0xa5, "output canary");
            }
        }
        // Zip must never silently truncate an undersized output. Reject it
        // before entering either assembly kernel or writing any output byte.
        let mut short = [0xa5u8; 32 * OUT_LEN - 1];
        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
            hash_many(&inputs[..32], key, 0, IncrementCounter::Yes, 0, 1, 2, &mut short);
        }));
        assert!(result.is_err());
        assert!(crate::RAN_ENTRIES.with(|r| r.borrow().is_empty()));
        assert!(short.iter().all(|&b| b == 0xa5));

        // A batch of one-block roots still takes the older kernel, not
        // the wide full-chunk path (whose all-length experiment regressed).
        let blocks = [[0x39u8; BLOCK_LEN]; 32];
        let refs: std::vec::Vec<_> = blocks.iter().collect();
        let mut out = [0u8; 32 * OUT_LEN];
        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
        unsafe { hash_many(&refs, key, 0, IncrementCounter::No, 0, crate::CHUNK_START, crate::CHUNK_END | crate::ROOT, &mut out) };
        assert_eq!(crate::RAN_ENTRIES.with(|r| r.borrow().clone()), [legacy].into_iter().collect());
        let mut expected = [0u8; OUT_LEN];
        crate::platform::Platform::SSE41.hash_many(
            &[&blocks[0]],
            key,
            0,
            crate::IncrementCounter::No,
            0,
            crate::CHUNK_START,
            crate::CHUNK_END | crate::ROOT,
            &mut expected,
        );
        assert!(out.chunks_exact(OUT_LEN).all(|bytes| bytes == expected));
    }

    #[test]
    fn test_parent16_dispatch_and_legacy_incrementing_route() {
        if !crate::platform::avx512_detected() {
            return;
        }
        let mut data = std::vec![[0u8; BLOCK_LEN]; 33];
        crate::test::paint_test_input(data.as_flattened_mut());
        let inputs: std::vec::Vec<_> = data.iter().collect();
        let legacy = ffi::blake3_servil_hash_many_avx512 as *const () as usize;
        let parent = crate::avx512_32::parent_entry() as usize;
        let counter = u64::MAX - 7;
        let flags = crate::PARENT | crate::KEYED_HASH;
        let wide = crate::platform::wide_avx512();
        for increment in [IncrementCounter::No, IncrementCounter::Yes] {
            for n in [0, 1, 15, 16, 17, 32, 33] {
                let mut out = std::vec![0xa5u8; n * OUT_LEN + 1];
                crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                unsafe { hash_many(&inputs[..n], crate::IV, counter, increment, flags, 0, 0, &mut out) };
                let mut expected_entries = std::collections::BTreeSet::new();
                if increment.yes() {
                    expected_entries.insert(legacy);
                } else {
                    if wide && n >= 16 {
                        expected_entries.insert(parent);
                    }
                    if !wide || n % 16 != 0 {
                        expected_entries.insert(legacy);
                    }
                }
                assert_eq!(crate::RAN_ENTRIES.with(|r| r.borrow().clone()), expected_entries);
                for (i, &input) in inputs[..n].iter().enumerate() {
                    let mut expected = [0u8; OUT_LEN];
                    crate::platform::Platform::SSE41.hash_many(
                        &[input],
                        crate::IV,
                        counter.wrapping_add(if increment.yes() { i as u64 } else { 0 }),
                        crate::IncrementCounter::No,
                        flags,
                        0,
                        0,
                        &mut expected,
                    );
                    assert_eq!(&out[i * OUT_LEN..][..OUT_LEN], &expected);
                }
                assert_eq!(out[n * OUT_LEN], 0xa5);
            }
        }
    }

    #[test]
    fn test_xof_many() {
        if !crate::platform::avx512_detected() {
            return;
        }
        crate::test::test_xof_many_fn(xof_many);
    }
}
