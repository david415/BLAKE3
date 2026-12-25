# Audit of `cr-01-core-entry` (BLAKE3-Servil, commit `db6038ea`)

**Result:** no Critical or High defects are confirmed in this partition. I found two Low-severity defects, both in `src/ct.rs`, and several items that cannot be confirmed or refuted without files outside this partition.

Nothing was compiled or run; every conclusion is from reading the listing, and line numbers are counted from it. `platform.rs`, `tree.rs`, `hasher.rs`, `incremental.rs`, `self_test.rs`, the `ffi_*` modules, `build/*.rs` and the assembly are not in this partition, so claims that depend on them are listed as open items, not findings.

---

## Finding 1 — Unaligned 64-bit loads in `eq_32` on strict-alignment AArch64 bare-metal

- **Severity:** Low (Medium if pre-MMU or `SCTLR_ELx.A=1` use on `aarch64-unknown-none` is a supported configuration).
- **Location:** `src/ct.rs:52-86`, `eq_32`, AArch64 arm (the `ldp` instructions at lines 61-62 and 66-67).
- **Failure scenario:** `Hash` is `#[repr(transparent)]` over `[u8; 32]`, so it has alignment 1. On `aarch64-unknown-none` (listed as supported in the `lib.rs` build requirements), a `Hash == Hash`, `Hash == [u8; 32]` or `Hash == [u8]` comparison at an address that is not 8-byte aligned executes `ldp Xn, Xm, [ptr]` unaligned. With `SCTLR_ELx.A = 1`, or with the stage-1 MMU off on cores that fault unaligned Device-memory accesses, this raises an alignment fault. A typical trigger is early-boot code comparing an image digest held in a packed header. As far as I recall, rustc builds this target with `+strict-align` for this reason, but that does not apply to hand-written `asm!`.
- **Evidence:** the cfg covers every AArch64 OS, while the soundness comment only argues for two:
  ```rust
  #[cfg(all(target_arch = "aarch64", not(miri)))]
  ...
  // Sound: `a` and `b` are valid references to 32 readable bytes each;
  // unaligned `ldp` is architectural on Linux and macOS AArch64.
  ...
  "ldp {a0}, {a1}, [{a}]",
  "ldp {b0}, {b1}, [{b}]",
  ```
  and from `lib.rs`: "AArch64 (Linux GNU/musl, macOS, Windows, and bare-metal `aarch64-unknown-none`)".
- **Recommended fix:** either route `target_os = "none"` AArch64 to a byte-wise or alignment-safe path, or state in the crate docs that unaligned access must be enabled (`SCTLR_ELx.A = 0`, MMU on). The assembly kernels should be checked for the same assumption on unaligned message input.

## Finding 2 — "Branchless integer assembly" guarantee is not true on RISC-V 64 and Cortex-M

- **Severity:** Low.
- **Location:** `src/ct.rs:14-17` (dispatch) and `src/ct.rs:99-109` (`eq_32_portable`); the contract is stated in `src/lib.rs` on `impl PartialEq for Hash`, `PartialEq<[u8; OUT_LEN]>` and `PartialEq<[u8]>`.
- **Failure scenario:** on `riscv64` and `thumbv8m.main-none-eabi[hf]`, MAC-tag comparison runs ordinary Rust whose only protection against an early-exit transformation is `core::hint::black_box`. The standard library documents `black_box` as best-effort and not to be relied on for correctness. I have not shown that current LLVM emits a branch here (the XOR/OR fold normally compiles branch-free). The defect is that the unconditional public guarantee is not enforced by construction on these two targets.
- **Evidence:**
  ```rust
  #[cfg(any(miri, target_arch = "arm", target_arch = "riscv64"))]
  {
      eq_32_portable(a, b)
  }
  ...
      diff |= core::hint::black_box(aw ^ bw);
  }
  core::hint::black_box(diff) == 0
  ```
  against the `lib.rs` doc: "This implementation is constant-time (branchless integer assembly; …)".
- **Recommended fix:** add short `asm!` arms for RISC-V and Thumb-2 like the existing x86-64 and AArch64 ones. Alternatively, weaken the doc for those targets and add a disassembly check to CI.

---

## Invariants verified in this partition

- **Domain flags and IV:** `CHUNK_START=1<<0`, `CHUNK_END=1<<1`, `PARENT=1<<2`, `ROOT=1<<3`, `KEYED_HASH=1<<4`, `DERIVE_KEY_CONTEXT=1<<5`, `DERIVE_KEY_MATERIAL=1<<6` and `IV` match the BLAKE3 spec.
- **Mode mapping:** `Domain::from_mode` gives Plain → (IV, 0), Keyed → `KEYED_HASH`, DeriveKey and DeriveKeyWith → `DERIVE_KEY_MATERIAL`. `Mode::key` branches only on the mode variant, which is public.
- **Parents:** `compress_parents_parallel` ORs in `PARENT`, uses counter 0 with `IncrementCounter::No`, and passes an odd trailing CV through unchanged.
- **Single-chunk root (non-x86/AArch64):** `hash_one_chunk_root` handles 0, 1–63, 64, 65 and 1024 bytes correctly. The empty input gives one zero block with length 0 and `CHUNK_START|CHUNK_END|ROOT`; `CHUNK_START` is set on the last block only when it is the only block.
- **Single-block root (AArch64):** `hash_one_block_root` pads only when the length is not 64 and passes `CHUNK_START` and `CHUNK_END|ROOT`.
- **XOF:** `OutputReader` computes position as `counter*64 + within`, and `set_position` invalidates the cache. A valid cache with `position_within_block == 0` is unreachable. The `fill` assert `buf.len() <= u64::MAX - position` stops the counter passing 2^58−1, so `counter*64` and `counter += …` cannot overflow.
- **x86 lane rounding:** in `hash_many_rounded_slow`, padded lanes duplicate the last input into a 32×32-byte scratch (`lanes ≤ 32`). Peeling advances the counter by `widest` only when incrementing. The empty, power-of-two and over-widest cases reach `platform.hash_many` unchanged. Padding depends only on the public count.
- **`StackVec`:** `len ≤ N` is enforced by indexing in `push`, `extend` and `extend_from_slice`. `T: Copy` means no drop obligations, and a panic during `extend` leaves the old `len`.
- **Constant-time comparison (x86-64/AArch64):** the asm reduces all four words with OR, and the scratch registers are `out`, so they cannot alias the inputs. `lateout` is written only by the final `sete`/`cset`. `pure, readonly, nostack` is accurate.
- **Hex:** `to_hex` and `from_hex` are table-free and branch-free on valid 64-character input; the nibble and mask arithmetic is correct for all byte values.
- **FFI declarations (`os.rs`):** `nfds_t`, `pthread_key_t`, `off_t`, `pollfd` layout and `POLLOUT` match Linux (glibc/musl) and macOS. The module is absent on `target_os = "none"` and Windows, so no libc symbols leak onto bare-metal.
- **SME2 turn:** `hash_serial_from` and `hash_many_serial_from` hold the `Sme2Turn` for the whole hashing call.

## Open items that need other partitions

1. **`initialize()` enforcement.** Three helpers do not run the checked `Platform::detect()`: `hash_one_chunk_root` on RISC-V/Arm uses `Platform::detect_unchecked()`, and AArch64 `hash_one_block_root` and `hash_one_chunk_root` do no detection at all. Enforcement therefore depends on every caller in `tree.rs` and `throughput` having detected first.
2. **Missing length assert.** AArch64 `hash_one_chunk_root` has no `input.len() <= CHUNK_LEN` assert, unlike its non-AArch64 sibling. Safety depends on `neon_hybrid::hash_chunk_slice`.
3. **Safe `__private` hooks with unchecked preconditions.** `hash_independent_one_block` is documented for 0–64-byte messages, and both it and `tree_try_hash_group` take caller `Fn` closures. Check in `ffi_output*` and `TreeHasher::try_hash_group` that lengths are checked and that each closure result is read once; a closure returning a different slice on a second call would otherwise be a time-of-check/time-of-use hole.
4. **`Blocks::from_trusted_slot`.** It is called without an `unsafe` block inside an `unsafe fn` under `unsafe_op_in_unsafe_fn = "deny"`, so it must be a safe function. Its zero-padding invariant is then enforced only by crate visibility.
5. **Version provenance.** `Cargo.toml` at this commit reads `0.20.0+dev`, not `0.21.0`. The comment says `tools/gen-ver.py` stamps the version at release, so confirm the audited commit is the one the tag points to.