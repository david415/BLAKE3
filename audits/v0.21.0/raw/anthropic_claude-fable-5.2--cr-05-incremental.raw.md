# Audit result: `cr-05-incremental` (`src/incremental.rs` @ `db6038ea`)

**No confirmed defects in this partition.**

This is from reading the file as supplied; nothing was compiled or run. Symbols defined in other partitions (`hasher::*`, `ChunkState`, `CvStack`, `Domain`, `platform::Sme2Turn`, `chunk_root::*`, `sme2::*`, `each::*`) were treated as opaque. Where a conclusion rests on one of them, it is listed under cross-partition dependencies rather than reported as a finding.

## Invariants verified

### 1. BLAKE3 conformance

- **2^64−1 byte limit.** `gather_part` calls `check_room(input.len())` before any mutation, and `Hasher::count()` includes staged bytes, so `core.count() + stage.len() + incoming ≤ u64::MAX` holds on every ingress. `update_pooled` and `push_group` re-check with `check_input_room`.
- **x86-64 short-update path.** The gate `chunk_counter() < (1u64 << 54) - 1` is arithmetically sufficient: the worst case is `core.count() = 2^64 − 1024` with an empty stage, leaving 1023 bytes of room for at most 64. No overflow is reachable in `chunk_counter * CHUNK_LEN + count`.
- **Lazy CV-stack merge in `push_group`.** I traced counters 0, 16, 32, 48 and 64. Pushing two halves at counter 0 (`push_cv(left, 0)`, `push_cv(right, CHUNKS/2)`) and one CV elsewhere gives stacks `[L8,R8]`, `[P16,G16]`, `[P32,G16]`, `[P32,G16,G16]`, `[P64,G16]`. This matches the popcount rule and keeps the root unflagged until finalisation.
- **`root_output` path selection.** The tail-apart path is taken only when `chunk_state.count() == 0 && counter % (STAGE_LEN/CHUNK_LEN) == 0`. Otherwise the core is cloned and updated serially. Passing `hasher::ones(counter)` to `hasher::above` is the correct post-merge depth; a right-fold over the unmerged stack would be wrong.
- **Stage/boundary arithmetic.** `stage.len() ≤ STAGE_LEN − (core.count() % STAGE_LEN)` holds on every path, including two x86-64 cases where the stage starts off-boundary or beside a partial chunk:
  - the `hold` path, which leaves at most 1024 bytes in the core with an empty stage;
  - the inline `pad_first_block` path, which adds at most 64 bytes to an empty stage.
- **`held_group` implies `push_group`'s precondition.** The stage can only reach `STAGE_LEN` if it started empty at `at == 0`, so the core's chunk is empty and its counter is group-aligned.
- **Loop termination.** Every `gather_part` iteration consumes at least one byte or returns; both `assert!` variants are sound.

### 2. Key independence

- Branches in this file depend only on lengths, counters, platform, `hold`, `pooled`, and `domain.is_plain()`.
- Key material is passed by reference to kernels (`domain.key()`, `fresh_key()`) and is never compared, indexed or used for grouping here.
- `Debug` prints only flags and platform.

### 3. Memory safety

- **`Stage` invariant** (`len ≤ STAGE_LEN`; `buf[..len]` initialised; `buf[..BLOCK_LEN]` zero past `len` when `len > 0`) is preserved by all mutators:
  - `append` zero-fills `[min(n,64)..64]` only when empty, and later appends overwrite forward only.
  - `pad_first_block` asserts `len == 0 && input.len() ≤ 64`.
  - `clone_from` copies `[..max(len,64)]` only when `len > 0`.
  - `clone` copies `MaybeUninit` bitwise, which is sound.
  - `clear` and `take_with` only zero `len`.
- **`first_block`** returns the static zero block when `len == 0`, so uninitialised bytes are never exposed.
- **`take_with`** builds its slice from a raw pointer, but `&mut self` is held for the call and `f: impl FnOnce(&[u8])` is higher-ranked, so the slice cannot escape or alias a mutation.
- **`flush_stage_guarded` and `take_output`** borrow disjoint fields.
- **Auto traits.** There is no interior mutability and there are no raw-pointer fields; auto `Send`/`Sync` are appropriate. `finalize` and `finalize_xof` take `&self` and only read.

### 4. Unwind safety and state machine

- **Poisoning.** `PoisonOnUnwind` covers both core-mutating paths that can run a caller callback (`update_groups_guarded`, `flush_stage_guarded`). It is forgotten on success. The stage is always empty when poison is set.
- **State encoding.** `POISONED = 0x0200` is disjoint from `FINISHING_BIT = 0x0100`. `mark_finishing` asserts first, and `clear_finishing` cannot un-poison. Hint codes above 253 are unreachable from `from_hint`.
- **Poison checks.** A non-empty update on a poisoned hasher reaches `panic_room`, which calls `assert_not_poisoned` first. An empty update hits the trailing `assert_not_poisoned` in `gather_part`. `finalize` and `finalize_xof` check before any work.
- **Limit refusal does not poison.** The preflight check precedes the guards.

## Cross-partition dependencies (not findings)

These are conditions this file relies on but cannot establish. Each should be checked in its owning partition.

1. **`ChunkState::saturate_count()` — x86-64 `Hasher::update`.** The inline path has no `assert_not_poisoned()`. Fail-stop depends on `saturate_count` leaving `chunk_counter() ≥ 2^54 − 1` and `core.count() == u64::MAX` without overflowing the multiply in `HasherCore::count()`. If either fails, a poisoned hasher would silently accept short updates.
2. **`take_root_hash` / `take_output`.** For `core.count() != 0` these do not check poison, and a poisoned core has a non-zero count. `each::finalize_each` must call `mark_finishing()` on every index before any `take_*`.
3. **`take_held`.** It runs `self.stage.clear()` before `push_group`'s two refusals. Both are unreachable given the invariants above. If `each` ever calls it otherwise, a 16 KiB group is dropped without poisoning; swapping the two lines would make it fail-closed.
4. **`hasher::feed` / `final_node` / `above` with a non-zero base.** The tail-apart path needs "may be the root, keep two halves or keep the chunk" to be decided relative to the base counter passed in, not absolute chunk 0. The tests in this file do not cover tails of exactly 2, 4, 8 or 16 whole chunks after a non-zero group count, for example `STAGE_LEN + 2048` or `STAGE_LEN + 8192` followed by `finalize()` and `finalize_xof()`. That vector is worth adding.
5. **`ChunkState::flags()` vs `Domain::flags()`.** x86-64 `finalize` passes the former to `chunk_root::block_root` and the latter to `hash_serial_from`. They must be the same pure mode byte, with no `CHUNK_START` folded in.
6. **`Domain::is_plain()`.** It must be decided from flags, not by comparing the key to the IV. Otherwise the x86-64 `hold` branch in `gather_part` and `is_plain_single_chunk_staged` become key-dependent.
7. **`Sme2Turn`.** `HasherCore::kernels()` and `merge_cv_stack` put the raw `chunk_state.platform()` (possibly `SME2`) into `HasherHooks.platform` without taking a turn. This is fine if the turn is only throughput arbitration. If it guards streaming-mode or ZA exclusivity, `root_output`'s tail-apart `feed` reaches `sme2::compress_subtree_flat_to_cv` outside it.
8. **Kernel over-read with `Stage`-backed slices.** `finalize` passes `stage.as_bytes()` to `hash_serial_from`, and `root_output` passes it to `hasher::feed`. Bytes past `len` are uninitialised, and past `STAGE_LEN` lies the `state` field. Any over-read must stay within `len`, apart from the zero-padded first block.