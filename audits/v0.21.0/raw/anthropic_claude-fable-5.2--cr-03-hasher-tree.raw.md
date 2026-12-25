# Audit result for `cr-03-hasher-tree` (`src/hasher.rs`, `src/tree.rs`) at `db6038ea`

## **No confirmed defects in this partition**

I traced every `unsafe` block, every flag and counter path, and the stack and merge arithmetic by hand, and found nothing that yields a wrong digest, UB, or a key-dependent branch from the code shown. Nothing was compiled or run. Several properties depend on files outside this partition (`platform.rs`, `lib.rs`, `sme2`, `throughput`, `chunk_root`); these are listed at the end as open obligations, not findings.

## Invariants verified

### 1. BLAKE3 conformance

- **Chunk flags (`ChunkState::update`, `output_parts`, `start_flag`).**
  - `CHUNK_START` is applied only while `blocks_compressed == 0`.
  - `CHUNK_END` is applied only in `output_parts`, never on an intermediate block.
  - An empty chunk gives `block_len = 0` with `CHUNK_START | CHUNK_END`.
- **Block boundaries.**
  - The last block always waits in `buf`: `count = (len - 1) / BLOCK_LEN` leaves 1..=64 bytes.
  - `compress_blocks` is reachable only with `buf_len == 0`.
  - The buffered-block path compresses only when the buffer is exactly full and more input follows.
  - `buf` is re-zeroed after each buffered compression, so the final block's padding is zero.
  - Exact 64-byte and exact 1024-byte inputs leave `buf_len == 64`, uncompressed.
  - The overrun assert fires before any mutation.
- **Node outputs.**
  - `parent_output` uses the key as input CV, counter 0, `block_len` 64, `flags | PARENT`.
  - `chaining_value` uses the node's own counter.
  - `root_bytes` and `parent_root` use counter 0 with `ROOT` (and `PARENT | ROOT` for the parent).
- **Subtree sizing (`subtree_len`, `feed`, `push`, `fill`).**
  - The size is `min(largest pow2 ≤ remaining, lowest set bit of bytes so far)`, as upstream.
  - The right child is pushed at `counter + chunks / 2`.
  - Lazy merging to `ones(counter - initial)` only ever merges equal-sized complete subtrees.
  - The tail path merges after `chunk.update`, so `final_node` never folds a non-empty chunk over unmerged entries.
- **Root with an empty chunk (`final_node`).** I checked all four push paths (single chunk, flat, row, children). `chunk.count() == 0 && stack.len() == 1` is unreachable.
  - The first subtree always takes the two-halves path, guarded by `counter > initial`.
  - Every later push leaves `ones(counter - initial) + 1 ≥ 2` entries.
- **`above`.** Entries `target-1..len` fold into one value, then join `out`, then fold down. This is correct.
- **Row semantics (`CvStack`).**
  - Widths stay in {4, 8, 16, 32}: `push_row_with` asserts this, and `halve` asserts ≥ 8 before halving.
  - A row-row merge halves the wider row to the narrower width, then computes `n` parents of the `2n` concatenated children, which is the `n`-wide cut of the parent.
  - `get` runs `log2(n) - 1` layers, then one scalar parent.
- **`condense`.**
  - Tile fill never straddles a row, because rows are packed widest first and widths divide `TILE`.
  - Layer 1 writes at most `HALF_RUN` parents; layer 2 writes at most `2 * ROW`.
  - Run lengths stay even on every layer, since every surviving row holds ≥ 2 values.
  - Narrowest rows pop from the tail in `order`.
  - The Arm configuration (`ROW = 4`, `ROWS = 2`, `WIDTHS = [4]`, one layer) also closes with `(rows, len) == (0, 0)`.
- **Tree walk (`tree::wide`, `children`, `root_children`).**
  - The left half is always a whole power-of-two subtree of at least `degree` chunks, so `ln == degree` (asserted).
  - The right counter is `counter + l / CHUNK_LEN`.
  - Odd-child carry matches upstream.
  - The `TINY`, `SMALL` and `MAX` rooms are large enough for every `n` that `wide` and `parents` can return.
  - `ahead` is propagated correctly (`b.len() + ahead` on the left, `ahead` on the right).

### 2. Key independence

- No branch, index, row grouping, or lane selection in either file depends on `key`, `cv`, or CV contents.
- Control flow depends only on input lengths, update split points, counters, and `platform`.

### 3. Memory safety and UB

- **`cv_at`.** Every single (non-row) entry below `len` is written by `push`, `narrow`, or the scalar merge. The `wide` bits for `i < len` are exact: `push` clears its own bit, and stale bits at or above `len` are masked in `rows_values`.
- **`row`.** The first `widths[slot]` values are always written (by `push_row_with` after the ready-zeroing, by `set_row`, or by an in-place merge of exactly `n`).
- **Slot aliasing.** At most one live row exists per `i % ROWS`, because `push_row_with` narrows every colliding lower row first.
- **`push_row_with`.** The `&mut [Cv; ROW]` is handed out only after the slot's `ready` bit guarantees full initialisation.
  - `clone` copies `ready` and `rows` together.
  - `clone_from` leaves `ready` untouched and only adds initialised bytes.
  - Publication (`widths`, `wide`, `len`) happens after `fill` returns and the width assert passes, so a panic leaves the stack unchanged.
- **`merge`.** `children[..2n]` is fully written before the slice is formed. The `left` and `right` borrows end before `place` is created.
- **`condense`.** `a[..len]` and `b[..fill]` are fully written before being viewed as `[Cv]`. The `flush` closure's borrows end before `a.as_mut_ptr()`.
- **Bounds.** Shifts are bounded (`len ≤ DEPTH = 55 < 64`), and `u8` width conversions are bounded by `ROW = 32`.
- **Concurrency surface.** There are no `unsafe impl Send/Sync`, no `UnsafeCell`, no atomics, no TLS, and no blocking primitives in this partition, so focus area 4 has nothing to audit here beyond the two SME2 call sites below.

## Open obligations for other partitions (not findings)

1. **`Platform::simd_degree() ≥ 2` for every variant.** `PlatformKernels::degree` returns it unclamped, while the trait requires "a power of two, 2 to MAX".
   - Upstream clamps with `max(simd_degree, 2)` and has a `left_n == 1` special case; neither exists here.
   - If any platform reports 1, `wide` returns one CV. `children` then returns `[cv, zeros]`, and every multi-chunk digest on that platform is wrong.
   - The hasher test's `if width < 4 { return; }` suggests degrees below 4 exist at runtime.
2. **`MAX_SIMD_DEGREE ≥ 32` on every non-`arm` target, and ≥ 4 on `arm`.** The const assert `TILE <= 2 * MAX_SIMD_DEGREE` fails closed at compile time.
   - Test comments in this partition contradict it: "16 where MAX_SIMD_DEGREE is 16" and "Where MAX is SMALL (NEON alone)".
   - Either those comments are stale or such targets do not build.
3. **Hazmat `initial` contract.** `feed`, `push` and `subtree_len` are correct only if the caller keeps total input within the largest subtree allowed at `initial`.
   - Root finalisation must reject `initial != 0`: `root_hash` has only a `debug_assert`, and `root_bytes` silently substitutes counter 0.
   - The XOF reader must drive `Output.counter` as the output-block index.
4. **Counter ceiling.** `subtree_len` computes `counter * CHUNK_LEN as u64` unchecked, and `advance_chunks` uses unchecked `+=`.
   - At `counter ≥ 2^54` this panics in debug builds and wraps in release (where `so_far` becomes 0 and the subtree is treated as a first subtree).
   - Safety depends on the `gather_part` overflow branch and poison mechanism (#465) rejecting input before `feed`, including with a hazmat offset near `2^64`.
5. **Kernel output and contract bounds.**
   - `compress_chunks_parallel` must write only `n` CVs when `out` is 4 or 16 wide.
   - `compress_parents_parallel` must accept 64 children.
   - `compress_blocks` must apply `start_flag` to the first block only.
6. **SME2 `unsafe` calls (`PlatformKernels::subtree`, `children`).** `out` holds at least `degree` values at every call site in this file. The stated preconditions (FEAT_SME2 verified at startup, SVL checked at entry, `flat_takes` and `flat_subtree_takes` accepting only whole power-of-two subtrees) live in `sme2`.
7. **Stack depth of `wide`.** Each frame zero-initialises `2 * MAX * 32` bytes, which is 8 KiB if `MAX = 128` as the "6 KiB at a degree of 128" comment implies. Recursion depth is `log2(chunks / degree)`. Whether large one-shot inputs reach this path on small thread stacks depends on the callers.