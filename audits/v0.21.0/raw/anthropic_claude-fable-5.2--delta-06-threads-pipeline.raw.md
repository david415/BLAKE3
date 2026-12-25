# Delta audit: `delta-06-threads-pipeline` (`threads/src/pipeline.rs`), v0.20.0 → `db6038ea`

## Verdict

**No confirmed Critical or High defects in this delta partition.** There is one Medium finding: the code inconsistency is confirmed in the diff, but its runtime impact depends on code outside this partition. Three Low findings follow.

Line numbers are new-file lines derived from the hunk headers. Nothing was compiled or run. The bodies of `tree_for`, `tree_for_worker`, `pipeline_wire`, `blake3_servil_core::__private::hash_independent_one_block`, the unchanged head of `push_member`, and the relocated `tests/unit/pipeline.rs` are not in this partition, so every finding names what must be checked there.

The one semantic change in this delta is that short non-batch `Custom` (keyed/derived) messages now stay in the open group and are hashed per member through the new `run_custom_members`. The rest is relocation to `pipeline_wire` and a `DispatchMode` refactor.

---

## Finding 1 — Medium: one-block custom members bypass the worker SME2 gate

**Location:** `threads/src/pipeline.rs:811` and `:826`, called from `run_group` at `:851`.

**Quote (new code):**
```rust
811  |j| self.tree_for(slots[short_idx[j]] as usize, true),
...
826  let tree = self.tree_for(slots[i] as usize, true);
```
The sibling branch for members over 64 bytes keeps the gate:
```rust
799  let tree = self.tree_for_worker(slots[i] as usize, true, use_sme2);
```
The pre-delta code hashed every group member through the gated tree:
```rust
-  let tree = self.tree_for_worker(custom_slot as usize, custom_slot != NONE, use_sme2);
-  unsafe { task.run_members(&tree) };
```

**Why it matters:** group tickets never carry the SME2 flag. The removed encoder had `ActionArg::Group { group, custom_slot } => (0, group, custom_slot, false)`. So on a worker, `use_sme2` is false for every group, and before this release no group member was hashed with an SME2-enabled tree. The new one-block paths drop `use_sme2` entirely.

**Trigger:** aarch64 host with SME2, a pool with workers, and two or more `message_with(Mode::Keyed | DeriveKey | DeriveKeyWith, ..)` messages of 64 bytes or less in one open group. A worker runs `run_group(.., use_sme2 = false)` → `run_custom_members` → `hash_independent_one_block` with ungated trees.

**Impact (conditional):** if backend selection travels with the `TreeHasher`, or if `hash_independent_one_block` picks SME2 on its own, a worker enters streaming mode without holding the SME2 turn. A wide independent-lane hash is exactly the workload where an SME2 backend would be chosen. If `tree_for` carries no backend state and the core function never selects SME2, there is no runtime impact and this is only an inconsistency.

**Fix:** use `self.tree_for_worker(slots[..] as usize, true, use_sme2)` at both sites, or give `hash_independent_one_block` an explicit `use_sme2` argument. Add an aarch64 test asserting that a group action never runs SME2 on a worker.

---

## Finding 2 — Low (latent): per-member slot list has no enforced link to group mode

**Location:** `threads/src/pipeline.rs:2272-2274`, `:2320`, `:2331-2335`, consumed at `:847-851` and `:799/811/826`.

**Quote:**
```rust
2272  if slot_mode == SlotMode::Custom {
2273      self.bufs.local_slots[idx] = u32::try_from(slot).expect("slot fits u32");
2274  }
...
2320  let per_member_slots = self.local_group_mode == SlotMode::Custom;
...
2334  slots[..count].copy_from_slice(&self.bufs.local_slots[..count]);
```

**Problem:** the write is keyed on the *member's* mode, while publication is keyed on the *group's* mode. `local_slots` is never reset after a publish, so entries from earlier groups persist rather than reverting to `NONE`. The check that keeps the two modes equal is the unchanged head of `push_member`. That check was written when, per the removed doc line, "`Custom` groups publish immediately", so an open `Custom` group could never be joined.

**Trigger:** any path where a non-`Custom` member is appended while `local_group_mode == Custom`. The worker then reads `slot_trees[stale_slot]`. The result is a digest under another message's key, and a possible data race with the owner re-preparing that slot. Nothing detects it.

I could not confirm that such a path exists, which is why this is Low.

**Fix:**
- Write `local_slots[idx]` unconditionally, using `NONE` for non-custom members.
- Assert `slot_mode == self.local_group_mode` at append time, in all builds.
- Assert `slots[i] != NONE` in `run_custom_members`.
- Re-review the unchanged compatibility check for three cases: `Custom` joining `Custom`, an open non-batch `Custom` group meeting a `Custom` batch, and `Custom` meeting `Plain`/`Default`.

---

## Finding 3 — Low (build/ABI, verify in adjacent partition): `ACTION_SME2` is now aarch64-only and comes from a new module

**Location:** `threads/src/pipeline.rs:19-23`, `:3053-3054`.

**Quote:**
```rust
19  use crate::lanes::sources::Source;
21  #[cfg(target_arch = "aarch64")]
22  use crate::pipeline_wire::ACTION_SME2;
```

**Two risks:**
- **Test build on non-aarch64.** The relocated test module (`#[path = "../tests/unit/pipeline.rs"] mod test;`) used the name unconditionally through `use super::*`. The removed test body had `p32_pipe.bufs.action_buf[0] & ACTION_SME2 != 0`. If the moved file is verbatim, `cargo test` fails to compile on x86_64. Conversely, if non-test aarch64 code in `pipeline.rs` does not use the name, aarch64 gets an unused-import warning, which is an error under `-D warnings`.
- **Two sources of truth for bit 63.** The constant used to be imported from `lanes::sources`, the module that owns the ticket format. If `pipeline_wire::ACTION_SME2` is a fresh definition rather than `pub use crate::lanes::sources::ACTION_SME2`, the encoder and the worker can drift apart without any compile error.

**Fix:** make `pipeline_wire` re-export the `lanes::sources` constant, or add `const _: () = assert!(pipeline_wire::ACTION_SME2 == lanes::sources::ACTION_SME2);`. Import it explicitly in the test file.

---

## Finding 4 — Low (CI only): lint allowance removed with no `is_empty` added

**Location:** `threads/src/pipeline.rs:559`.

**Quote:** `-#[allow(clippy::len_without_is_empty)]` above `impl Room {`.

No `Room::is_empty` appears anywhere in this delta. If `Room::len` is public and there is no crate-level allow, clippy fails under `-D warnings`. There is no runtime effect.

**Fix:** restore the attribute or add `is_empty`.

---

## Cross-partition checks this delta depends on

- **Per-lane domain flags.** `Custom` groups can now mix `Keyed` (`KEYED_HASH`) and derive (`DERIVE_KEY_MATERIAL`) members in one call at `:809-822`. `hash_independent_one_block` must take both key words and flags per lane, and must handle `len == 0` and `len == 64`. Needs a mixed-mode known-answer test with two or more members of 64 bytes or less.
- **Key independence.** The rewritten doc at `:1643-1646` claims dispatch "never compare[s] or depend[s] on secret key bytes". In this file that holds: the only predicates are `m.len <= BLOCK_LEN`, `after == MEMBERS` and `bytes >= byte_limit`. The core function must not deduplicate or branch on equal keys.
- **Relocated tests.** The removed tests asserted the old contract ("custom short submission … must close and dispatch immediately", `same_groups == 2`). These must be rewritten rather than deleted, and the same-key versus distinct-key group-count test must survive.
- **`RoomRefword::credits()`.** It must equal `raw & !ROOM_CLOSING_BIT`. Then `:640` and `:646` are equivalent to the old `prev & !ROOM_CLOSING_BIT` and `prev == unused`.

## Reviewed with no defect found

- **`run_custom_members` indexing.** `short_idx` and `n_short` are bounded by `members.len() <= MEMBERS`. The `short_idx[j]` mapping is consistent across the key, input and output closures, so there is no cross-key or cross-output mix-up in this file.
- **Publication ordering.** `per_member_slots` is written on every publish (`:2331`), so a reused group never reads a stale flag. `slots[..count]` is written before `epoch` and dispatch.
- **Custom batches.** They still publish as singletons (`:2284`) and take the `custom_slot` path through the `task.batch.is_none()` guard at `:847`.
- **Slot lifetime.** Member slots stay in `WaitSingle`/`WaitAborted{group, epoch}` until `group_completed` reaches the epoch, the same argument as the old single-slot case.
- **`acquire` / `alloc_slot` / `required_action_capacity`.** Behaviour-preserving.
- **`ActionExec` call sites (`:756-767`).** They preserve the old `custom` semantics; `use_sme2` still comes from the caller.
- **`#[path]` for the test module.** It resolves to `threads/tests/unit/pipeline.rs`, which Cargo does not auto-discover as an integration test.