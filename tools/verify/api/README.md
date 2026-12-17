# Rust API checks

These are source proofs of a slice of the library, not a claim about the whole crate or any binary. They are separate from the kernel proofs and from library builds. They add no build dependency or feature to the core.

## Reusing a derive-key context

Can I build a `TreeHasher` once and get the same key as calling
`convenience::hash_with` for each new input? **Yes, for every input length**
under the contracts below. [Entry.lean](Entry.lean) is compiled against
three independent source captures: `aarch64-apple-darwin`,
`x86_64-unknown-linux-gnu`, and (with `--suite all-targets`)
`x86_64-apple-darwin`. The argument is about those source configurations,
not the code in a particular executable.

- `Entry.first` factors both raw-context calls through the actual
  `throughput::context_key` and the prepared-key API, before assuming
  successful service replies. Failure in the first phase cannot produce
  a usable key or digest.
- `Entry.context` checks the first phase on all context lengths: **all
  UTF-8 bytes**, `IV` and `DERIVE_KEY_CONTEXT`, through the serial tree
  walk. [Initial.lean](Initial.lean) proves the key-word loading and
  `Mode::key` scratch writeback. Plain mode borrows the IV, leaving scratch
  unchanged. The other modes write the key they return. The [scratch
  model](Api/Scratch.lean) represents fresh storage by `none`, not a
  readable value. No claim about addresses or native uninitialized memory.
- `Entry.receiver` checks one constructor, optional `on_this_core` and
  arbitrarily many subsequent messages, without a prefetch assumption.
  `Entry.equivalent` checks the `Hash` and its exact 32 C2SP bytes against
  `convenience::hash_with` in all four modes. `Entry.plain` also checks
  `convenience::hash`. `Entry.derive` shows a **single** prepared key and
  receiver work for **all** material slices, with the `DERIVE_KEY_MATERIAL`
  domain. `Entry.window` connects raw derivation to `compress_at` for
  messages up to 64 bytes and every XOF block number below `2^58`.

### Worker contracts

| Target | Serial entrance (`Serial.Lower`) | Additional obligations |
| --- | --- | --- |
| [Arm64 macOS](Route.lean) | Successful detection and turn acquisition, ordinary in-place compression, ordinary separate-output chunk compression and four batch laws. | `convenience` needs successful cold prefetch only at 1,025 through 65,535 bytes. The [hot path](#whole-messages-on-aarch64) uses different scalar and two-child calls. |
| [x86-64 Linux and macOS](x86/Route.lean) | Detection, `C1` for x86, two batch methods and [two lower calls](#one-chunk-on-x86-64) for single chunks. | No extra calls for the hot path. The turn returns the selected platform unchanged. No prefetch service. |

On Arm64 macOS the [short serial proofs](Short.lean) need just successful
platform detection and the ordinary scalar chunk worker (`ChunkKernel.Calls
false`). `Serial.plain_short` and `Serial.keyed_short` cover `hash` and
plain or keyed `hash_with` from 0 through 1,024 bytes. `Serial.derive_short`
checks both phases of `hash_with`: one prepared key works for every material
slice in that range. The context and material may **each** occupy 1,024 bytes.

`Serial.local_turn` checks the extracted `Sme2Turn::take`: a small request
returns its platform with `held = false` even if both atomic services would
fail. The proof models load and store replies as arbitrary values. It makes
no claim about memory ordering or scheduling.

The serial proofs follow the returned platform, not the requested one.
`Serial.realized` exhibits a model satisfying the joint hypotheses. This
is not a proof of native availability, implicit cleanup or the external
workers. Other suites' service slots are separate. In particular, a result
about the whole-message path does not discharge an incremental hash contract.

[The native integration test](../../../tests/tree_shape.rs)
`reused_context_and_material_match_official` compares with upstream BLAKE3
1.8.7. It varies 19 contexts and 17 material lengths independently, including
UTF-8 with embedded NULs, exact 1 KiB chunks, 16 KiB and 64 KiB boundaries,
and the last representable XOF block. These 1,938 hash and 456 window
comparisons exercise the host, not a cross target.

## From initialization to a short hash on Arm64 macOS

[Launch.short](Started.lean) checks an explicit sequence: `initialize()`,
`convenience::hash` or `hash_with`, then `Hash::as_bytes`. The message
and a raw derive-key context may each contain 0–1,024 bytes. The result
is the same 32 C2SP bytes as above under the ordinary scalar chunk
contract. The proof **derives** successful detection from the observed
startup rather than assuming `Ready`.

The sequence models an **uncontended first caller**. The proof supplies
responses to individual operations and checks the requests made by the
extracted Rust. It leaves the six-case self-test's reply arbitrary:

* [Publication](Publication.lean) checks both zero initializers, the
  acquire check of the low byte, and the relaxed read used by hashing.
  With zero in that byte, even if the high byte is nonzero, plain hashing
  fails at the pre-initialization panic before using a worker. Only the
  family's `repr(u8)` tags are mapped safely by `Platform::from_code` in this model: 6 (NEON)
  and 7 (SME2) here, 3, 4 and 5 on x86-64. It marks any other tag undefined.
* `Launch.first` checks that the caller claims the barrier **before**
  running the self-test. It sets bit 32 and puts the process ID in the
  low 32 bits. The monitor can stop at the claim or at the self-test
  with different errors: whichever comes first determines the result.
  This checks call order in the translation, not a race between callers.
* A successful self-test supplies a platform. Publication installs its
  tag, preserving the high byte read at that point, which may differ
  from the earlier high byte. `Launch.record_step` also checks which word
  a failed exchange passes to the next iteration. The completion store
  must request release ordering and write 2. Its reply is arbitrary.
* `Launch.invoke` uses a successful claim and completion store and feeds
  the candidate published word to later reads. A mismatched word fails the
  monitor; that rejection is **not** an extra runtime assertion. On a
  match, detection returns the self-tested platform. `Launch.reused`
  separately checks a second initialization with every startup service
  except the read set to fail.

The model assumes the stated OS and atomic replies, including first-try
success and visibility of publication. It does not verify the self-test
worker (`run_checks`), CPU capabilities, unwinding, the memory model,
concurrent waiting or progress after `fork`. The [separate machine
check](#checking-the-arm64-macos-chunk-call) covers the scalar worker.

## Tree split

[Split.lean](Split.lean) checks the Rust `throughput::left_len` and the internal `tree::left_len`. For **every** representable length above 1024 bytes the result is

```
1024 * Blake3.leftCount(ceil(length / 1024))
```

in mathematical integers. It is positive, strictly smaller than the input length and at least the remaining length. At or below 1024, both calls fail the assertion. No kernel, CPU detection, initialization or hash premise. The proof checks the subtractions, division, leading-zero calculation, shift, product, casts and `expect`. It does not assume the split is correct and does not claim to verify the entire walk. See the [C2SP definition](../../../c2sp/BLAKE3/Blake3.lean) and [tree rules](../../../c2sp/BLAKE3/Theorems.lean).

## Generic tree algorithm

[Walk.hash](Walk/Hash.lean) checks all lengths (including zero) at the generic `tree::hash` entry point. Given [seven kernel laws](Walk/Contract.lean), the translated Rust returns successfully and its 32 bytes equal `Blake3.blake3` for the same key, mode and input. This is **not** a proof of a concrete `PlatformKernels`, of every implementation satisfying the Rust trait, or of `TreeHasher::hash`, which also has other paths.

* A [cut](Walk/Cut.lean) describes an ordered cover of a reference subtree. A tip covers one entire subtree. A fork splits at `Blake3.leftCount`. The left row's size is a power of two at least as large as the right's. Pairing can never cross the split too soon, and an odd child carries unchanged. [Chunk intervals](Walk/Chunks.lean) fix the slice and counter, including a partial last chunk. [Encoding](Walk/Codec.lean) distinguishes unrooted CVs from root output.
* [Walk.wide](Walk/Wide.lean) covers nonempty input, room for counters and the prefetch distance, and space for at least `min(degree, chunks)` values. It proves a cut of the node, not merely that the result fits. Recursion decreases the actual byte length. The [scratch proof](Walk/Steps.lean) reconstructs the borrow, showing there is no gap between left and right. The [reduction loop](Walk/Children.lean) strictly decreases the actual live count until two ordered children remain. All three root scratch tiers and both shortcut decisions are checked. The arithmetic endpoint `1024*i + input.len() + ahead` stays fixed at the original length from the root. This is not permission to access bytes beyond a sub-slice.
* The degree must be a power of two in 2..128. Kernels owe correct chunks, pairwise parents including carry, one-chunk and parent roots, and shortcut contracts. A declined shortcut preserves the buffer length. A successful subtree shortcut must supply a proper cut of two to degree slots, full width only on a power-of-two **byte** length. The other shortcut owes the two correct unrooted children. [Walk.shortcut](Walk/Steps.lean) checks the actual Rust guards without assuming `Laws`: the range test alone permits one value on a non-power-of-two length, which is not enough for `children`. [Walk.realized and Walk.five](Walk/Model.lean) build a witness that can use both shortcuts, including three values for five chunks at degree four. This checks consistency, not production code. The concrete obligations checked separately below use this same contract.

## One block at an arbitrary counter

[BlockClaims](BlockClaims.lean) and [Public](Public.lean) follow `TreeHasher::new`, optional `on_this_core`, `compress_at` and `Hash::as_bytes`. At 0 to 64 bytes inclusive they give the low 32 bytes of the C2SP root compression at **any** `u64` counter. Below `2^58` this is precisely the [XOF window](Window.lean) at byte `64 * counter`. A longer input is refused by `compress_at` without a native premise. [Packed](Packed.lean) covers padding, flags and both output widths (including the internal 16-byte case). The one compile-time width assertion lives with the original zip in `cv_prefix`; [Encode](Encode.lean) checks both valid widths and the translated assertion for all others. There is no runtime call at an invalid width.

The following are the obligations at the one-block boundary. Read the [models](Api/Block.lean), [contract](Kernel.lean) and [binding checks](block.py) together.

1. `Platform::detect` must succeed. [Publication](Publication.lean) proves this for an observed, valid platform tag. The selected platform paths and the `false` branch for this compression are checked.
2. `call_in_place` must meet `C1`: one 64-byte block (including the actual padding), the original key, counter, and `length * 2^24 + flags` give the low eight compression words. The proof checks packing **above** this boundary. The native shim uses `x0 = x6` for the block and `x2 = x5` for the in-place result. Run `python3 tools/verify/prove_hybrid.py c1 c1u` separately on a supported assembly-proof host. This includes both joint aliases, and retains the separate input and last-block cases. The solver and its instruction model are not Lean. The symbol choice in the shim, memory representation, valid accesses, no other effects, trace hook, calling convention and return still need justification. The driver checks reviewed fingerprints to flag drift, not to prove these properties.
3. Only `DeriveKey(str)` needs a successful `context_key` with the right first-phase bytes. `Entry.window` discharges that premise using the full serial argument above. Plain, keyed and `DeriveKeyWith` need no such premise. A prepared key is used as supplied.

The driver inserts the external parameters (`Runtime`, `Pending`, `TweakGroups` and `RootCalls`), qualifies shadowed `platform` and `domain` names and binds the three mutable-row callback types described below. Each transform must be reversible byte-for-byte. The driver checks the template signatures (with zero `transmute` primitives). For the PID tag the release translation supplies `32_i32` where the pinned wrapping shift takes a `u32`. The driver inserts the count conversion at just this site. Lean checks both shifts produce `2^32`. Aeneas warns about missing mixed zip; we supply the forward mutable/shared cases, chunk views, writebacks and conversions. [Compare.lean](Compare.lean) runs two translated iterator bodies on 380 shapes per profile against [ordinary Rust](fixture.rs), including empty inputs, unequal lengths in both directions, trailing bytes and untouched destinations. This is a model check, not a proof of the standard library.

## Short messages on AArch64

[Hot.same](Hot.lean) compares two different methods on the **same**
`TreeHasher`. For 0 through 64 bytes inclusive, `hash(input)` returns exactly
what `compress_at(input, 0)` returns. Both results are successful and equal
to the 32 C2SP bytes, assuming initialized detection and the two native
contracts below. `Hot.configured` includes the mode constructor, optional
`on_this_core` and `as_bytes`. It needs no context service for a supplied key.
This proof doesn't assume `TreeContract.hash_one_block_root_exact` from the
separate `tree` suite.

* `Hot.route` checks the 64-byte cutoff and detection before hashing, even
  for failing replies. The private `hash_one_block_root` itself refuses
  longer slices in both profiles. The public call then uses the real
  `hash_long` [covered below](#whole-messages-on-aarch64).
* `Hot.arguments` checks the `TryFrom` full-block view, zero padding for
  shorter slices, length conversion, **unpadded** byte count, counter 0,
  base flags, start byte 1, end byte 10, and unrolled selection. It does
  not assume the call is successful. `Hot.hash` relates its answer to
  `Blake3.blake3` under `Ready` and `Hot.C1out` only.
* `C1out` is the one-block `hash_chunk_with::<true>` contract: the last
  block is read and a separate 32-byte array is overwritten. This is **not**
  `Top.C1u` for an in-place parent. `compress_at` uses `OneBlock.C1` instead.
  `Hot.realized` checks consistency, not native correctness. At count one
  `C1out` has to hold for **any** backing slice, since no prefix bytes should
  be read. Addresses, shim flag packing and FFI effects are not proved by
  Lean. We fingerprint the shim and separately exercise all four one-block
  alias combinations in
  `python3 tools/verify/prove_hybrid.py c1 c1u` (68 symbolic cases including
  other block counts). These are distinct proofs, not a binary linkage claim.

**Extraction boundary.** None for these helpers. `hash_one_block_root` and
`neon_hybrid::hash_chunk_slice` (which `hash_one_chunk_root` and
`hash_chunk_slice_unrolled` both call) hand the final block to the kernel
call inside each arm of their `try_into()` match: the block itself when it
is full, a zero-padded copy otherwise. No value borrowed from two places
leaves the match, so the pinned Aeneas translates Charon's output as it
is. The driver checks Charon's local source bytes against the original
snapshot. Earlier versions of this suite rewrote the LLBC of three helpers
before translation and proved the rewrite order-preserving; that program
and its Lean modules are gone, and with them the trust in its JSON reader.

## Whole messages on AArch64

[HashAll](HashAll.lean) checks the **32 bytes returned by the actual
`TreeHasher::hash` path** against C2SP for every slice. The `plain` and
`keyed` statements include `TreeHasher::new`, optional `on_this_core` and
`Hash::as_bytes`. `prepared` uses the supplied context key. `HashAll.derive`
conditions on the first-phase result. `Entry.derive` additionally proves
that result using `Serial.Lower`. This is a source result
for `aarch64-apple-darwin`, not a claim about all builds, native memory or
the other suites' opaque methods.

The following statements require successful platform detection. Each uses
**only** the additional services in its row:

| Bytes | What the Rust proof checks | Services still required |
|---|---|---|
| 0–1,024 (`one`) | The 64-byte cutoff, the original input and padded or borrowed last block, their lengths, flags and counter zero. | `ChunkKernel.Calls true`: unrolled scalar compression into a separate destination. At 0–64 `Hot.hash` needs just its count-one case. |
| 1,025–2,048 (`two`) | Calls the two-chunk helper, takes the children in order, flattens them and compresses and serializes the parent with `PARENT` and `ROOT`. | `Pairs`: correct **unrooted** child CVs at counters 0 and 1, not their parent. `Top.C1u`: in-place unrolled parent compression. |
| Above 2,048 (`many`) | Chooses the platform to request, sets the size bit at 16 KiB, reads the returned turn and runs `hash_serial_on` and the tree walk. | `Available`: acquisition succeeds. `Walk.Batches` for either possible platform and `OneBlock.C1` for the ordinary in-place parent. **No** scalar chunk-root premise. |

`HashAll.Inputs` collects these laws. `HashAll.realized` constructs a joint
mathematical witness, not a proof of the services. [HashRoute](HashRoute.lean)
checks the handoffs before using any lower digest law. Pinning requests NEON;
the large-input result holds for either platform returned. This proof neither
justifies the accelerator's atomics nor proves its availability or cleanup.
The translation has **no call** for implicit destruction. The driver checks
the signatures and source fingerprints of both unused destructors,
`Sme2Turn::drop` and `self_test::Failed::drop`, and supplies no body for either.

**What does a scalar call have to do?** [ChunkInput](ChunkInput.lean)
checks both wrappers including the release arithmetic and their refusals
above 1,024 bytes. They send 1–16 blocks. The last length is zero only for
empty input and **64**, not zero, for positive multiples of 64.
[ChunkKernel](ChunkKernel.lean) requires that the call succeeds and its
eight little-endian output words match the [kernel prover's compression
steps](../c1.py). `ChunkKernel.calls_iff` proves this equivalent to returning
the exact 32 bytes after chaining the first `blocks - 1` full blocks and
compressing the separately supplied 64-byte block at the given length.
Rust still has to choose the right prefix, count, block, length, variant,
flags and counter.
[Shared chaining lemmas](Chaining.lean) relate this to C2SP `chunkNode`.
`child` checks the unrolled wrapper's unrooted result at any `u64` chunk
counter. `HashAll.same` checks agreement with the ordinary root helper
under the two separate-output contracts, including on empty input.

`as_ptr` is a [value model](Api/FunsExternal.lean) carrying the backing
slice, not a model of pointer arithmetic. [block.py](block.py) binds just
the two forwarding parameters from `ConstRawPtr` to `PrefixPtr`, checks a
byte-for-byte inverse and checks both external signatures under that same
model. The kernel result can depend on only the first `64 * (blocks - 1)`
bytes via that argument. This says nothing about actual addresses read,
prefetch, alias safety, ABI, implicit cleanup, or code generation. The
`hash_chunk_with` and `hash_two_chunks_unrolled` bodies are fingerprinted
review boundaries. The optional [machine-code check](#checking-the-arm64-macos-chunk-call)
covers the first of these separately.

For a separate native check, `every_tail_through_two_chunks_matches_official`
in [tree_shape.rs](../../../tests/tree_shape.rs) compares `TreeHasher::hash`
with and without pinning and `convenience::hash_with` against official BLAKE3
1.8.7. It tries all four modes, every byte length from 0 through 2,049 and
16 KiB minus one, exactly and plus one. This samples the native services;
it does not discharge the Lean hypotheses.

## What does a run guarantee a caller?

```sh
python3 tools/verify/api/run.py --suite aarch64 --arm-chunk --guarantee --out-dir ../guarantee
```

After the proofs pass, [`--guarantee`](guarantee.py) reads the two exports
that both kernel checkers accepted and prints every **result**: a checked
theorem whose own statement names a public Rust function and a C2SP
definition. Under each it lists the premises the driver declares, with
bundles such as `Serial.Lower` expanded, in four groups:

- **checked against the release machine code**: the chunk-kernel and
  one-block-kernel premises and x86-64 `pad_block`, and only when
  `--arm-chunk` or `--x86-chunk` ran in the same command. That check is the
  Z3 tool, outside Lean.
- **the caller's obligation**: `initialize()` has returned and published a
  platform. That is the crate's documented contract. `Launch.first` and
  `Launch.published` show that an uncontended first call does so, inside the
  startup model of [Initialize.lean](Initialize.lean).
- **taken from the standard library**: that `AtomicBool::load` returns some
  value and `AtomicBool::store` returns, for the SME2 turn flag. Nothing about
  which value or about other threads.
- **STILL ASSUMED**: everything else, for example the two-chunk helper, the
  batch kernels and the x86-64 feature read.

A premise that is the conclusion of another checked theorem is listed
through that theorem's own premises: `C1out` through `ChunkKernel.one`,
`DomainOf` through `Entry.mode`, a successful `context_key` through
`Entry.context`, and taking the SME2 turn (`HashAll.Available`) through
`HashAll.available`, which follows the extracted `Sme2Turn::take`.
`Entry.mode` and `Entry.context` cover every mode and context string, and a
raw context string is hashed like any message, so they expand to
`Serial.Lower`.
The report fails unless each such theorem is claimed with exactly those
premises and states that conclusion.

The premises are declared in the drivers, not read from Lean, so the report
holds every theorem it prints to its declaration. `Runtime`, `Pending`,
`RootCalls` and `TweakGroups` are the only way the extracted Rust reaches
anything outside it. In both exports, each constant in a printed theorem's
hypotheses that depends on one of them, directly or through definitions,
must belong to a declared premise, and each declared premise must be named by
a hypothesis. A theorem with an undeclared hypothesis about a kernel, the
startup word or the turn is an error. The match is by name: it does not
compare how a hypothesis uses the constant, and it does not tell
`ChunkKernel.Calls true` from `false`.

With the chunk flag of its family, `Launch.short` is the result with nothing
left in the caller's group or the last one: `initialize()`, then plain `hash`
through 1,024 bytes, and `hash_with` against the specification's output for
its mode, inside the cold-start monitor. `--require-closed` makes the command
fail while any result has an assumed premise, so today it fails.

The report reads statements, not meanings. It does not say for which inputs
a theorem applies; read the theorem it names. A premise it does not know is
an error. It covers the three entry suites, not yet the incremental hasher,
output reader or stream suites, and nothing about translation, ABI or memory.

## From initialization to a short hash on x86-64

x86-64 runs the same `initialize()`, barrier, publication and
`Platform::detect` source, and it translates to the same Lean. The driver
no longer supplies detection as a service: `detect` is extracted, and
[Publication](Publication.lean) and [Initialize](Initialize.lean) are
checked for both families. Only the tag table differs.
The six-case self-test, which is where CPUID is read, stays an arbitrary
reply, exactly as on Arm64.

[Launch.short](x86/Started.lean) then follows `initialize()`,
`convenience::hash` or `hash_with` (plain, keyed, or a raw derive-key
context) and `Hash::as_bytes` for a message and context of 0–1,024 bytes
each. The platform is whichever one the self-test reported and the code
published, so the chunk-kernel contract is required of each variant and
**no detection result is assumed**. `pad_block` is needed only for an
empty or partial last block. `Launch.too_early` shows that hashing before
publication panics. The limits of the monitor are those stated for Arm64
above: one uncontended first caller, the stated OS and atomic replies, and
no claim about the self-test's own correctness.

## Every length after the observed startup

`Launch.short` stops at 1,024 bytes because it needs only the chunk
kernel. [Launch.long](Initialize.lean) makes the same statement for
**every message length** and every mode of `hash_with`, on both families:
`initialize()`, then `convenience::hash` or `hash_with`, then
`Hash::as_bytes` give the C2SP bytes.

Its premises are the worker contracts of `Serial.Lower` (and Arm64's
prefetch reply), stated on `Launch.after r now p`: the runtime as later
calls see it once platform `p` has been published. On that runtime
detection is a theorem (`Launch.published`), so the bundle's `ready` field
is supplied by the proof and **no `Ready` or detection premise is left**.
The contracts are required for each `p`, since the self-test's reply is
arbitrary. `--guarantee` lists this bundle as `Serial.Lower after startup`
and expands it without `Ready`.

This does not make the worker contracts true. It removes startup from the
list of things a caller of `hash` has to take on trust.

## Checking the Arm64 macOS chunk call

For **0 through 1,024 bytes** the [serial APIs](Short.lean) use the ordinary
scalar worker (C1). [HashAll.one_plain](HashAll.lean) follows the plain
`TreeHasher` constructor, optional `on_this_core`, `hash` and `as_bytes`
using the unrolled worker (C1u). Both require successful detection and
separate output. To check both workers, install `z3-solver` in a Python
virtual environment (CI uses 5.4.1.0) and choose a new directory outside the checkout:

```sh
python3 tools/verify/api/run.py --suite aarch64 --arm-chunk --out-dir ../chunk-proof
```

The [checker](chunk_call.py) builds the release source snapshot that passed
Lean, using the same Rust compiler, target and lock. It retains the core and
version archives and their matching Rust metadata under
`../chunk-proof/aarch64/release/lib/`. It compiles [a client](chunk_client.rs)
against those files. On an Arm64 Mac the client runs the real initializer,
checks the first hash, initializes again and checks the empty and 1,024-byte
official vectors for plain, keyed and derived outputs. To rerun that same
executable, use `../chunk-proof/aarch64/release/chunk_client`. Other hosts
retain `chunk_client.o` without linking or running it. To build your own
client on an Arm64 Mac, pass **both** core files to the pinned compiler:

```sh
lib=../chunk-proof/aarch64/release/lib
rustc +nightly-2026-11-25 --edition=2024 -O --target aarch64-apple-darwin \
  --extern blake3_servil_core="$lib/libblake3_servil_core.rlib" \
  --extern blake3_servil_core="$lib/libblake3_servil_core.rmeta" \
  -L dependency="$lib" tools/verify/api/chunk_client.rs -o ../chunk-proof/client &&
  ../chunk-proof/client
```

The proof reads the two scalar kernels **from that core archive**, including
the round schedule. For each kernel it checks all 16 block counts plus the
one-block case where the prefix and last-block pointers coincide, and the
**in-place** one-block case behind `C1` and `C1u`: the block is both input
and last, and the eight words are written over the key.

**How the two proofs meet.** The [kernel prover](../prove_hybrid.py) takes
its reference calculation from [16 rows](../c1.py), one per block count.
Each step selects a prefix offset or the last block, a length and the start
and end flags to apply. Every compression uses the same counter and passes
its first eight output words to the next step. `gen/ChunkSteps.lean` contains
the actual rows, checked by `ChunkProgram.checked` in both profiles.
[ChunkKernel.agreement](ChunkKernel.lean) relates their [meaning in
Lean](ChunkProgram.lean) to C2SP chaining. The machine run checks the
release proof's row digest and requires each worker to use its assigned
row before retaining the library.

`hash_chunk_with` is private and always inlined. A separate build adds two
C entry points to expose its ordinary and unrolled instances. Starting with
symbolic arguments, the checker follows the compiled moves, loads and flag
packing up to the tail branch. It checks the branch relocation and all seven
arguments against the [assembly prover's entry state](../prove_hybrid.py).
That prover compares the resulting 32 bytes with chained C2SP compressions.

`call_in_place` is the Lean `Runtime.kernel` slot. Two more entry points
expose its ordinary and unrolled instances. Up to the tail branch the
compiled code may only move registers; the checker requires the kernel to
receive the block as input and last, a count of one, the chaining value as
key and output, and the counter and packed word unchanged. With the
in-place kernel case this is the evidence `--guarantee` credits for `C1`
and `C1u`. It does not cover `C1out`, the two-chunk helper or the batch
kernels.

This is separate evidence for [the Lean worker contract](ChunkKernel.lean),
not a Lean proof of the machine model or a check of every inlined caller.
It trusts the probe signatures, Darwin calling convention, LLVM tools,
instruction model, symbolic comparison, the row printer and the translation
of individual steps and byte buffers into Z3 terms. It assumes valid buffers
as in the assembly proofs. It does not check the final link, startup,
multi-chunk workers or an application binary.

## Per-lane compression with independent counters

[Tweak.lean](Tweak.lean) checks the AArch64 Rust path from
`TreeHasher::compress_many_at_trunc16` through `compress_many_at_on`. For 16-,
32- and 64-byte input rows with one counter and one output per lane, `Tweak.many`
relates **each** result to the first 16 bytes of C2SP root compression on that
lane's original input and `u64` counter. The flattened input length must fit in
`usize`. `Tweak.xof` identifies the corresponding XOF window at `64 * counter`
for each counter below `2^58`, even when other counters are larger.

The additional assumptions are `Tweak.Groups` (about `hash_packed_tweak_groups`) and `HashAll.Available` (taking the process-wide SME2 turn succeeds):
it returns a count within the row, preserves the output length and supplies the
correct prefix on the flattened bytes. It can leave any suffix, including the
entire row, to the scalar loop. `Tweak.realized` exhibits that last case. This is
**not** a proof of the SIMD worker. `Tweak.finish` proves the extracted scalar
loop from any such prefix, using [the one-block proof](Packed.lean) under `C1`.
The public call also needs initialized platform detection. Length mismatches
are refused before either worker, even for empty outputs. Unsupported widths
fail the translated const assertion, not a runtime check in a compiled program.

The pinned prelude warns that two overflowing `Step` methods are absent. The
translated range uses `IteratorRange.next` and neither missing method; the
binding checks enforce this. Controls substitute lane zero's counter, overwrite
lane zero, skip the remainder and omit a length check only in release.

## AArch64 packed dispatch

[Dispatch.coverage](Dispatch.lean) checks the extracted `run_packed_aarch64`
helper shared by ordinary and per-lane-counter hashing. For every row length,
positive padding threshold and per-index correctness predicate, it returns a
count no larger than the row and a correct prefix of that length. The remaining
lane count is strictly below the threshold: at most two for per-lane counters
(threshold 3), or seven for ordinary batches (threshold 8). This includes the case where the SME2 attempt declines.
The proof checks the bounds on the groups of 16 and 11, the final overlapping
11-lane call and the lone short batch that needs padding.

The [callback laws](Dispatch.lean) require the appropriate output values for
in-bounds calls and length preservation. A repeated NEON call must work on the
updated closure state. `Dispatch.realized` witnesses these laws with a supplied
reference row; it is not the production implementation. Aeneas emits a mutable
slice writeback in each callback result, but its default `FnMut` type omits
that field. [The binding](block.py) specializes the three parameter types to
[FnMutWithRow](Api/FunsExternal.lean), leaving all four call sites intact.

This theorem is **separate** from `Tweak.Groups`. It does not establish the
callback laws for the concrete pointer-based calls, the earlier 19-lane SME2
path, or the whole `hash_packed_tweak_groups` worker. The pinned translator
cannot yet lower its function-pointer conversions. For related evidence,
[the Rust test](../../../src/ffi_packed.rs) `compress_many_at_16_32_64_match_reference_and_standard_xof`
checks selected row lengths and [prove_packed_aarch64.py](../prove_packed_aarch64.py)
checks assembly kernels for its enumerated cases. Neither covers the complete
Rust-to-kernel handoff.

## Reconstructing a root from two stored values

[Top.rebuild](Root/Join.lean) checks a second public path. For **any** existing `TreeHasher` and message longer than a chunk, give `Cv::at` and `LastCv::at` the two correct unrooted child values of this message in this domain, at the C2SP split. Both constructors succeed. `root_hash` and `Hash::as_bytes` return exactly the reference hash. With those same children **every other** claimed total length is refused. Storage and provenance are the caller's responsibility: valid positions cannot make arbitrary bytes the right CVs.

* [Top.place and Top.invalid](Root/Place.lean) check packing and reading back every valid whole-subtree coordinate and refusing all invalid coordinates. `Top.configured` also covers mode construction and optional `on_this_core` under `DomainOf` (the observed key in the raw-context case). [Top.last](Root/Last.lean) characterizes acceptance **at the root's right starting positions**, including the `2^64-1` total-byte limit. `Top.unset` checks refusal before detection. `Top.check` checks the three conditions on the pair given valid level/index reads and room for the sum when adjacent.
* This path requires initialized detection and **C1u**, not C1. The [unrolled contract](Root/Parent.lean) uses the same pointer arrangement, with length 64 and counter zero. Child byte order, parent and root flags, choice of `true`, and return serialization are proved above it. `Top.compatible` checks joint consistency, not native correctness. No `Walk.Laws` premise is needed if the correct children are supplied. The independent `Walk.root_children` conclusion describes those values.
* Another `as_flattened` binding concatenates the two 32-byte arrays. `u64::trailing_zeros` uses `BitVec.ctz`. The 380 executable rows above also exercise these bindings (zero and every nonzero trailing count). No general claim about malformed internal fields, imported CV authenticity, or the production `subtree_cv` and `last_cv` methods.

## Concrete serial adapter

[Backend](Backend.lean) checks **three of the seven** methods on the real AArch64 `tree::PlatformKernels` implementation:

* `degree` calls `simd_degree` and selects 16 on NEON, 128 on SME2. No compression premise.
* `parent_root` flattens the two CVs, sets `PARENT | ROOT`, uses counter zero and length 64, dispatches to ordinary **C1** and serializes the digest. This is a different route from the C1u call in `TreeHasher::root_hash`.
* `chunk_root` forwards the key and flags to `hash_one_chunk_root`. `Backend.chunk` proves this gives the reference digest under `ChunkKernel.Calls false` (ordinary, separate output).

The checker extracts `hash_serial_on` and its actual trait dictionary.
[Pending](Api/FunsExternal.lean) supplies just `chunks`, `parents`, `subtree`
and `children`. `Backend.serial` needs `C1`, `Walk.Batches` on the chosen
domain and platform, and **only for a message of at most 1,024 bytes** the
ordinary separate-output law. The shared `Walk.Rows.chunk_root` obligation
now applies only at the original message length. `Backend.witness` checks
consistency of the four batch laws with a mathematical implementation. It
does **not** establish them for production, or check hardware ownership or
unsafe effects.

## x86-64 Rust API, pure-Rust compression, and feature-lattice checks

[x86_check.py](x86_check.py) runs the same offline dual-profile (`dev` and `release`) Charon/Aeneas/Lean 4.36.0 pipeline for x86-64 targets (`x86_64-unknown-linux-gnu` by default, and `x86_64-apple-darwin` for Tier 2 Intel macOS), sharing target-independent Lean modules (including `Walk/`, `Chaining`, `ChunkProgram` and `Entry`) and [certificate.py](certificate.py). It checks **108** source statements per profile, including the [shared entry proofs](#reusing-a-derive-key-context):

* **Pure-Rust BLAKE3 compression (zero assembly hypotheses).** [x86/ScalarCompress.lean](x86/ScalarCompress.lean) proves `X86Scalar.compress_eq`: the shipped pure-Rust `Platform::compress_in_place_x86_scalar_le32` (`src/platform.rs`, used on Zen 5 wide AVX-512 CPUs for inputs up to 32 bytes) computes the exact low eight words of C2SP `Blake3.BLAKE3_COMPRESS` across all seven rounds, quarter-round `g`, `MSG_SCHEDULE` permutations, little-endian message/counter decoding, and feed-forward XORs. [x86/Public.lean](x86/Public.lean) lifts this to `OneBlock.zen5_le32_no_asm`: the entire public `TreeHasher::new` → optional `on_this_core` → `compress_at` → `Hash::as_bytes` pipeline for `0..=32`-byte inputs on Zen 5 matches C2SP with **no assembly kernel premise**.
* **x86-64 dispatch, one-block, stored-root, and concrete serial adapter.** [x86/Kernel.lean](x86/Kernel.lean), [x86/Packed.lean](x86/Packed.lean), [x86/Public.lean](x86/Public.lean), [x86/Root/Parent.lean](x86/Root/Parent.lean), and [x86/Backend.lean](x86/Backend.lean) verify `Platform::compress_in_place` across `SSE41`, `AVX2`, and `AVX512` (under `C1_x86`, backed separately by `prove_x86.py`), `hasher::parent_output` / `Output::root_hash` (both `dev` with `debug_assert_eq!(counter, 0)` and `release`), and **six of seven** `tree::PlatformKernels` methods (`degree` ∈ {4, 8, 32}, `parent_root`, `chunk_root`, unconditional `subtree = None`, unconditional `children = None`, and `parents`). [x86/Rows.lean](x86/Rows.lean) follows the translated `parents` through `compress_parents_parallel`, and its `StackVec` of block references to the batch worker `hash_many_rounded`, and proves the row of parent chaining values from one premise about that worker (`Rows.Blocks`: on whole 64-byte inputs with counter 0, no counter increment and no start or end flags, it writes one compression per input). `StackVec::as_slice` has a [definition](x86/Api/FunsExternal.lean) (the written prefix), with its source pinned. Only `chunks` and the worker `hash_many_rounded` remain in [Pending](x86/Api/FunsExternal.lean). `Backend.serial` uses the caller proof below when the input fits in one chunk. `HashAll.hash` uses the actual turn and tree adapter.
* **Universal CPUID/XCR0 feature-licensing lattice.** [x86/Features.lean](x86/Features.lean) proves `os_saves_avx`, `cpuid_has_leaf`, `wide_cpu`, `family`, `features_of`, `features_of_lattice_sound`, and `x86_platform` symbolically over **all `2^{129}` possible `CpuWords`**, establishing `WIDE → AVX512 → AVX2 → SSE41`, mandatory `READ`, and full OS `XCR0` register-save checks (`YMM` bits 1–2 for AVX2; opmask + `ZMM` bits 5–7 for AVX-512) before licensing SIMD kernels.
* **Shared tree-geometry helpers.** [x86/Helpers.lean](x86/Helpers.lean) proves `tree::left_chunks` equals `Blake3.leftCount` for every representable `n ≥ 2` (and refuses `n < 2`), and proves `throughput::level_of` returns `k` if and only if `len = 1024 * 2^k` (`k ≤ 53`) and refuses all other `u64` inputs.

### One chunk on x86-64

For **0 through 1,024 bytes**, [X86Chunk.paired](x86/Short.lean) checks that
one `TreeHasher` reused for any number of such messages, with either setting
of `on_this_core`, gives exactly the same 32 C2SP bytes as `hash_with`.
`plain` includes `hash`; `keyed` covers any 32-byte key. `derive` checks
both phases: a raw context and the material can each be 1,024 bytes. A
prepared key is used as supplied; it requires no bound on its original
context. These proofs need successful platform detection and the services
below, **not** `C1`, parent compression, batch workers or a correct hash
of a whole message.

[Blocks.lean](x86/Blocks.lean) follows `chunk_root` and `chunk_root_partial`
with **arbitrary** service replies. A larger input to the private caller
fails its assertion before either service. This is not a limit on the
public hash methods. There are two ways to pass the last block:

| Input | Full blocks before the last | Separate last block | Length byte |
| --- | ---: | --- | ---: |
| 64, 128, …, 1,024 bytes | `len / 64 - 1` | Last block of the input; no padding call | 64 |
| Empty or not a multiple of 64 | `len / 64` | Result of padding the remainder in fresh storage | `len % 64` |

The [bindings](x86/Api/FunsExternal.lean) split off the last element when
present. `Option::filter` runs the **extracted closure** on that pair;
it does not assume which arm to take. Array repetition uses Aeneas's
`Array.repeat`. We check the generated `MaybeUninit<u8>` copy dictionary
separately; the repetition does not call it. No read of `none` supplies a byte.

[Single.lean](x86/Single.lean) states the two remaining contracts:

* `Padding` is needed **only** for the second row. Given fewer than 64 bytes,
  `pad_block` must return those bytes followed by zeros. The returned view
  and the destination writeback must agree on all 64 initialized bytes.
* `Kernel` takes the selected platform, up to 15 full blocks, a key, a separate
  64-byte final block, a length byte at most 64 and any flags byte. The
  eight little-endian words returned by `call` must match the [program](../c1.py)
  selected by the number of **preceding** blocks. `X86Chunk.kernel_iff`
  proves this equivalent to returning the exact 32 bytes: chain the prefix
  at counter zero, then compress the **actual 64 bytes** of the last block
  with the supplied length and root flags. `X86Chunk.value` connects that
  calculation to C2SP `chunkNode`. `realized` witnesses consistency, not
  native correctness.

**Checking your release library.** With `z3-solver` installed as for the
[Arm check](#checking-the-arm64-macos-chunk-call), run:

```sh
python3 tools/verify/api/run.py --suite x86-linux --x86-chunk --out-dir ../x86-proof
```

Use `x86-macos` instead of `x86-linux` to check Intel macOS. The [checker](chunk_call.py)
exposes `pad_block` and all three `Platform` `call` shims in a separate
`-Ccodegen-units=1` release object and proves them in [x86.py](../x86.py) + Z3:
`pad_block` for every length 0 through 64 (exact copy, zero pad, strict `[0, n)`
source bounds, return pointer, stack and callee-saved registers), and `call` for
`SSE41`/`AVX2` (`sse41_chunk_root`) and `AVX512` (`avx512_chunk_root`) across
valid symbolic bounds (SysV 16-byte stack alignment, exact `packed` argument,
32-byte output copy, arbitrary upper bits of `u8` arguments) plus both
out-of-bounds panic paths (`prefix.len() >= 16` and `last_len > 64`). It also
reads the SSE4.1 and AVX-512 instructions from the just-built core archive.
For **each** entry it checks all 16 counts, plus the count-zero prefix
where the input pointer equals the last-block pointer. Symbolic inputs
include every byte of both blocks and key, the full flags byte (even with
`CHUNK_START` set) and all values of the length byte. The [instruction
prover](../prove_x86.py) uses the same steps as the Arm proofs, with
counter zero, start byte 1 and end byte 10. The checker matches the row
digest to the release proof and checks each worker's row. The reusable
`.rlib` and `.rmeta` pairs are in `../x86-proof/x86-linux/release/lib/`.
The two-vector client runs only on a matching host. On other hosts it
is cross-compiled to an object, not executed.

Trust the disassembly, instruction model, row printer, symbolic comparison,
translation to Z3, valid buffer assumptions, and correspondence between the
`-Ccodegen-units=1` probe object and inlined callers in the archive. The
[binding checks](block.py) pin the shims, short-load helper, trace hook,
extern declarations, assembly and proof inputs for review. Memory layout,
inlining/compilation of the caller, and final link remain outside the proof.
The source proof does not cover `pair::parent` or the incremental stage,
which also use `pad_block`.

### One-block compression kernels

The same command proves the two kernels behind x86-64 `C1`:
`blake3_servil_compress_in_place_sse41` and `_avx512`, **as found in the
archive**. For every chaining value, block, counter, length byte and flags
byte, the eight words written back equal C2SP's compression. Nothing is
assumed about the upper 56 bits of the two byte arguments.

Each kernel loads three 16-byte constants relative to `rip`. The
[checker](chunk_call.py) takes exactly those bytes from the same archive
member: on ELF from the one `.rodata` section through `R_X86_64_PC32`, on
Mach-O from `__static_data` through `X86_64_RELOC_SIGNED`. It rejects a
`rip` operand without such a relocation, a relocation anywhere else, and
any other data read. On Mach-O that section is writable when loaded; the
proof reads the object's bytes and assumes nothing changes them.

`sse41::compress_in_place` and `avx512::compress_in_place` are the Rust
cuts in the Lean extraction. In the probe build each must compile to a
single `jmp` relocated to its kernel, so every argument register and the
stack reach the kernel as the caller left them. [block.py](block.py) pins
both shims and their extern declarations.

With this, [`--guarantee`](guarantee.py) splits `C1_x86` as Lean states it:
the two kernel laws are checked, and `wide_avx512 returns` (a read of the
cached CPU-feature word) is still assumed. The batch kernels behind
`Backend.OpenRows` are not part of this check.

## Streaming `ChunkState`, `Output`, Merkle helpers, and seekable XOF `OutputReader` checks

[stream_check.py](stream_check.py) runs the same offline dual-profile (`dev` and `release`) Charon/Aeneas/Lean 4.36.0 pipeline on the unmodified streaming chunk, Merkle-geometry, parent-node, and seekable XOF source (`src/hasher.rs`, `src/lib.rs`, `src/platform.rs`) for `x86_64-unknown-linux-gnu` and `x86_64-apple-darwin`, checking **35** source statements per profile:

* **Streaming `ChunkState` and `Output` ([stream/Chunk.lean](stream/Chunk.lean)).** Under `C1` only (and reusing the pure-Rust Zen-5 scalar proof `X86Scalar.compress_eq` for `<= 32`-byte blocks), proves `ChunkState::new`, `count`, `start_flag`, `Platform::compress_blocks`, `ChunkState::update` (every branch: partial buffer fill, full-block flush with zero-tail restoration, multi-block `compress_blocks`, trailing buffer fill, and fail-closed overflow refusal above `1024` bytes in both `dev` and `release`), `ChunkState::output` equal to C2SP `Blake3.chunkNode`, `Output::chaining_value`, `Output::root_bytes`, and arbitrary-split multi-call streaming invariance (`Chunk.streaming_split_invariant`).
* **Seekable XOF `OutputReader` and past-`2^64-1` refusal ([stream/Xof.lean](stream/Xof.lean)).** Under `C_xof` (`compress_xof` and `xof_many`, backed separately by `prove_output.py` and `prove_output8.py`), proves `Output::root_output_block`, `OutputReader::{new, position, remaining, set_position, fill_one_block, fill}`, block-cache coherence (`ValidReader`: `cache_valid` holds only strictly mid-block, `set_position` and block-boundary completion invalidate the cache), fail-closed refusal of reads past byte `2^64 - 1` in both `dev` and `release` (`Xof.fill_past_end_refused`), and arbitrary-split multi-call streaming XOF equivalence (`Xof.streaming_split_invariant`) against C2SP `Blake3.output`.
* **Merkle subtree alignment, overflow saturation, and parent-node XOF composition ([stream/Extra.lean](stream/Extra.lean)).** Proves `hasher::ones` (exact 64-bit popcount `≤ 64`), `hasher::subtree_len` (for every `counter < 2^54` and `1024 < remaining`, overflow-free execution returning the strictly largest power-of-two chunk subtree `1024 * 2^k ≤ remaining` with `2^k ∣ counter`), `ChunkState::saturate_count` and its compile-time byte-count assertion (`(2^54 - 1) * 1024 + 15 * 64 + 63 = 2^64 - 1`), and `hasher::parent_output` equal to C2SP `Blake3.parentNode` — composed end-to-end with `Output::chaining_value`, `Output::root_bytes`, and seekable `OutputReader::new → set_position → fill`.
* **Planted semantic fault controls ([stream_controls.py](stream_controls.py)).** Fourteen planted Rust faults — including release-only past-`2^64-1` XOF guard removal, release-only chunk overflow guard removal, stale `OutputReader` cache on seek or block boundary, missing `ROOT`/`CHUNK_START`/`CHUNK_END` flags, omitted zero-tail buffer clear on flush, big-endian `le_bytes`, off-by-one shift or omitted low-bit mask in `subtree_len`, swapped children in `parent_output`, and short `saturate_count` — each translate cleanly and fail in their exact target Lean module (`Xof`, `Chunk`, `Kernel`, or `Extra`).

## Incremental `Hasher` state machine, `hasher::{push, fill}`, `Hash`, and `convenience::hash` checks

[hasher_check.py](hasher_check.py) runs the same offline dual-profile (`dev` and `release`) Charon/Aeneas/Lean 4.36.0 pipeline on the unmodified incremental `Hasher` state machine, lazy Merkle stack promotion, and public `Hash`/`convenience::hash` entry points (`src/incremental.rs`, `src/hasher.rs`, `src/lib.rs`, `src/convenience.rs`), checking **21** additional source statements per profile:

* **2-byte `HasherState` / `HintCode` bijection and poison/re-entry guards ([hasher/State.lean](hasher/State.lean)).** Proves `HintCode::from_hint` exact page-quantized encoding and saturation at `253` (`1 MiB`), `HasherState::{encode, decode}` exact left-inverse bijection on all reachable states (`Ready 0..=253`, `Finishing 0..=253` with bit 8 = `0x0100`, `Poisoned = 0x0200`), `incremental::check_input_room` exact `2^64 - 1` message-length domain guard (`ok ()` iff `count + incoming < 2^64`, `fail .panic` otherwise), `Hasher::mark_finishing` `#465` poison fail-stop and `finalize_each` duplicate-hasher detection, `Hasher::clear_finishing` exact rollback (`clear_finishing (mark_finishing h) = ok h` preserving every `HintCode` while leaving `Poisoned` untouched), `Domain::is_plain`, exact overflow-free `HasherCore::count` and `Hasher::count`, and `Hasher::is_plain_single_chunk_staged`.
* **Public `Hash` and `convenience::hash` ([hasher/HashApi.lean](hasher/HashApi.lean)).** Proves `Hash::{as_bytes, from_bytes}` roundtrip bijection, `Hash::from_slice` exact 32-byte acceptance/rejection, and `convenience::hash` dispatch with `Blake3.IV` and `flags = 0` against C2SP `Blake3.hash`.
* **Lazy Merkle stack push & chunk-boundary rollover ([hasher/StackFill.lean](hasher/StackFill.lean)).** Proves `hasher::push` exact binary-counter merge (`popcount(counter - initial)`) + CV push, and `hasher::fill` across all three regimes (empty chunk no-op, partial-chunk accumulation with empty remainder and untouched stack, and full-chunk rollover computing `Output::chaining_value`, pushing onto `CvStack`, initializing `ChunkState::new key (counter + 1) flags platform`, and returning the exact unconsumed tail).
* **Planted semantic fault controls ([hasher_controls.py](hasher_controls.py)).** Eleven planted Rust faults across `src/convenience.rs`, `src/incremental.rs`, `src/lib.rs`, and `src/hasher.rs` (wrong flags in `convenience::hash`, wrong `HintCode` threshold or saturation, `Finishing` tag collision, off-by-one `check_input_room`, inverted `mark_finishing` or `Domain::is_plain`, `clear_finishing` dropping hints, strict `<` single-chunk staged bound, wrong `push` merge target, and skipped counter increment in `fill`), each translating cleanly and failing in its exact target Lean module (`HashApi`, `State`, or `StackFill`).

## Constant-time slice equality, C ABI descriptors, `Domain`/`Mode` key derivation, and parallel Merkle-tree algebra checks

[extra_check.py](extra_check.py) runs the same offline dual-profile (`dev` and `release`) Charon/Aeneas/Lean 4.36.0 pipeline on 22 additional unmodified roots across `src/ct.rs`, `src/output_common.rs`, `src/lib.rs`, and `src/throughput.rs`, checking **27** additional source statements per profile:

* **Constant-time slice comparison, views, and C ABI descriptor zero-padding ([extra/CtDesc.lean](extra/CtDesc.lean)).** Proves `ct::eq_slice_32` exact length-32 rejection and equality under `ct::eq_32`, `ContextKey::{from_bytes, as_bytes}` bijection, `Hash::as_slice` / `HexHash::as_bytes` exact views, and `output_common::Input::new` exact zero-initialization of all 6 C ABI padding bytes.
* **`context_key` and all four `Domain::from_mode` variants ([extra/DomainMode.lean](extra/DomainMode.lean)).** Closes the raw-context `throughput::context_key` cut against C2SP `Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT`, and proves `Domain::{plain, from_mode, key, flags}` and `TreeHasher::of_domain` exact against C2SP `Blake3.lean` across `Plain`, `Keyed`, `DeriveKey` (two-stage `Blake3.derive_key`), and `DeriveKeyWith`.
* **Parallel Merkle-tree coordinate algebra and right-edge reduction ([extra/TreeAlgebra.lean](extra/TreeAlgebra.lean)).** Proves `throughput::level_of` exact power-of-two chunk height and refusal, `throughput::place` & `throughput::subtree_place` exact packing and `1024 * 2^level` length check, `throughput::half_places` & `Cv::halves_bytes` exact parallel-pool sibling guard (accepting valid child halves and refusing swapped, unset, or wrong-subtree CVs), `Cv`/`LastCv` accessors, and `TreeHasher::last_parent_cv` exact right-edge C2SP `Blake3.parentNode` merge and non-sibling refusal.
* **Planted semantic fault controls ([extra_controls.py](extra_controls.py)).** Ten planted Rust faults across `src/ct.rs`, `src/output_common.rs`, `src/lib.rs`, and `src/throughput.rs`, each translating cleanly and failing in its exact target Lean module (`CtDesc`, `DomainMode`, or `TreeAlgebra`).

## Multi-threaded `blake3-servil` (`threads/`) lane-splitting, wire-queue, park/wake, `OutputReader`, and end-to-end `fold_multi_cvs` Merkle piece-fold checks

[threads_check.py](threads_check.py) runs the same offline dual-profile (`dev` and `release`) Charon/Aeneas/Lean 4.36.0 pipeline on 24 unmodified roots across the multi-threaded `blake3-servil` crate (`threads/src/{lanes,pipeline_wire,pipeline,park,wrappers}.rs`), checking **26** additional source statements per profile:

* **Lane mode splitting and piece sizing ([threads/Lanes.lean](threads/Lanes.lean)).** Proves `lanes::parts` / `lanes::whole` exact roundtrip across all four `Mode` variants (`Plain`, `Keyed`, `DeriveKey`, `DeriveKeyWith`), fail-closed refusal on missing keys, and `lanes::next_piece_len` exact power-of-two chunk sizing in `[8192, 131072]` (`2^13 .. 2^17`) plus fail-closed `threads = 0` refusal in both `dev` (`debug_assert!`) and `release` (`divisionByZero`).
* **FIFO wire queue, room-refword, execution flags, slot tiers, park/wake fanout, and `OutputReader` ([threads/Wire.lean](threads/Wire.lean)).** Proves `pipeline_wire::IndexRing::{is_empty, front, push_back, pop_front}` exact FIFO queue semantics, branchless wraparound, capacity-full panic refusal, and empty-to-empty roundtrip; `RoomRefword::{from_raw, is_closing, credits}` exact disjoint high-bit / credit decomposition; `ActionExec::{from_flags, is_custom, is_sme2}` 2-bit bijection; `pipeline::slot_tier` exact `k - 10` tier indexing; `park::split` exact wake conservation (`now ≤ fanout ∧ now + owed = need`); and `wrappers::OutputReader::{from_core, fill, position, remaining, set_position}` exact XOF delegation, cursor arithmetic (`position + remaining = 2^64 - 1`), and C2SP slice extraction.
* **End-to-end lazy Merkle piece-fold to C2SP root digest ([threads/Fold.lean](threads/Fold.lean)).** Above the verified `blake3-servil-core` `TreeHasher::{parent_cv, last_parent_cv, root_hash}` boundary (`ThreadsContract`, proved non-vacuous by `ThreadsVerify.runtime_consistent`), proves `pipeline::merge_pieces` (no-op and exact `used - popcount64 count` binary-carry sibling merge chain), `pipeline::push_piece` exact lazy settle + slot write, `pipeline::finish_pieces` exact right-to-left `Rev<slice::Iter>` fold, and **full end-to-end `pipeline::fold_multi_cvs`** (`1 ≤ whole.len < 64` arbitrary multi-piece batches → exact C2SP `Blake3.leftCount`-balanced Merkle tree root digest `merkleRoot`, plus empty-slice panic refusal).
* **Planted semantic fault controls ([threads_controls.py](threads_controls.py)).** Twelve planted Rust faults across `threads/src/{lanes,pipeline_wire,pipeline,park,wrappers}.rs` (dropped key in `lanes::parts`, off-by-one shift in `next_piece_len`, inverted `IndexRing::is_empty`, off-by-one wraparound in `push_back`, missing wrap in `pop_front`, unmasked closing bit in `RoomRefword::credits`, broken `ActionExec::is_custom`, double-wake bug in `park::split`, off-by-one `OutputReader::remaining`, swapped sibling children in `merge_pieces`, forward iteration instead of `.rev()` in `finish_pieces`, and wrong preceding count in `fold_multi_cvs`), each translating cleanly and failing in its exact target Lean module (`Lanes`, `Wire`, or `Fold`).

## Public `Hasher` and `HasherCore` streaming lifecycle checks

[inc_check.py](inc_check.py) runs the same offline dual-profile (`dev` and `release`) Charon/Aeneas/Lean 4.36.0 pipeline on 12 unmodified roots across `src/incremental.rs`, checking **27** additional source statements per profile:

* **Construction, key extraction, and 16 KiB SIMD group-push ([inc/GroupPush.lean](inc/GroupPush.lean)).** Proves `Hasher::{from_core_state, from_core, is_plain, fresh_key, take_held}` and `HasherCore::{count, merge_cv_stack, push_cv, push_group}`: exact initial `READY_NONE` state and empty stage, key extraction, and aligned 16 KiB group push.
* **Reset, 5-branch `root_output`, `#465` poison fail-stop, `finalize`, `finalize_xof`, and `update` ([inc/Lifecycle.lean](inc/Lifecycle.lean)).** Proves `HasherCore::reset` and `Hasher::reset` (including poison recovery to an unpoisoned empty `Hasher` yielding the exact C2SP empty-message digest), `#465` poison refusal, and end-to-end `update` / `finalize` / `finalize_xof`.
* **Planted semantic fault controls ([inc_controls.py](inc_controls.py)).** Twelve planted Rust faults across `src/incremental.rs`, each translating cleanly and failing in its exact target Lean module (`GroupPush` or `Lifecycle`).

## Public `TreeHasher`, `last_max`, `left_len`, and `convenience::hash_xof` checks

[tree_check.py](tree_check.py) runs the same offline dual-profile (`dev` and `release`) Charon/Aeneas/Lean 4.36.0 pipeline on 15 unmodified roots across `src/throughput.rs` and `src/convenience.rs`, checking **29** additional source statements per profile:

* **Merkle split & right-edge byte budget ([tree/LeftAndLast.lean](tree/LeftAndLast.lean)).** Proves `throughput::left_len` exact equality with `1024 * Blake3.leftCount ((len + 1023) / 1024)`, C2SP Section 4.3.2 full-and-big bounds, and `throughput::last_max` right-edge limits.
* **Public `TreeHasher` dispatch & `convenience::hash_xof` ([tree/RootAndApi.lean](tree/RootAndApi.lean)).** Proves `TreeHasher::{new, on_this_core, platform, turn, hash, subtree_cv, subtree_cv_under, subtree_halves, last_cv, root_hash}` and `convenience::hash_xof` exact C2SP equivalence and root truncation refusal.
* **Planted semantic fault controls ([tree_controls.py](tree_controls.py)).** Fourteen planted Rust faults across `src/throughput.rs` and `src/convenience.rs`, each translating cleanly and failing in its exact target Lean module (`LeftAndLast` or `RootAndApi`).

## Batch, `Prepared`/`Part` slot layout (`#458`), `many::assert_slots` OOB guard (`#419`), and SME2 batch-sizing checks

[batch_check.py](batch_check.py) runs the same offline dual-profile (`dev` and `release`) Charon/Aeneas/Lean 4.36.0 pipeline on 15 unmodified pure-Rust roots across `src/block.rs` and `src/many.rs` with **zero runtime hooks / zero external crate axioms**, checking **27** additional source statements per profile:

* **Whole-block `Batch`, `Part::from_checked_slots` (`#458`), and `Prepared::part` ([batch/BlockSlots.lean](batch/BlockSlots.lean)).** Proves `block::blocks_per`, `block::batch_slot_bytes`, `Batch::from_blocks`, `Part::from_checked_slots`, and `Prepared::part` alignment, overflow, and bounds checks.
* **`many::assert_slots` (`#419`) and SME2 batch-sizing planner ([batch/ManySlots.lean](batch/ManySlots.lean)).** Proves `many::slot_len`, `many::packed`, `many::assert_slots` exact bounds/zero-padding acceptance and OOB refusal, and SME2 batch-sizing bounds.
* **Planted semantic fault controls ([batch_controls.py](batch_controls.py)).** Thirteen planted Rust faults across `src/block.rs` and `src/many.rs`, each translating cleanly and failing in its exact target Lean module (`BlockSlots` or `ManySlots`).

## Owning batches, `std::io` adapters and streaming reads

[stdio_check.py](stdio_check.py) checks **41 statements** and requires **36 definitions**
from the wrappers, model and C2SP. It extracts `threads/src/{block,io,wrappers}.rs`
for `aarch64-apple-darwin` (1 MiB heap cap).

* [OwnedAndPacked.lean](stdio/OwnedAndPacked.lean) checks `OwnedBatch` slot rounding,
  multiplication overflow, zero initialization and the guard on `blocks_mut`.
  `Packed<N>` accepts only 16, 32 and 64 bytes and rounds storage up to 128-byte lines.
  These are arithmetic and layout claims in the vector model, not guarantees that a
  native allocation will succeed or fit the allocator's limits.
* [WrappersAndIo.lean](stdio/WrappersAndIo.lean) checks `OutputReader::read` up to
  `u64::MAX` (including EOF and the untouched buffer tail), `Hasher` writes and flushes,
  `fill` retries on `Interrupted`, and rejection of an oversized first read. For a finite
  [ReadModel](stdio/Contract.lean) trace, `stream_heap` and `copy_wide` feed the bytes
  to the hasher in order **before** propagating a read error.
* [Seek.lean](stdio/Seek.lean) checks all `std::io::Seek` requests. `Start`
  accepts the full `u64` range. `Current` adds the signed `i64` offset in
  mathematical integers, refusing a negative target and saturating a target
  above `u64::MAX` **at** `u64::MAX`. It checks the casts, checked and
  wrapping `i128` addition, clamp and conversion. `End` is always refused.
  Both refusals pass `InvalidInput` and the corresponding message to the
  error constructor and preserve the reader. The routing proofs for all
  three cases need no success assumption about core cursor calls. They
  check that the success reply reads the **updated** position.
* [Seek.finalized](stdio/SeekRead.lean) composes `Hasher::finalize_xof` with
  **any finite sequence** of these seeks and reads. Each read gets the
  contiguous C2SP slice at that cursor, clipped at EOF, and leaves the rest
  of the supplied buffer unchanged. The history includes reads after a
  refused seek. At `u64::MAX` a read returns zero; a backward seek can still
  read earlier bytes. `Seek.stream_prefix` derives agreement between output
  lengths directly from `Blake3.output`, not a second window oracle. The
  finite caller is a composition of the extracted methods, not a proof of
  all possible `std::io` clients.
* The public `Hasher::update_reader` proof covers both success and an I/O error.
  In either case, finalizing the resulting state gives the C2SP digest of the prior
  input followed by the bytes delivered. The wrapper returns the modeled error
  unchanged. On success, changes through the returned `&mut Self` write back to
  the caller. Separately, if the initial empty core update fails, the wrapper
  propagates that failure without requiring any reader contract. This does not
  prove which core states panic or model the reader's external side effects.
* For `?` on the error path, the generated call discards an extra writeback field
  that the pinned prelude's `from_residual` does not supply. A [reversible binding](stdio_check.py)
  restricted to this call uses [fromResidualBorrow](stdio/Api/FunsExternal.lean):
  it runs the original conversion and pairs its result with unit. No hasher is
  borrowed through an error.
* Reads may return any positive prefix that fits the supplied buffer. The theorem
  `capped_reader_model` exhibits a reader returning one byte at a time from a single
  chunk of arbitrary length, then an error. A trace fixes the positions of errors and
  retries in advance, not the size of each read. It assumes successful reads leave the
  unused tail alone and errors and EOF leave the buffer unchanged. It does not cover
  every `Read` implementation (for example, an error on every third call rather than
  at a particular byte offset). The 64 KiB heap cap on non-AArch64 targets is not checked here.
* The model assumes `StdioContract` for the core calls, including successful updates on
  unpoisoned states within the cumulative `2^64 - 1` byte limit. The optional heap
  capacity is positive when present; it is **not** the user's raw length hint. This
  suite does not prove the core implements the contract, cover infinite readers or
  allocation failures. The seek/read history additionally assumes `Seek.Sets`:
  the core setter changes the cursor but not the output stream. It does not
  strengthen the contract of the older read and update proofs.
* **Seek extraction boundary.** The pinned Aeneas cannot translate the
  `dyn Error` type in the `Into<Box<dyn Error + Send + Sync>>` dictionary
  for `io::Error::new`. Both arguments here are concrete (kind, `&str`).
  [seek_error.py](seek_error.py) checks those two uses in `seek`, drops only
  the type witness, unused opaque foreign conversion and associated metadata,
  and checks structural recovery of the original LLBC. It retains `charon.llbc`
  and `api.llbc`, and checks the Rust source bytes and profile. The opaque
  constructor returns a supplied error token; no proof of its allocation,
  internal representation or display. The adapter, `TryFrom<i128>` model,
  JSON reader and compiler chain are trusted, not proved by Lean.
* [stdio_controls.py](stdio_controls.py) plants 23 faults, including truncating
  the line count, omitting the write, skipping the initial empty update in
  release, swallowing a read error, rolling back bytes already delivered,
  changing signedness, moving on refusal and breaking the seek limit.

## Run on a fresh checkout

### One-command runner (recommended for users and CI)

Users and GitHub Actions CI (`Rust-to-C2SP Lean 4 API proofs`) run the
same script. It installs the pinned Rust nightly via rustup with the
standard libraries for every target in the suite list. That includes
`x86_64-unknown-linux-gnu` even on Arm hosts: both default x86 drivers
use it. The runner checks the archive hashes for Lean `4.36.0` and
Aeneas/Charon and keeps them, the prelude and a clean Cargo cache under
`~/.cache/blake3-servil-api-verify`.

```sh
python3 tools/verify/api/run.py                     # one target per driver, dev + release
python3 tools/verify/api/run.py --suite all-targets # also check x86_64-apple-darwin (108 + 35)
python3 tools/verify/api/run.py --arm-chunk --x86-chunk  # also verify the release kernels (CI, requires Z3)
python3 tools/verify/api/run.py --suite aarch64     # includes all-length TreeHasher::hash
python3 tools/verify/api/run.py --suite stdio       # only owning batches and I/O
python3 tools/verify/api/run.py --controls          # also run every fault control (weekly CI)
```

#### Local verify → compile → run on a fresh checkout

To verify all twelve suites, prove the shipped release archive kernels,
compile and run [`chunk_client.rs`](chunk_client.rs) directly against the
retained `libblake3_servil_core.rlib` (no Cargo rebuild), and print the
[`--guarantee`](#what-does-a-run-guarantee-a-caller) report on your own
machine:

```sh
python3 -m venv ~/b3-verify && ~/b3-verify/bin/pip install z3-solver==5.4.1.0
~/b3-verify/bin/python -I -B tools/verify/api/run.py \
  --suite all-targets --arm-chunk --x86-chunk --guarantee --out-dir ~/tmp/b3-proof
```

If your account has `git-bolt`'s global hooks enabled, `lake` fetches pinned
Mathlib as a partial/promisor clone which the `reference-transaction` hook
refuses. Populate the third-party toolchain cache once without global git
config, then run the command above normally:

```sh
GIT_CONFIG_GLOBAL=/dev/null ~/b3-verify/bin/python -I -B tools/verify/api/run.py --bootstrap-only
```

### Manual driver invocation (bring your own toolchain)

Supported host configurations: macOS (`otool`, `DYLD_LIBRARY_PATH`) and Linux (`ldd`, `LD_LIBRARY_PATH`), with CPython 3.11+, GNU `timeout` with `-k`, Rustup `nightly-2026-11-25` (rustc `739adecd4`, `rustc-dev`, `rust-src`, `llvm-tools`, plus the target's `rust-std`), Cargo cache populated for `tools/release/Cargo.lock`. No Cargo profile, flags, config or compiler overrides. If needed, use a separate populated `CARGO_HOME` with no config files and run in a directory with no parent Cargo config. Use Aeneas `nightly-2026.12.12-b89ab1e` and bundled Charon 0.1.341, including the built `backends/lean` and `.lake/packages` at its manifest revisions. Use the Lean 4.36.0 release (`611c117bf`) with `leanexport`, `leanchecker` and `leanchecker-paranoid`. These tools are isolated from the repository's other Lean pins. Do not update those pins.

```sh
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export AEB=/absolute/path/to/aeneas-release/backends/lean
export LEANBIN=/absolute/path/to/lean-4.36.0/bin
export PATH="$AEB/../..:$LEANBIN:$PATH"
mkdir -p "$HOME/tmp"
# AArch64 (126 statements, 65 fault controls):
python3 -I -B tools/verify/api/check.py "$HOME/tmp/check-aarch64"
python3 -I -B tools/verify/api/controls.py "$HOME/tmp/controls-aarch64"
# x86-64 Linux & Intel macOS, controls on the Linux extraction (108 statements each, 40 fault controls):
python3 -I -B tools/verify/api/x86_check.py "$HOME/tmp/check-x86-linux" x86_64-unknown-linux-gnu
python3 -I -B tools/verify/api/x86_check.py "$HOME/tmp/check-x86-macos" x86_64-apple-darwin
python3 -I -B tools/verify/api/x86_controls.py "$HOME/tmp/controls-x86"
# Streaming ChunkState, Output, Merkle helpers, and seekable XOF OutputReader (35 statements each, 14 fault controls):
python3 -I -B tools/verify/api/stream_check.py "$HOME/tmp/check-stream-linux" x86_64-unknown-linux-gnu
python3 -I -B tools/verify/api/stream_check.py "$HOME/tmp/check-stream-macos" x86_64-apple-darwin
python3 -I -B tools/verify/api/stream_controls.py "$HOME/tmp/controls-stream"
# Incremental Hasher state machine, push/fill, Hash, and convenience::hash (21 statements, 11 fault controls):
python3 -I -B tools/verify/api/hasher_check.py "$HOME/tmp/check-hasher"
python3 -I -B tools/verify/api/hasher_controls.py "$HOME/tmp/controls-hasher"
# Constant-time slice equality, C ABI descriptor, Domain/Mode, context_key, and parallel Merkle algebra (27 statements, 10 fault controls):
python3 -I -B tools/verify/api/extra_check.py "$HOME/tmp/check-extra"
python3 -I -B tools/verify/api/extra_controls.py "$HOME/tmp/controls-extra"
# Multi-threaded blake3-servil (threads/) lane-splitting, wire rings, park/wake, OutputReader, and fold_multi_cvs Merkle piece fold (26 statements, 12 fault controls):
python3 -I -B tools/verify/api/threads_check.py "$HOME/tmp/check-threads"
python3 -I -B tools/verify/api/threads_controls.py "$HOME/tmp/controls-threads"
# Public Hasher / HasherCore streaming lifecycle (27 statements, 12 fault controls):
python3 -I -B tools/verify/api/inc_check.py "$HOME/tmp/check-inc"
python3 -I -B tools/verify/api/inc_controls.py "$HOME/tmp/controls-inc"
# Public TreeHasher, last_max, left_len, and convenience::hash_xof (29 statements, 14 fault controls):
python3 -I -B tools/verify/api/tree_check.py "$HOME/tmp/check-tree"
python3 -I -B tools/verify/api/tree_controls.py "$HOME/tmp/controls-tree"
# Zero-axiom Batch/Part/Prepared slot layout (#458), many::assert_slots (#419), and SME2 batch-sizing proofs (27 statements, 13 fault controls):
python3 -I -B tools/verify/api/batch_check.py "$HOME/tmp/check-batch"
python3 -I -B tools/verify/api/batch_controls.py "$HOME/tmp/controls-batch"
# OwnedBatch, Packed<N>, std::io, streaming copy and seek (41 statements, 23 fault controls):
python3 -I -B tools/verify/api/stdio_check.py "$HOME/tmp/check-stdio"
python3 -I -B tools/verify/api/stdio_controls.py "$HOME/tmp/controls-stdio"
```

Each command requires a new output directory outside the checkout. The driver builds two clean copies offline using the release lock. It checks development (overflow and UB checks on) and release (off) **independently**. Rust contract checks are off in both. Each proof uses the actual operators it gets. The driver then checks the arithmetic lowering differences without depending on local variable names. The `stdio` driver records its two certificates, claim counts and arithmetic differences in `summary.json`. For drivers using the policy format below, `passed.json` is written only after both successes. It records the target, both proof digests, theorem/definition inventories and external correctness hypotheses by claim. These labels are a review aid, not a derivation of assumptions. Read the precise statements for input conditions. The driver does not run the native proofs. Each profile has a `checked.json` with source, compiler and proof fingerprints, `raw/` for LLBC and the original translation, `gen/` for Lean inputs, logs and a `proof.ndjson` kernel export. No template is compiled as axioms.

Every suite requires **both** kernel checkers to accept the same bytes and
records both tool digests. For the two full entry suites, the [term
audit](certificate.py) checks 33 proof paths and, separately, 39 execution
paths. Arm adds 45 proof paths and 16 execution paths for the startup
sequence and checked chunk programs. x86-64 adds 77 and 32 for the
same startup sequence and the single-chunk caller, including the filter closure and both lower calls.
Both proof graphs must reach the checked rows through the chunk contracts.
The execution paths must reach translated
definitions without following theorem bodies or calling the specification
or witness machines. The one exception is by name: Arm's startup monitor
ends by converting each result byte with `Walk.byte`, whose own body is
searched under the same rule. In particular a repeated `TreeHasher::hash` cannot
reach context setup. This guards against drift; it does not establish the
soundness of extraction.

The [entry controls](entry_faults.py) alter the context tag, prepared mode,
scratch key, material flags and plain hash on both architectures. They also
change Arm's prefetch and turn threshold and x86's worker and tree flags.
Reversing Arm's size guard must put an atomic load opposite the expected
unheld turn in the same failed goal. The startup faults weaken the acquire
check or release publication, confuse the whole word with the low byte,
change the owner tag, lose a high bit or store a wrong completion value.
Moving `run()` before the barrier must put the two different call orders
in the same failed equation. The high-bit and completion faults affect
only the release build. Each fault requires the changed and expected operands;
repeating the first key word must fail all three non-plain cases. The
three-chunk x86 level control requires the explicit disagreement between
counting trailing zeros of 3 and refusing that subtree. The parallel-tree
control checks that same disagreement on a symbolic chunk count whose
power-of-two test returned false. The inverted FIFO predicate must fail
both the empty and nonempty equations.

The controls change only disposable copies. All suites use [one diagnostic check](control_result.py):
Lean must exit with code 1 and report a recognized proof error in the expected module.
Every positioned error must match that module and a known proof diagnostic or
a secondary message: unused `simp` arguments, an unused termination hint,
or `simp` making no progress. None of those counts as a proof failure.
An unlocated error or a recognized resource
failure invalidates the run even alongside a failed goal.
This is a check of the diagnostic, not a proof of the reason a tactic failed. The runner
keeps at most `--jobs` controls in flight. It removes completed temporary workspaces
before scheduling more, but keeps results requested with `--out-dir`.

A split off by one must stop the proof after successful translation. Removing the short-length assertion in release only must leave the development proof green and stop the release proof. The walk checks must also catch a counter advanced in bytes instead of chunks, stopping at three children, reversing the pair, losing the whole-tree guard and dropping the right length from `ahead`. The one-block controls cover the root bit, counter, length shift, byte order, padding and width. The stored-root controls change the level encoding, maximum right length, child order and total-length check. The adapter checks change NEON's degree, omit the root flag from its parent and drop the chunk's domain flags. A timeout or unrelated compilation error is not success.

The [x86-64 chunk controls](x86_controls.py) invert the filter, count the
last block twice, use 0 for a full block or 64 for a partial one, drop
whole blocks before padding, pad the wrong slice, substitute the IV, or
lose flags or the size check only in release. Each must give its entire
failed equation. Dropping the prefix must include the case with **both**
a nonempty prefix and a nonempty remainder.

The AArch64 chunk and routing controls substitute the tail pointer for the
prefix, force a single block, change padding, final length, start/end flags,
kernel variant, cutoff, counter, child order, pinning or the 16 KiB turn
threshold, or remove a length guard. Each must leave the disputed values
in the same failed Lean goal. The guard and threshold faults change only
the release profile.

## Check locally without running a producer's build

With your own verified copy of [certificate.py](certificate.py), Lean tools and an independently approved `passed.json` for these **reviewed** exports:

```sh
python3 -I -B tools/verify/api/certificate.py /path/to/dev/proof.ndjson "$MY_POLICY" dev
python3 -I -B tools/verify/api/certificate.py /path/to/release/proof.ndjson "$MY_POLICY" release
```

The reader checks the exact export digest, names, axiom inventory and terms, not an attached claim about its origin. Don't get the script or acceptance policy solely from the bundle being checked. To establish correspondence to source, inspect the statement and rerun `check.py` on that source. A certificate passing for one target is not evidence for other targets, or for code inlined or linked into a particular application.

## Relying-on boundary and maintenance

This verification relies on the specification, Rust/MIR extraction, Charon, Aeneas and its standard library models, and the Lean kernel. Only `propext`, `Classical.choice` and `Quot.sound` are admitted as axioms. The extra [prelude](Api/FunsExternal.lean) supplies `TryFrom<u64> for usize` through Aeneas's own checked conversion, a failing (unreachable) formatter and inclusive-range membership (used only for a fresh `usize` range). For the AArch64 dispatcher the prelude also supplies `FnMutWithRow`, modeling Aeneas’s result, closure state and mutable slice writeback as [described above](#aarch64-packed-dispatch). The split and generic walk do not use the one-block or packed-worker slots above. Assertion failure is modeled; text and unwinding are not. UB checks are not a proof of absence of UB.

For each covered change, a core maintainer should regenerate and record the two profiles on the exact revision, check the assumption list, rerun the controls and measure repair time separately from execution time. Missing or stale evidence leaves coverage open. This command neither posts a status nor modifies a release gate.
