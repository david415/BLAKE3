# How BLAKE3-Servil protects your results

BLAKE3-Servil computes official BLAKE3 hashes and stays within your buffers.
When a call breaks a checkable rule (such as bad shape, unaligned or short
buffers, or out-of-range tree coordinates), the call panics before returning a
wrong hash (and startup self-test failure or early drop of an active `Pipeline`
loan aborts the process); properties the library cannot inspect, such as
supplying `Cv`s produced under a mismatched key to `TreeHasher`, remain the
caller's responsibility as documented on `TreeHasher`.

The [quality manual](docs/quality-manual.md) holds BLAKE3-Servil's full
verification contracts and reproduction commands. Organization-wide
engineering and supply-chain standards live in the
[Servil Software Factory Manual](https://github.com/servil-software-factory).

## What we check

| Layer | How we check it | What remains outside it |
|---|---|---|
| Assembly kernels | [The proof suites](tools/verify/README.md) compare assembled instructions with a BLAKE3 specification. They check outputs, memory accesses, calling conventions and whether branches or addresses depend on secrets. The packed suites cover 248 x86-64 and 172 AArch64 cases, including counter tweaks, chains and Merkle paths. Separate suites cover RISC-V scalar and vector compression and Cortex-M Thumb-2 and Helium MVE. We cross-check instruction models against native CPUs or QEMU. On Tier 1 Windows x86-64 COFF builds, `build.rs` emits Microsoft x64 `.pdata`/`.xdata` SEH unwind tables for all 52 stack-adjusting assembly frames (verified via `llvm-readobj --unwind` and live Windows `RtlLookupFunctionEntry` / `RtlVirtualUnwind` on dedicated Windows 11 hardware). | Each harness specifies which group counts, step counts and other inputs it proves. The proofs do not cover other shapes, erasure of scratch space, the surrounding Rust, or defects in the toolchain, hardware or emulator. |
| Rust API source proofs (Lean 4) | [Ten suites](tools/verify/api/README.md) check 448 statements about the core hash and XOF, tree and batch operations, dispatch, thread coordination helpers and streaming I/O. On Arm64 macOS and x86-64 Linux and macOS, [Entry.derive](tools/verify/api/Entry.lean) follows both phases of key derivation. Constructing a receiver once, reusing a context key and calling `hash_with` afresh agree with C2SP at every length. On AArch64 Darwin [TreeHasher::hash](tools/verify/api/HashAll.lean) gives the C2SP digest for every length under [per-path assumptions](tools/verify/api/README.md#whole-messages-on-aarch64). Through 1,024 bytes, on both [Arm64](tools/verify/api/README.md#checking-the-arm64-macos-chunk-call) and [x86-64](tools/verify/api/README.md#one-chunk-on-x86-64), Lean checks the caller's final block, true length and the same 16 programs used to check the assembly kernels. At 1,025–2,048 bytes Rust combines two ordered child values; above that it calls the serial tree walk. The [per-lane proof](tools/verify/api/Tweak.lean) checks the Rust caller and scalar remainder assuming the vector worker supplies a correct prefix. CI extracts `dev` and `release` Rust and replays each export with `leanchecker` and `leanchecker-paranoid`. Use `--suite all-targets` to add Intel macOS. The [AArch64 dispatcher proof](tools/verify/api/Dispatch.lean) checks group bounds and prefix coverage under callback contracts. [Hasher::update_reader](tools/verify/api/stdio/WrappersAndIo.lean) retains the bytes delivered before an I/O error. [OutputReader::seek](tools/verify/api/stdio/SeekRead.lean) and `read` follow the C2SP stream through any finite sequence, including failed seeks and EOF. The weekly run also checks 198 planted Rust faults. | The self-test worker, kernel shims, pointer correspondence and the [structured-LLBC branch separation](tools/verify/api/README.md#short-messages-on-aarch64) trust boundary. The hash proofs assume [target-specific services](tools/verify/api/README.md#reusing-a-derive-key-context) including native scalar and batch workers. The all-length Arm proofs assume successful turn acquisition and any requested prefetch. Through 1,024 bytes per input, [the startup proof](tools/verify/api/README.md#from-initialization-to-a-short-hash-on-arm64-macos) follows first initialization, reuse and serial hashing under the ordinary scalar chunk law and uncontended startup replies. [Short x86 calls](tools/verify/api/x86/Short.lean) need detection, the selected kernel and, for empty or partial blocks, padding, with the same bound on a raw context. Implicit turn cleanup and concurrent memory effects remain outside the model. The concrete packed worker and callbacks, the 19-lane SME2 pre-pass, the toolchain and its models, code generation, raw `CvStack` storage, worker scheduling and remaining `Pending` adapters. The [I/O proofs](tools/verify/api/stdio/Contract.lean) assume the core hasher and XOF contracts, successful allocations and messages within BLAKE3's length limit. Input streams have finite traces, fixed error positions and an untouched buffer tail. Seeking assumes the core setter and an [opaque error-constructor binding](tools/verify/api/seek_error.py), not native memory or OS behavior. |
| Rust types, lints, and calls | Stateful types hold invariants behind private fields, checked constructors, and RAII guards (`Domain`, `Stage`, `CvStack`, `Block`, `Batch`, `TreeHasher`/`Cv`/`LastCv`, `Loan`), and internal callers go through the same checked APIs as external callers (`hazmat` is gone). Crate `[lints]` tables deny `unsafe_op_in_unsafe_fn`, `unused_must_use`, `unreachable_patterns`, and `clippy::correctness` (with `clippy::all = "allow"` so high-false-positive style/cast lints do not churn CI). Cheap, critical invariants run in every build; `Pipeline` keeps its worker-facing `PipeSlot` alive for the process, frees per-pipeline storage once the `Pipeline` and last surviving `Room` drop (`Lent` observes the retained slot), and aborts if a loan guard drops early. | Keeping loaned memory valid until its hash finishes in the `unsafe` lending call. |
| Thread schedules and memory order | [Shuttle](https://github.com/awslabs/shuttle) runs the thread pool's wake-up code and the `Pipeline` across thousands of schedules, and seventeen planted concurrency bugs each fail the `Pipeline` model. For Apple Arm64 weak ordering, `tools/check-waker-order.py` compiles wait-handshake probes (`WakerSlot`, `Park`, and `sme2_serve`'s announcement/fence paired with a synthetic Acquire load) and verifies their binary CFG fences against `RCpc` loads, rejecting unfenced controls. | Schedules Shuttle has not tried, and weak-memory paths outside those compiled probes. |
| Memory bounds | Guard-page tests and custom guard-page allocators (`tests/guard_alloc.rs`, `threads/tests/guard_alloc.rs`) place unreadable guard pages beside input and output buffers on Linux, macOS, and Windows (`VirtualAlloc` + `PAGE_NOACCESS`), so reading or writing one byte too far crashes at once. | Paths no test runs. |
| `unsafe` Rust and `debug_assert!` | Every `unsafe` block across all three shipped crates (`version`, `core`, `threads`) and build scripts carries a `// Sound:` comment, and every shipped `debug_assert!` carries a `// Debug-only:` comment explaining why it cannot run in release builds; both are verified by `tools/unsafe_reasons.py` (0 undocumented blocks or `debug_assert!`s). | Whether each stated reason holds: people and audits check that. |
| Causal Testing | Every path is checked against official BLAKE3 test vectors and outputs from the official `blake3` crate, plus arithmetic work-count lifecycle tests (`src/lifecycle_counts.rs`). **Causal Testing** (`cargo-causal`) splits each commit's tests from its code to verify red→green causality (`--mode fix` requires `BASE + test_diff` to fail at runtime and `HEAD` to pass; default `auto` mode passes commits whose tests fail to compile on `BASE` due to new/changed symbols and relies on Rule 2 semantic fault planting), paired with cross-family AI semantic fault planting in Rule 2 reviews and handcrafted planted-fault controls (`pipeline_model_controls.py`, `verify/mutants.py`, `dependency_policy.py controls`). | Bugs outside tested shapes and planted fault classes. |
| Supply chain | Shipped library crates (`blake3-servil-core`, `blake3-servil`) have **zero third-party runtime or build dependencies** on every supported platform (`src/ct.rs` replaces `constant_time_eq`, `libc` is dev-only in `6366776f`, and `core::arch::global_asm!` replaces `cc` in `e36ef4d1` / `#487`). CI actions, containers, and bootstrap tools are pinned by full SHA/digest; builds run `--locked`; `tools/dependency_policy.py` enforces `cargo-deny` and `cargo-vet` with ten planted-fault controls. | Bugs or compromise in the Rust compiler, OS C library, or remaining dev/test dependencies. |
| Startup (`initialize()`) | Runs a unified six-case chained pass (~5.5 KiB total input) exercising the active scalar/SIMD/SME2 hardware execution units against official BLAKE3 reference answers (plus x86-64 `LZCNT`/`BMI1` compiled-feature checks) and aborts on a mismatch. | Tampered binaries, later hardware faults, and individual unrolled static assembly variants (covered by Z3 proofs and unit tests). |
| Landing & release reviews | Every change to shipped code gets a cross-family AI landing review (Rule 2) in a sandbox on our build host (`review-landing`). Before each stable release, multiple separate AI agents using leading-edge models with measured recall on a real defect tree audit the source, stateful types' contracts, and the final version diff. *(After `#499`'s stateful-type rollout, 12 blinded before/after GPT Astra audits dropped findings 82.7%, `168 → 29`, with `0` memory-safety findings.)* | Shared AI blind spots: of fourteen audits of the 0.10 candidate, one model reported the wrong hash it held (six of nine found it when asked to write the type's contract). No independent human security audit has been done. |

We also test the proof tools by planting bugs in kernels (such as a wrong
rotation or an out-of-bounds write) and checking that the tools reject them.

## Verify a release

The published Rust library crates build reproducibly from the release tag,
byte for byte (`sh tools/crates-release.sh` and `tools/release_artifacts.py`).
The `b3sum` CLI lives in [`servil-software-factory/b3sum`](https://github.com/servil-software-factory/b3sum).
GitHub Actions rebuilds them on each release and compares each builder's output
independently against the published release artifacts and their digest files.
Release tags are locked against changes.

Releases are not cryptographically signed. Check the SHA-256 and BLAKE3 digests
from a channel you rely on before running or depending on a release artifact.

## Run the tests

Building the shipped library crates requires only Rust (no C compiler).
Running the full test suite also uses [cargo-nextest](https://nexte.st)
and a C compiler (for the official `blake3` test oracle):

```sh
cargo nextest run --release --lib --tests
cargo nextest run --release --manifest-path threads/Cargo.toml --lib --tests
```

## Run the Rust-to-C2SP Lean 4 API proofs

The CI runner pins Rust `nightly-2026-11-25`, Charon `0.1.341`, Aeneas
`nightly-2026.12.12-b89ab1e` and Lean `4.36.0` under `~/.cache/blake3-servil-api-verify`
(with Rust installed by `rustup`). On Linux (`x86_64`, `aarch64`) or Apple Silicon
macOS, install `rustup`, Python 3.11+, `curl`, `tar`, `zstd` and GNU `timeout`:

```sh
python3 tools/verify/api/run.py             # all default suites, dev + release
python3 tools/verify/api/run.py --controls  # also run all planted semantic fault controls
python3 tools/verify/api/run.py --arm-chunk --x86-chunk  # as in CI: also check release kernels (requires Z3)
```

The [quality manual](docs/quality-manual.md) gives commands for the Z3 assembly
proofs and their fault controls.
