# blake3-servil

A fast [BLAKE3](https://blake3.io) implementation with machine-checked assembly kernels for
AArch64 (macOS, Linux, Windows, bare-metal), x86-64 (Linux, Windows, bare-metal), RISC-V 64
(Tier 2: RVV 1.0 + Zvkb), and Arm Cortex-M (Tier 2: Armv8-M / Helium MVE), from the
[Servil Software Factory](https://github.com/servil-software-factory).

**Before 1.0.** The Servil Software Factory aims at software that serves its users reliably
and loyally; [its page](https://github.com/servil-software-factory) says how, and what it
promises for a project it supports. It counts a project as supported from version 1.0.
[SECURITY.md](SECURITY.md) says what we do
about a vulnerability today, and the API may still change between minor versions.

## How fast

<img src="docs/images/hash-epyc-128mib.svg" alt="Hashing one 128 MiB message on an AMD EPYC 9255: BLAKE3 on every core and on one core, beside SHA-256, SHA-1 and SHA3-256, in GB/s" width="720">

Speed depends on your machine and on how your program hashes.
[bench-hashes](https://github.com/servil-software-factory/bench-hashes) measures both on your own
computer; its published maps cover an [Apple M6](https://servil-software-factory.github.io/bench-hashes/benchmark-results/latest/AppleM6/bench-hashes.map.html),
an [AMD Ryzen 7 9700X](https://servil-software-factory.github.io/bench-hashes/benchmark-results/latest/AMDRyzen79700X8CoreProcessor/bench-hashes.map.html),
an [AMD Ryzen 9 3900X on Windows 11](https://servil-software-factory.github.io/bench-hashes/benchmark-results/latest/AMDRyzen93900X12CoreProcessor/bench-hashes.map.html),
an [AMD EPYC 9255](https://servil-software-factory.github.io/bench-hashes/benchmark-results/latest/AMDEPYC925524CoreProcessor/bench-hashes.map.html),
an [AMD EPYC 7443](https://servil-software-factory.github.io/bench-hashes/benchmark-results/latest/AMDEPYC744324CoreProcessor/bench-hashes.map.html),
and an [Intel Xeon Gold 6330](https://servil-software-factory.github.io/bench-hashes/benchmark-results/latest/IntelRXeonRGold6330CPU200GHz/bench-hashes.map.html);
[an overview](https://servil-software-factory.github.io/bench-hashes/) sets every machine side by side.

For independent third-party benchmarking in djb's eBACS / SUPERCOP harness,
`tools/supercop_export.py` generates a deterministic zero-Rust C99 + assembly
bundle from our proved kernels (verified in CI for KATs, zero IFUNC/constructors,
namespace hygiene, and Linux `SECCOMP_MODE_STRICT`); see
[supercop/README.md](supercop/README.md) for quiet native SUPERCOP comparisons
against upstream `crypto_hash/blake3`.

We measure and tune on one memory node. On Linux, the library keeps its
workers on one node, within the CPUs the initializing thread is allowed:
that thread's node or, where another node holds at least twice as many
of those CPUs, the node that holds the most. The application still controls
its own threads and buffer placement. This is for speed, and no hash depends
on it. On a machine with several memory nodes it needs the node topology
under `/sys/devices/system` to be readable and `sched_setaffinity` to be
allowed: where a sandbox hides the one, no node is chosen, and where it
refuses the other for a thread, that thread runs on the CPUs it has. (A pool
of one thread asked for by number,
`initialize_multithreaded(NonZeroUsize::new(1))`, has no workers, so it
reads no topology and binds nothing.)

## How it is checked

**It is new.** AIs wrote it under Zooko's direction, and no human has reviewed it line
by line or audited it. You would be among its first users.

Its checks go further than most:

- **Symbolic Z3 proofs** check assembly kernels. **Lean 4 source proofs** check parts of
  the Rust tree, dispatch, scalar compression, streaming hash and XOF against the C2SP
  specification. On Arm64 macOS and x86-64 Linux and macOS, you can [prepare a
  context once and reuse it](tools/verify/api/README.md#reusing-a-derive-key-context).
  For every message length the proof checks `TreeHasher::hash` and
  `convenience::hash_with` against the same C2SP bytes, including the hash of
  the context itself. It assumes startup and the stated native worker contracts.
  On [Arm64 macOS](tools/verify/api/README.md#whole-messages-on-aarch64),
  for messages up to 1,024 bytes an existing hasher needs only successful
  startup and a scalar kernel. For `convenience::hash` and `hash_with` the
  [startup proof](tools/verify/api/README.md#from-initialization-to-a-short-hash-on-arm64-macos)
  follows the first uncontended `initialize()` through to those short
  results, assuming self-test and atomic replies. Add
  [--arm-chunk](tools/verify/api/README.md#checking-the-arm64-macos-chunk-call)
  to check the compiled scalar handoff and the kernels in a fresh release library.
  Longer messages rely on child values or batch operations,
  parent compression and, above 2,048 bytes, successful platform acquisition.
  On **0–64 bytes** the result also agrees with `compress_at(input, 0)`
  under [its separate contract](tools/verify/api/README.md#short-messages-on-aarch64).
  On [x86-64 Linux and macOS](tools/verify/api/README.md#one-chunk-on-x86-64),
  the proof follows the Rust caller through the last block. For up to
  1,024 bytes it needs detection, the selected chunk kernel and, only for
  an empty or incomplete block, padding. The same bound applies separately
  to a raw context. Add `--x86-chunk` to check the two assembled kernels
  in a fresh release library, not the Rust shims. Both kernel checks use Z3.
  The proofs also cover batch layout and [streaming I/O](tools/verify/api/README.md#owning-batches-stdio-adapters-and-streaming-reads).
  Under the core contracts, `Hasher::update_reader` keeps bytes delivered
  before a read error, and any finite sequence of `OutputReader` seeks and
  reads returns the requested XOF windows. A refused seek leaves the cursor
  alone, and a seek past the end stops at EOF rather than wrapping.
  Run `python3 tools/verify/api/run.py`
  to extract and replay both `dev` and `release` proofs as CI does (Rust `nightly-2026-11-25`,
  Charon `0.1.341`, Aeneas `nightly-2026.12.12-b89ab1e`, Lean `4.36.0` with
  `leanchecker` and `leanchecker-paranoid`). Add `--suite all-targets` for Intel macOS.
  [QUALITY.md](QUALITY.md) explains the assumptions and limits.
- **Causal Testing and planted-fault controls:** every landing verifies red→green
  test causality (`cargo-causal`) alongside cross-family AI semantic
  fault planting and handcrafted fault controls for the concurrency model,
  assembly proof harnesses, and dependency policy.
- Digests are checked against the official test vectors and fixed answers from official
  BLAKE3, and each process checks its active hardware paths before its first hash.
- Memory use is checked with guard pages that catch a kernel reading one byte too far.

Details: [`QUALITY.md`](QUALITY.md). The practices every Servil Software Factory project is
to share: [the Factory's page](https://github.com/servil-software-factory).

## Using it

```toml
[dependencies]
# A release by its full version and its commit's full hash: Cargo fetches
# exactly that commit (and reads the version up to the "+" today).
blake3-servil = { git = "https://github.com/servil-software-factory/BLAKE3", rev = "<the release's commit>", version = "=<X.Y.Z+hash>" }
```

In a clone with the [release](https://github.com/servil-software-factory/BLAKE3/releases)
tag, replace `TAG` with its full name. Use `git rev-parse 'TAG^{commit}'`
for `rev` and the package version in `git show TAG:threads/Cargo.toml`
for `version`. The 40 hex digits after `+` in the crate
version identify its parent, the code before the version stamp. The release
tag uses a different hash: see [Checking what you downloaded](SECURITY.md#checking-what-you-downloaded).

`blake3_servil::BUILD_VERSION` reports the full version. Development builds
include the commit, and builds with local changes also include the Git tree
ID: `X.Y.Z+dev.<commit>.dirty.<tree>`.

```rust
blake3_servil::initialize(); // once, before any other call
let hash = blake3_servil::convenience::hash(b"foobarbaz");
```

`blake3-servil-core` is strictly `#![no_std]` with zero `alloc` usage, zero Cargo features, zero background threads, and zero third-party runtime or build dependencies (no C compiler needed). It provides all single-threaded hashing paths — including `hash_many` on packed `&[[u8; N]]` slices (`N` = 16, 32, or 64), single-block compression with 64-bit counters, chain and Merkle path operations, extended output (`OutputReader::fill`), zero-alloc `Batch::from_blocks` / `Batch::from_blocks_with`, and stack-waved `hash_each` across x86-64 (SSE4.1/AVX2/AVX-512), AArch64 (NEON/SME2), Tier 2 64-bit RISC-V (`RV64I` + `RVV 1.0 Zve32x/Zvkb`), and Tier 2 Arm Cortex-M (Thumb-2 scalar + 4-lane Helium MVE) — and builds for bare-metal `x86_64-unknown-none`, `aarch64-unknown-none`, `riscv64gc-unknown-none-elf`, `thumbv8m.main-none-eabi`, and `thumbv8m.main-none-eabihf` as well as Linux, macOS (Tier 1 AArch64 and Tier 2 Intel `x86_64-apple-darwin`), Tier 1 Windows x86-64 (`x86_64-pc-windows-msvc`/`gnu`), and Tier 2 Windows AArch64 (`aarch64-pc-windows-msvc`/`gnu`). `blake3-servil` wraps `blake3-servil-core` with `std::io` adapters (`Hasher::update_reader`, `Write`, `OutputReader`'s `Read`/`Seek`), owning heap-allocated `OwnedBatch::new` and 128-byte-aligned `Packed<N>` for the same three widths, and multithreading: a multithreaded form of each call, and the `Pipeline`, which hashes a stream of messages as they arrive (with streaming `room`/`commit`, zero-copy caller-owned buffers via `Pipeline::new` + `Pipeline::owned`, fixed-length `OwnedBatch` and `Packed<N>` batches via `Pipeline::batch`, and per-message `Mode` via `Pipeline::message_with`).

The [crate documentation](https://servil-software-factory.github.io/BLAKE3/blake3_servil/) covers the
calls for programs that hash a lot.
The command-line tool `b3sum` lives in its own repository,
[`servil-software-factory/b3sum`](https://github.com/servil-software-factory/b3sum),
and the deprecated/experimental C API wrapper was split out into
[`servil-software-factory/blake3-servil-c`](https://github.com/servil-software-factory/blake3-servil-c)
(not supported).

`blake3-servil-core` runs on Tier 1 64-bit little-endian Arm (Linux GNU/musl, macOS, and bare-metal `aarch64-unknown-none`) and x86-64 (Linux GNU/musl, Windows `x86_64-pc-windows-msvc`/`gnu`, and bare-metal `x86_64-unknown-none`, on a CPU with SSSE3 and SSE4.1: Intel since 2008, AMD since 2011 — using the exact same Z3-proved x86-64 SSE4.1/AVX2/AVX-512 assembly via `core::arch::global_asm!` with zero C compiler required, Win64 COFF `.pdata`/`.xdata` SEH unwind tables for all 52 non-leaf assembly frames, guard-page allocation tests, and native Windows 11 hardware benchmarks), plus Tier 2 Intel macOS (`x86_64-apple-darwin`, same Z3-proved x86-64 SSE4.1/AVX2/AVX-512 Mach-O assembly via `core::arch::global_asm!` with zero C compiler, natively CI-tested on GitHub Actions Intel macOS), Tier 2 Windows AArch64 (`aarch64-pc-windows-msvc` and `aarch64-pc-windows-gnu`, build-verified AArch64 NEON assembly via `core::arch::global_asm!`), Tier 2 FreeBSD, OpenBSD, and NetBSD (x86-64 natively CI-tested in a virtual machine of each, running the Linux targets' System V ELF assembly; AArch64 build-verified), Tier 2 64-bit RISC-V (`riscv64gc-unknown-linux-gnu` and bare-metal `riscv64gc-unknown-none-elf`), and Tier 2 Arm Cortex-M (`thumbv8m.main-none-eabi` and `thumbv8m.main-none-eabihf`: Thumb-2 scalar by default for Cortex-M33 and up, plus 4-lane Helium MVE when built with `-C target-cpu=cortex-m55`, `cortex-m85`, `cortex-m52`, or `+mve`; firmware targeting Helium MVE must enable `SCB->CPACR` CP10/CP11 before calling `initialize()`). Tier 2 targets meet the same formal-proof, cross-check, and CI-test correctness bar as Tier 1, with best-effort speed and no physical-board timing claims (silicon errata and board-specific quirks rely on community hardware reports). Builds use the latest stable Rust; `blake3-servil` runs on the OS-backed targets (Linux GNU/musl, macOS, Tier 1 Windows x86-64, Tier 2 Windows AArch64, and Tier 2 FreeBSD/OpenBSD/NetBSD); [official BLAKE3](https://github.com/BLAKE3-team/BLAKE3) serves other platforms and portable Rust.

## About BLAKE3

BLAKE3 is a cryptographic hash function: fast, secure, and parallel, serving as a hash,
MAC, KDF and XOF. It was designed by Jack O'Connor, Samuel Neves, Jean-Philippe Aumasson
and Zooko; the [paper](https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf)
gives the design and [C2SP](https://c2sp.org/BLAKE3) the specification. It is not a
password hash; for passwords, use [Argon2](https://github.com/P-H-C/phc-winner-argon2).

Other implementations: [official BLAKE3](https://github.com/BLAKE3-team/BLAKE3) in Rust
and C, and its [reference implementation](https://github.com/BLAKE3-team/BLAKE3/blob/master/reference_impl/reference_impl.rs),
the clearest place to see how BLAKE3 works.

## What comes from official BLAKE3

BLAKE3-Servil builds on official BLAKE3 1.8.7. On
x86-64, compression runs Samuel Neves' SSE4.1, AVX2 and AVX-512 assembly, renamed and
with one fix, except where BLAKE3-Servil's own kernels below take over; the speed of a single
message there is his, except on AMD Zen 5 and later. The API (`Hasher`, `update`,
`finalize`, `finalize_xof`, `OutputReader`, `Hash`, key derivation) and the crate's architecture are
Jack O'Connor's, kept and rebuilt around. `b3sum`'s command line and checkfiles and the test
vectors are the BLAKE3 team's. BLAKE3-Servil adds the
64-bit Arm kernels (NEON with integer lanes, and SME2), the 64-bit RISC-V scalar and vector kernels,
the Arm Cortex-M Thumb-2 scalar and 4-lane Helium MVE kernels,
the x86-64 kernels for whole chunks with a partial one, for the chunk root, for 32-lane
AVX-512 packed batches, for counter tweaks and Merkle paths, and on AMD Zen 5
and later for 32 chunks or 16 parent nodes at once, the thread pool, the batch calls, the
Pipeline, the tree API, the proofs, and the tests of the tests.

## Thanks to our contributors

Thank you to the external contributors who sent fixes, caught proof-tooling bugs, or reviewed designs and implementations on BLAKE3-Servil (in addition to the official BLAKE3 authors credited above):

- [@kobizk](https://github.com/kobizk) — `clocks` polling fix (`70ddb676`) and Apple Silicon Metal CPU/GPU hashing ([#170](https://github.com/servil-software-factory/BLAKE3/pull/170)).
- [@lcp2077](https://github.com/lcp2077) — independent Rust review and `ZAPITRA` audit against the streaming `Pipeline` API ([#356](https://github.com/servil-software-factory/BLAKE3/issues/356)).
- [@nazar-pc](https://github.com/nazar-pc) — RISC-V proof-tooling bug reports ([#633](https://github.com/servil-software-factory/BLAKE3/issues/633), [#634](https://github.com/servil-software-factory/BLAKE3/issues/634)) and `no_std`, Zve64x, workspace, and portable-fallback reviews ([#595](https://github.com/servil-software-factory/BLAKE3/issues/595), [#661](https://github.com/servil-software-factory/BLAKE3/issues/661), [#662](https://github.com/servil-software-factory/BLAKE3/issues/662)).

## Contributing and licenses

[CONTRIBUTING.md](CONTRIBUTING.md) says how to work on this repository.

Copyright (c) the BLAKE3-Servil contributors. You may use BLAKE3-Servil under the terms of any of these
four Free and Open Source Software licences, at your choice:

* MIT license ([LICENSE-MIT](LICENSE-MIT))
* Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
* Transitive Grace Period Public Licence 1.0 ([LICENSE-TGPPL](LICENSE-TGPPL)):
  *Licensed under the Transitive Grace Period Public Licence version 1.0*
* Bootstrap Open Source Licence v1.0 ([LICENSE-BOSL.txt](LICENSE-BOSL.txt)):
  *Licensed under the Bootstrap Open Source Licence version 1.0*

BLAKE3-Servil began as a fork of [BLAKE3](https://github.com/BLAKE3-team/BLAKE3), whose authors
released it into the public domain under CC0 1.0; their code is used here on those terms.

## Thanks and Acknowledgments

* The [BLAKE3 team](https://github.com/BLAKE3-team/BLAKE3) (Jack O'Connor, Jean-Philippe Aumasson,
  Samuel Neves, and Zooko Wilcox-O'Hearn) for designing BLAKE3 and releasing the upstream reference
  and assembly implementations into the public domain under CC0 1.0.
* [Commonware](https://github.com/commonwarexyz/monorepo) (`commonware-cryptography-blake3`), whose
  short-input and wide-XOF engineering motivated our zero-stack x86-64 32 B / 64 B one-shot kernels
  (`blake3_servil_{sse41,avx2,avx512}_{chunk_root,root32}` — unrolled 3-operand VEX/EVEX on AVX2/AVX-512
  and compact rolled SSE4.1), unrolled AArch64 single-block leaf kernels (`blake3_servil_hybrid_{b1,b1_32}`),
  and 32-lane AVX-512 XOF kernel (`blake3_servil_xof_many32_avx512`).
