# Pre-Registration: v0.21.0 Security & Correctness Audit

Committed and published **before** running any audit model so the target commit, model choices, prompt template, and exact assembled context are immutable and byte-reproducible.

## Target & Pre-Registration Artifacts
- **Repository:** https://github.com/servil-software-factory/BLAKE3
- **Release:** `v0.21.0`
- **Base ref:** [`v0.20.0+blake3-fe0acd928abee9e8997d74321e5a7ed944fb6a87e2ded43b677803d089d38ac1`](https://github.com/servil-software-factory/BLAKE3/releases/tag/v0.20.0%2Bblake3-fe0acd928abee9e8997d74321e5a7ed944fb6a87e2ded43b677803d089d38ac1)
- **Candidate commit:** [`db6038ea73c1f6182558020337d558ac26c8bc08`](https://github.com/servil-software-factory/BLAKE3/tree/db6038ea73c1f6182558020337d558ac26c8bc08)
- **Canonical `git-bolt` BLAKE3 ID:** `b3:g8kz7srtc3qa7stw1kvd0kmm7c750ga8n0j7e4g8x7whwjmvtar1`
- **Machine-readable manifest:** [`manifest.json`](manifest.json)
- **Locked prompt digests:** [`prompts.json`](prompts.json)

## Pre-Registered Models & Parameters
| Model ID | Max Tokens | Reasoning Budget / Effort | Reserved Output | Temperature |
|---|---:|---|---:|---|
| `openai/gpt-6.3-astra` | `128,000` | `effort=high` | `32,000` | `0.2` |
| `anthropic/claude-fable-5.2` | `128,000` | `max_tokens=64,000` | `32,000` | `0.2` |

## Deterministic Prompt Partitions
| Partition | Mode | Template | Bytes | SHA-256 | BLAKE3 |
|---|---|---|---:|---|---|
| `cr-01-core-entry` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 101874 | `b7573888b282dc48516f7e21df2b8e5735c35cbd4358868bcea588e5c2982df4` | `b3b92006793c85f6ae2ba6d237ab0ba6c17abb8518d069b02481a336ac93ada8` |
| `cr-02-block-selftest` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 97646 | `b71676ed67b465cd1f8d6bcaa4182a3f04d0c583b0e53336ecd81e2f257d0c9e` | `fa65f708223266962cad5c6e85c70f0aa14c1e8ff4a2a1b736263d6eedbd3d40` |
| `cr-03-hasher-tree` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 90793 | `d65e23799338571645d80e432d0dd2d19f90f5f7de4b5e0a475a9aa824953933` | `3b475a0657e80c87508c43d7e9b73cd7014a58c94859e3c145cafd3dc5641f41` |
| `cr-04-platform-trace-pair` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 98982 | `e235c9dc808087403a548cd28fbe1e4b588a08999f80229b9cc607dd459aec7f` | `6abae20357f3747535b00ca98c244bae3a6f7738586e496749f465728763b398` |
| `cr-05-incremental` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 94272 | `16290786838ebc8c92c6c8358b0199c38bc1800b3f98991dabe8f90c119818c8` | `18ed57427e8e7218f84b61f9ec0ee4c118da184fd556e30b0be1738c8bf24256` |
| `cr-06-throughput` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 109235 | `cc8f63796d2e05562b99e497629a5315f085c2f7f1c169af845c178b0fa553c4` | `632a44ee440107b05967701c36a02eaf8372409b1b5eeae074e57f5f8834a215` |
| `cr-07-many` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 101608 | `bcf354a603bd4f76299dd348e3b1d0aa34a71dc86a9b98487a0cb768bec7e87f` | `63a77fa62e5f6365b92deff0acb682175e315aa058c9cc91345794e4584f3cf9` |
| `cr-08-each` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 140975 | `066b640c413551a559cf31e3d84e78c375e1384b4dec0962bcbaacfa35d865e5` | `9e8a2e15f52d278dc848663d1e100e8503309bf701ff9d03a71ff45d1579c11e` |
| `cr-09-ffi-x86-a` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 24687 | `01d10a5f857562efc21f8931e5cbfd6ca6522fa68ec8eaf1e5331e4d035f7ce4` | `8781271cb785a89d93e8d885820fc738e3be926c16ecc7918b75c7de3bbe9743` |
| `cr-09-ffi-x86-b` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 100004 | `b80078e547721f7a59e2d601b58bb0ef83166c21f3a0cca0e56ff0fa048dbbbb` | `937dd096da4d7ac85e3e0c6b88c0cd12a97eb9f8c27ac386cea2d210298dd7ea` |
| `cr-10-ffi-neon-hybrid` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 100717 | `bc827f1fce49838c0cab1bfeab0c374935e1cc41c3f891f24a8a7f460513fdda` | `694dcfa4dbe5835b3de75198d9a57f71e283d1f53d59d213a651de147e1d4034` |
| `cr-11-ffi-sme2-arm-out` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 105191 | `b94251f406c2780ffdf859a6841f98dd70642a513ca977d7b7f27193c93e36b4` | `e105463c21fb03cec774373db4a448725d5915af7c6fe6fb85e55b8ca8aecbaf` |
| `cr-12-ffi-tweak` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 90513 | `c200a3830cdd582d95ff4344bc28ddd04f87a56f7aa7c60f0a0636d60a4b386d` | `74033f3d0807d44d86b20edd42af657b7f579b52a9f7817ced28c84bad7cd0ea` |
| `cr-13-ffi-packed` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 76042 | `7fdcc503e44d526049209b350fee30e12dcee10210572b3960515847b4f2c3c4` | `672800efbf4714308da36e0a957049a84a6665c25e08dcbb765b96970ebe4d02` |
| `cr-14-ffi-tier2` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 50557 | `1cc9b20fd3c8b1af9b446928c388cef58d364b16de1af9368e9c57c2028a35b9` | `85c2bb2e253e2c79b35e6c59b1d75c082350b7c81ff6281548fca446f60aa523` |
| `cr-15-threads-api-io` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 92184 | `a3bb5d94d1574be4cef9ed8001951dd1455e5ed244eceb5a7a6eafcf0b4ef770` | `d5ff89c492167f7a24aa6f219281f40828f07348da5bff558acfe16b84e590cc` |
| `cr-16-threads-sync` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 50618 | `832203f278ef501165d869b1131869017ed61b0e9cf8c4a521bc59f0044dffc7` | `6a3df6161cf1f0f6e61d6993dd5f63f7ccc7c4c99c5e643a680aa44bff8931c1` |
| `cr-17-threads-pipeline` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 138057 | `7ff7fc0f7105fd86ff8a3eb9dd643c765364eef9c0395c914c431f9b2dac8e86` | `591a90c9bf46d900521f502e5e43ad85177731d567b6c3ac71437fc5e8760974` |
| `cr-18-threads-lanes` | `git-files` | [`clean-room-template.txt`](clean-room-template.txt) | 292890 | `27a2d60c36cb4f9dfa918245daca332ae7e719eb9f02c213fc478b942f9569ab` | `5927f6aff5c56ed2ccf5e3e3ec9d9cdf00d6e8d07c706bfe24f6eb685942fcf6` |
| `delta-01-core-api-tree-a-1` | `git-diff` | [`delta-template.txt`](delta-template.txt) | 62040 | `26ddaece6b3d1718fc3809bbadf4fcdaeeca105263f59dce749d54fc0885da95` | `cca60159c24efcb02400cd15d0d34b0467f88c89a18b0c7a1481e3a4ada1bd80` |
| `delta-01-core-api-tree-a-2` | `git-diff` | [`delta-template.txt`](delta-template.txt) | 87734 | `43e45211333ac44a552066d91bfc613e729b41fa39233e84a5cbfe349453a4d1` | `73e6b955ae7b1ef1264cddc182fa352c63092ca25635943855e59e24b5818663` |
| `delta-01-core-api-tree-b` | `git-diff` | [`delta-template.txt`](delta-template.txt) | 39750 | `ebe509003c81f7dcd185260111ddc7753dc19b22522d91b1ec5bd17de77fd4cd` | `8598b09a933a81a8bc4c73bb18a1876f47b385568959cdcfc1882f7d81d4e2c0` |
| `delta-02-ffi-kernels` | `git-diff` | [`delta-template.txt`](delta-template.txt) | 109542 | `d5382cde00ccd2ac9a3a443663c9324b743c5c1eee1951663f5f962f1240ba1a` | `637260095fffa0c90f58fa16b40107fd6694c3c58945e08c9dc76b98d9d325ba` |
| `delta-03-ffi-tweak` | `git-diff` | [`delta-template.txt`](delta-template.txt) | 91073 | `dccdde0cbab02bcaf3516c7d320f731a9a40d8beac070da090fce711b668c8f4` | `41cdf765347729c106a27e5803780e3af375e2b2d6d5a36a92aee376c1127654` |
| `delta-04-ffi-packed` | `git-diff` | [`delta-template.txt`](delta-template.txt) | 174498 | `519ea77ba3ebd78e59499022af29d7ba630a4de2e13dfb2bc1e7d715670f498a` | `99f190b70689e489a16b8436a9b7a62b25f3d15cd0f0bb1e1e48804ba92ca210` |
| `delta-05-threads-sync-io` | `git-diff` | [`delta-template.txt`](delta-template.txt) | 75677 | `07493dd0ae289e151e59ad8a2492eb7e61329fd7d844d7ea93b250fe9b6ebb63` | `9d7e65a3dbef6781a7812068c5ee3bcb2937c23b6cc6b6ed73eee78099264fa5` |
| `delta-06-threads-pipeline` | `git-diff` | [`delta-template.txt`](delta-template.txt) | 221371 | `8e7c8d162b613b562138a8a69f951d679133d7434eea60e0920d48db544b31fa` | `1193655abef0c32fe875ecd1b7ebef12a2381cc74c73dd65a8ac42e3844a5017` |

## Exact Context Files per Partition
- **`cr-01-core-entry`** (`git-files`):
  - [`Cargo.toml`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/Cargo.toml)
  - [`build.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/build.rs)
  - [`version/build.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/version/build.rs)
  - [`version/src/lib.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/version/src/lib.rs)
  - [`src/asm.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/asm.rs)
  - [`src/convenience.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/convenience.rs)
  - [`src/ct.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ct.rs)
  - [`src/os.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/os.rs)
  - [`src/stack_vec.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/stack_vec.rs)
  - [`src/lib.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/lib.rs)
- **`cr-02-block-selftest`** (`git-files`):
  - [`src/block.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/block.rs)
  - [`src/self_test.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/self_test.rs)
- **`cr-03-hasher-tree`** (`git-files`):
  - [`src/hasher.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/hasher.rs)
  - [`src/tree.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/tree.rs)
- **`cr-04-platform-trace-pair`** (`git-files`):
  - [`src/platform.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/platform.rs)
  - [`src/trace.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/trace.rs)
  - [`src/pair.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/pair.rs)
  - [`src/output_common.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/output_common.rs)
- **`cr-05-incremental`** (`git-files`):
  - [`src/incremental.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/incremental.rs)
- **`cr-06-throughput`** (`git-files`):
  - [`src/throughput.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/throughput.rs)
- **`cr-07-many`** (`git-files`):
  - [`src/many.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/many.rs)
- **`cr-08-each`** (`git-files`):
  - [`src/each.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/each.rs)
- **`cr-09-ffi-x86-a`** (`git-files`):
  - [`src/ffi_sse41.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_sse41.rs)
  - [`src/ffi_avx2.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_avx2.rs)
  - [`src/ffi_avx512.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_avx512.rs)
- **`cr-09-ffi-x86-b`** (`git-files`):
  - [`src/ffi_avx512_32.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_avx512_32.rs)
  - [`src/ffi_chunk_root.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_chunk_root.rs)
  - [`src/ffi_partial.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_partial.rs)
  - [`src/ffi_output.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_output.rs)
- **`cr-10-ffi-neon-hybrid`** (`git-files`):
  - [`src/ffi_neon_hybrid.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_neon_hybrid.rs)
- **`cr-11-ffi-sme2-arm-out`** (`git-files`):
  - [`src/ffi_sme2.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_sme2.rs)
  - [`src/ffi_output_aarch64.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_output_aarch64.rs)
- **`cr-12-ffi-tweak`** (`git-files`):
  - [`src/ffi_tweak.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_tweak.rs)
- **`cr-13-ffi-packed`** (`git-files`):
  - [`src/ffi_packed.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_packed.rs)
- **`cr-14-ffi-tier2`** (`git-files`):
  - [`src/ffi_cortex_m.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_cortex_m.rs)
  - [`src/ffi_riscv.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_riscv.rs)
  - [`src/ffi_scalar_tier2.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_scalar_tier2.rs)
- **`cr-15-threads-api-io`** (`git-files`):
  - [`threads/Cargo.toml`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/Cargo.toml)
  - [`threads/src/lib.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/lib.rs)
  - [`threads/src/block.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/block.rs)
  - [`threads/src/wrappers.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/wrappers.rs)
  - [`threads/src/io.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/io.rs)
  - [`threads/src/aligned.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/aligned.rs)
- **`cr-16-threads-sync`** (`git-files`):
  - [`threads/src/park.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/park.rs)
  - [`threads/src/finish.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/finish.rs)
  - [`threads/src/waker.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/waker.rs)
  - [`threads/src/action_ring.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/action_ring.rs)
  - [`threads/src/pipeline_wire.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/pipeline_wire.rs)
- **`cr-17-threads-pipeline`** (`git-files`):
  - [`threads/src/pipeline.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/pipeline.rs)
- **`cr-18-threads-lanes`** (`git-files`):
  - [`threads/src/lanes.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/lanes.rs)
- **`delta-01-core-api-tree-a-1`** (`git-diff`):
  - [`Cargo.toml`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/Cargo.toml)
  - [`build.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/build.rs)
  - [`version/`](https://github.com/servil-software-factory/BLAKE3/tree/db6038ea73c1f6182558020337d558ac26c8bc08/version)
  - [`src/lib.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/lib.rs)
  - [`src/block.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/block.rs)
- **`delta-01-core-api-tree-a-2`** (`git-diff`):
  - [`src/throughput.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/throughput.rs)
  - [`src/each.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/each.rs)
  - [`src/many.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/many.rs)
  - [`src/incremental.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/incremental.rs)
  - [`src/convenience.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/convenience.rs)
- **`delta-01-core-api-tree-b`** (`git-diff`):
  - [`src/hasher.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/hasher.rs)
  - [`src/tree.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/tree.rs)
  - [`src/platform.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/platform.rs)
  - [`src/self_test.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/self_test.rs)
  - [`src/os.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/os.rs)
  - [`src/ct.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ct.rs)
  - [`src/pair.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/pair.rs)
  - [`src/output_common.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/output_common.rs)
  - [`src/stack_vec.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/stack_vec.rs)
  - [`src/trace.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/trace.rs)
  - [`src/asm.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/asm.rs)
- **`delta-02-ffi-kernels`** (`git-diff`):
  - [`src/ffi_neon_hybrid.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_neon_hybrid.rs)
  - [`src/ffi_chunk_root.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_chunk_root.rs)
  - [`src/ffi_output.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_output.rs)
  - [`src/ffi_output_aarch64.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_output_aarch64.rs)
  - [`src/ffi_partial.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_partial.rs)
  - [`src/ffi_cortex_m.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_cortex_m.rs)
  - [`src/ffi_avx512_32.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_avx512_32.rs)
  - [`src/ffi_avx512.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_avx512.rs)
  - [`src/ffi_avx2.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_avx2.rs)
  - [`src/ffi_sse41.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_sse41.rs)
  - [`src/ffi_sme2.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_sme2.rs)
  - [`src/ffi_riscv.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_riscv.rs)
  - [`src/ffi_scalar_tier2.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_scalar_tier2.rs)
- **`delta-03-ffi-tweak`** (`git-diff`):
  - [`src/ffi_tweak.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_tweak.rs)
- **`delta-04-ffi-packed`** (`git-diff`):
  - [`src/ffi_packed.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/src/ffi_packed.rs)
- **`delta-05-threads-sync-io`** (`git-diff`):
  - [`threads/Cargo.toml`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/Cargo.toml)
  - [`threads/src/lib.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/lib.rs)
  - [`threads/src/block.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/block.rs)
  - [`threads/src/io.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/io.rs)
  - [`threads/src/wrappers.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/wrappers.rs)
  - [`threads/src/finish.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/finish.rs)
  - [`threads/src/park.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/park.rs)
  - [`threads/src/waker.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/waker.rs)
  - [`threads/src/lanes.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/lanes.rs)
  - [`threads/src/action_ring.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/action_ring.rs)
  - [`threads/src/aligned.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/aligned.rs)
  - [`threads/src/pipeline_wire.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/pipeline_wire.rs)
- **`delta-06-threads-pipeline`** (`git-diff`):
  - [`threads/src/pipeline.rs`](https://github.com/servil-software-factory/BLAKE3/blob/db6038ea73c1f6182558020337d558ac26c8bc08/threads/src/pipeline.rs)

## Prompt Template(s) Verbatim
### [`clean-room-template.txt`](clean-room-template.txt)
```text
You are conducting an independent **Clean-Room Security, Memory-Safety, Concurrency, and Cryptographic-Conformance Audit** of `BLAKE3-Servil` (`{{REPOSITORY}}`) for release `{{RELEASE}}`, partition `{{PARTITION_NAME}}`.

Every file below is provided **100% verbatim** at commit `{{CANDIDATE_COMMIT}}` (`{{CANDIDATE_BOLT_ID}}`) with zero lines trimmed.

### Focus strictly on concrete, exploitable or correctness-breaking defects:
1. **Cryptographic & BLAKE3 specification conformance:** domain flags (`CHUNK_START`, `CHUNK_END`, `PARENT`, `ROOT`, `KEYED_HASH`, `DERIVE_KEY_CONTEXT`, `DERIVE_KEY_MATERIAL`), 64-bit counter wraparound / 32-bit low-word carry boundaries, empty/partial/exact-64/1024-byte chunk boundaries, XOF seeking/offsets, Merkle tree CV pairing, and `Compressor` single-block counter-tweak semantics.
2. **Key-independence / timing side-channel contract:** no branching, grouping, cache indexing, or SIMD lane selection depending on secret key values or key equality.
3. **Memory safety, FFI & UB:** `unsafe` pointer provenance, empty-slice / dangling pointers, alignment, guard-page over-reads/over-writes, lifetime / aliasing of `UnsafeCell` / `Blocks<'a>` / `Batch<'a>` / `Part<'a>` / `Pipeline` / `MemberGroup` / `Room` / `Lent`, `Send`/`Sync`, and panic/unwind safety.
4. **Concurrency, halting & OS/runtime boundaries:** data races, `Acquire`/`Release`/`SeqCst` memory ordering, `fork()` safety, TLS teardown safety, futex/condvar/waker lost wakeups or livelocks, `initialize()` / `initialize_multithreaded()` enforcement, `no_std` / bare-metal symbol leaks, and cross-platform ISA dispatch (x86-64 AVX-512/AVX2/SSE4.1, AArch64 NEON/SHA-3/SME2, Windows MSVC/GNU, RISC-V, Cortex-M).

### Output format
For every finding, state:
- **Severity:** Critical / High / Medium / Low
- **Location:** exact `file:line` and symbol name
- **Concrete failure scenario / exploit / wrong-digest trigger:** exact inputs, interleaving, or target condition
- **Primary-source evidence:** exact quoted lines from the files below
- **Recommended fix**

Do NOT report style nits, theoretical concerns contradicted by the surrounding code, or speculative issues without concrete code evidence. If a partition has zero concrete defects, state **No confirmed defects in this partition** and briefly summarize the invariants verified.

---

{{CONTEXT}}
```

### [`delta-template.txt`](delta-template.txt)
```text
You are conducting an independent **Delta Security & Correctness Audit** of all changes in `BLAKE3-Servil` (`{{REPOSITORY}}`) for release `{{RELEASE}}`, partition `{{PARTITION_NAME}}`, from `{{BASE_REF}}` to `{{CANDIDATE_COMMIT}}` (`{{CANDIDATE_BOLT_ID}}`).

The diff below is generated deterministically with `git diff --no-ext-diff`. Focus strictly on concrete regressions, subtle bugs, UB/memory-safety errors, concurrency/ordering hazards, domain-flag/counter/boundary bugs, key-dependence regressions, or cross-platform/ABI/initialization defects introduced in this release delta.

For every finding, cite exact `file:line`, exact concrete trigger, primary-source quote, severity (`Critical`/`High`/`Medium`/`Low`), and recommended fix. If none, state **No confirmed defects in this delta partition**.

---

{{CONTEXT}}
```

## Reproduce Exact Prompts
Using [`servil-software-factory/.github/tools/audit_run.py`](https://github.com/servil-software-factory/.github/blob/main/tools/audit_run.py):
```sh
python3 audit_run.py build --manifest audits/v0.21.0/manifest.json --repo . --out-dir audits/v0.21.0
```

## Disposition Rules (Stated Upfront)
- Every finding is verified at primary source and classified `FIXED`, `REFUTED-AT-SOURCE`, or `ACCEPTED-LIMIT`.
- Explicit completion budgets (`max_tokens` + provider-verified reasoning controls) are enforced automatically (`256,000` + `reasoning.effort` for high-ceiling effort models like `google/*`; `128,000` + `reasoning.max_tokens <= 64,000` for `anthropic/*`; `128,000` + `reasoning.effort` for `openai/*`). If a run still finishes with `finish_reason=length` (or non-filter 0-byte text), a pre-registered 2-step recovery ladder steps reasoning down (`high -> medium -> low` or `64k -> 32k -> 16k`, raising `max_tokens` where provider headroom exists) while archiving and accounting for **all** attempts verbatim in `runs.json` and `REPORT.md`. `content_filter` outcomes are archived verbatim without wasteful identical retries.
- Complete unedited raw reports, wall-clock duration, token counts, and USD cost are published in `REPORT.md` after remediation of any serious issue affecting current users.
