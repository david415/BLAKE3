# Delta Correctness Audit — `delta-01-core-api-tree-b`

**Release:** `v0.21.0`  
**Target:** `db6038ea73c1f6182558020337d558ac26c8bc08`  
**Method:** Static review of the supplied diff, without repository checkout, compilation, or test execution.

I can assess functional correctness, build compatibility, and test reliability, but not conduct vulnerability discovery or search for cryptographic weaknesses.

## Findings summary

| ID | Severity | Location | Finding |
|---|---|---|---|
| D01-01 | Low | `src/platform.rs:1352–1355` | New x86 feature-cache test assumes exclusive access to process-global initialization state |
| D01-02 | Low | `src/os.rs:34,46–47`; `src/platform.rs:1131–1140` | Centralized `sysctlbyname` declaration has a narrower target configuration than its caller |

## D01-01 — Process-global initialization state makes the new x86 test order-dependent

**Severity:** Low  
**Classification:** Test reliability / concurrency  
**Location:** `src/platform.rs:1352–1355`

### Primary-source evidence

```rust
super::seed_high_bits_for_test(0x0200);
assert_eq!(super::x86_features(), fresh);
assert_eq!((super::high_bits_for_test() >> 8) as u8, fresh);
assert!(!super::is_initialized(), "feature query must not set low platform byte");
```

Another test in the same module, at `src/platform.rs:1269–1270`, explicitly initializes the process:

```rust
fn test_a_recorded_platform_keeps_the_words_other_bits() {
    crate::initialize();
```

The underlying state is process-global, as shown at `src/platform.rs:184`:

```rust
static DETECTED: core::sync::atomic::AtomicU16 =
    core::sync::atomic::AtomicU16::new(0);
```

### Concrete trigger

On x86-64, run the unit tests concurrently without process isolation or external serialization:

1. `test_x86_features_cached_in_detected_high_byte` seeds the auxiliary cache.
2. Another test completes `crate::initialize()` before the new test reaches line 1355.
3. The new test observes an initialized platform.
4. Its `!super::is_initialized()` assertion fails, even though the feature query itself did not initialize the platform.

The atomic operations do not make the sequence of test operations exclusive.

### Regression

The newly introduced test depends on an uninitialized process-global state remaining unchanged across multiple operations. The test therefore cannot independently establish the property it claims to check under concurrent execution.

This is a test-suite reliability defect, not evidence of incorrect production dispatch. An existing test-harness isolation mechanism outside the supplied diff could prevent the trigger.

### Recommended fix

Run initialization-state tests in isolated subprocesses, or extract the cache manipulation into a helper operating on a test-local atomic instance.

Process isolation is preferable when testing actual startup behavior. Merely serializing this individual test is insufficient unless every other test accessing the same global initialization state participates in that serialization.

---

## D01-02 — Apple FFI configuration mismatch after declaration centralization

**Severity:** Low  
**Classification:** Cross-platform compilation  
**Location:** `src/os.rs:34,46–47`; `src/platform.rs:1131–1140`

### Primary-source evidence

The new enclosing FFI block at `src/os.rs:34` is restricted to:

```rust
#[cfg(any(target_os = "linux", target_os = "macos"))]
```

Within that block, `src/os.rs:46–47` declares:

```rust
#[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
pub(crate) fn sysctlbyname(
```

However, the caller at `src/platform.rs:1131–1132` retains the broader configuration:

```rust
#[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
fn sme2_reported() -> bool {
```

The replacement call at `src/platform.rs:1140` is:

```rust
unsafe { crate::os::sysctlbyname(c"hw.optional.arm.FEAT_SME2".as_ptr(), (&raw mut value).cast::<c_void>(), &raw mut size, core::ptr::null_mut(), 0) };
```

Previously, the FFI declaration was nested directly inside `sme2_reported`, inheriting its target configuration.

### Concrete trigger

Compile the affected modules for an Apple AArch64 target whose operating system is not macOS, for example `aarch64-apple-ios`.

| Configuration predicate | Result |
|---|---|
| `target_arch = "aarch64"` | True |
| `target_vendor = "apple"` | True |
| `target_os = "macos"` | False |
| `target_os = "linux"` | False |

Consequently:

- `sme2_reported()` is enabled.
- The enclosing FFI block containing `sysctlbyname` is disabled.
- The caller references a declaration unavailable under that configuration.

### Regression

The declaration centralization introduces a source-level configuration mismatch that was absent when the declaration was local to the caller.

The supplied partition establishes the mismatch, but does not establish whether non-macOS Apple targets are officially supported or already rejected elsewhere in the crate. Accordingly, this is not a confirmed regression for an officially supported target.

### Recommended fix

Ensure the declaration and every caller have identical effective target predicates.

If only macOS is supported, narrow the caller accordingly:

```rust
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn sme2_reported() -> bool {
    // ...
}
```

If other Apple operating systems are supported, place `sysctlbyname` in a separate FFI block governed by the appropriate Apple-wide configuration.

---

## Disposition

**One test-reliability defect and one target-configuration mismatch identified.** The latter's release impact depends on the crate's supported-target matrix.

Neither finding establishes incorrect digest output. Verification of cryptographic weaknesses and security vulnerabilities is outside the scope of this review. No builds or tests were executed, and no conclusions are drawn about changes outside the supplied partition.