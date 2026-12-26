//! Platform C-library FFI declarations centralized under one `link(name = "c")`
//! policy (handling static musl `-bundle`, glibc, and Apple `libSystem` in one
//! place rather than duplicating link attributes across modules).
//!
//! `self_test::ensure_slow`'s `getpid`/`usleep` stay nested inside
//! `self_test.rs` because `tools/verify/api/Initialize.lean` binds those exact
//! extracted paths.

#[cfg(any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "openbsd", target_os = "netbsd"))]
#[repr(C)]
pub(crate) struct PollFd {
    pub fd: i32,
    pub events: i16,
    pub revents: i16,
}

#[cfg(any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "openbsd", target_os = "netbsd"))]
pub(crate) const POLLOUT: i16 = 0x0004;

// `nfds_t`: `unsigned long` on Linux, `unsigned int` on macOS and the BSDs.
#[cfg(any(target_os = "macos", target_os = "freebsd", target_os = "openbsd", target_os = "netbsd"))]
pub(crate) type Nfds = core::ffi::c_uint;
#[cfg(target_os = "linux")]
pub(crate) type Nfds = core::ffi::c_ulong;

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub(crate) type PthreadKey = usize;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub(crate) type AtomicPthreadKey = core::sync::atomic::AtomicUsize;
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
pub(crate) type PthreadKey = u32;
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
pub(crate) type AtomicPthreadKey = core::sync::atomic::AtomicU32;

#[cfg(any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "openbsd", target_os = "netbsd"))]
#[cfg_attr(all(target_os = "linux", target_env = "musl", target_feature = "crt-static"), link(name = "c", kind = "static", modifiers = "-bundle"))]
#[cfg_attr(not(all(target_os = "linux", target_env = "musl", target_feature = "crt-static")), link(name = "c"))]
unsafe extern "C" {
    pub(crate) fn alarm(seconds: u32) -> u32;
    pub(crate) fn poll(fds: *mut PollFd, nfds: Nfds, timeout: i32) -> i32;
    pub(crate) fn write(fd: i32, buf: *const core::ffi::c_void, count: usize) -> isize;
    pub(crate) fn abort() -> !;

    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "riscv64")))]
    pub(crate) fn getauxval(kind: core::ffi::c_ulong) -> core::ffi::c_ulong;

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    pub(crate) fn sysctlbyname(
        name: *const core::ffi::c_char,
        oldp: *mut core::ffi::c_void,
        oldlenp: *mut usize,
        newp: *mut core::ffi::c_void,
        newlen: usize,
    ) -> core::ffi::c_int;

    #[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")))]
    pub(crate) fn mmap(
        addr: *mut core::ffi::c_void,
        len: usize,
        prot: core::ffi::c_int,
        flags: core::ffi::c_int,
        fd: core::ffi::c_int,
        offset: i64,
    ) -> *mut core::ffi::c_void;
    #[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")))]
    pub(crate) fn munmap(addr: *mut core::ffi::c_void, len: usize) -> core::ffi::c_int;
}

#[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")))]
#[cfg_attr(all(target_os = "linux", target_env = "musl", target_feature = "crt-static"), link(name = "c", kind = "static", modifiers = "-bundle"))]
#[cfg_attr(not(all(target_os = "linux", target_env = "musl", target_feature = "crt-static")), link(name = "c"))]
#[cfg_attr(all(target_os = "linux", target_env = "gnu"), link(name = "pthread"))]
unsafe extern "C" {
    pub(crate) fn pthread_key_create(key: *mut PthreadKey, destructor: Option<unsafe extern "C" fn(*mut core::ffi::c_void)>) -> core::ffi::c_int;
    pub(crate) fn pthread_getspecific(key: PthreadKey) -> *mut core::ffi::c_void;
    pub(crate) fn pthread_setspecific(key: PthreadKey, value: *const core::ffi::c_void) -> core::ffi::c_int;
}
