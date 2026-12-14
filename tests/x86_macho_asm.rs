#[path = "../build/asm.rs"]
mod build_asm;

/// Every x86-64 assembly kernel builds cleanly for Tier 2 Intel macOS
/// (`x86_64-apple-darwin`) via Mach-O `core::arch::global_asm!` preprocessing
/// without a C compiler:
/// 1. ELF-only `.type`, `.size`, `.hidden`, `.section .rodata`, and
///    `.section .text` directives are stripped or rewritten to Mach-O equivalents
///    (`.private_extern`, `.section __TEXT,__const`, `.text`).
/// 2. Every exported `blake3_servil_*` symbol carries exactly one Mach-O leading
///    `_` (`_blake3_servil_*`), with zero bare aliases and zero double `__`.
/// 3. `.alt_entry` is emitted only for inner alternate entries inside an active
///    `.cfi_startproc`..`.cfi_endproc` frame (`_blake3_servil_avx512_p32`),
///    leaving standalone CFI kernels as independent Mach-O atoms.
/// 4. No `brk` or `ud2` sentinel is emitted into `.static_data` or
///    `__TEXT,__const`, while AArch64 Mach-O retains its `.alt_entry` + `brk #0`
///    atom-gluing sentinel for `*_end` prefetch bounds.
#[test]
fn test_x86_macho_asm_preprocessing_and_symbol_invariants() {
    use build_asm::{ObjFmt, preprocess_asm};
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let x86_files = [
        ("c/blake3_sse41_x86-64_unix.S", "sse41"),
        ("c/blake3_avx2_x86-64_unix.S", "avx2"),
        ("c/blake3_partial_x86-64_unix.S", "partial"),
        ("c/blake3_chunk_root_x86-64_unix.S", "chunk_root"),
        ("c/blake3_avx512_x86-64_unix.S", "avx512"),
        ("c/blake3_avx512_32.S", "avx512_32"),
        ("c/blake3_output16.S", "output16"),
        ("c/blake3_output8.S", "output8"),
        ("c/blake3_packed_x86-64_unix.S", "packed_x86"),
    ];
    let mut total_globals = 0usize;
    for (rel, tag) in x86_files {
        let src = std::fs::read_to_string(root.join(rel)).unwrap();
        let out = preprocess_asm(rel, &src, ObjFmt::MachO, true, tag);
        let mut in_data = false;
        let mut alt_entries: Vec<&str> = Vec::new();
        for (idx, line) in out.lines().enumerate() {
            let t = line.trim();
            assert!(!t.starts_with(".type "), "{rel}:{}: leftover ELF .type: {line}", idx + 1);
            assert!(!t.starts_with(".size "), "{rel}:{}: leftover ELF .size: {line}", idx + 1);
            assert!(!t.starts_with(".hidden "), "{rel}:{}: leftover ELF .hidden: {line}", idx + 1);
            assert_ne!(t, ".section .rodata", "{rel}:{}: leftover ELF .section .rodata", idx + 1);
            assert_ne!(t, ".section .text", "{rel}:{}: leftover ELF .section .text", idx + 1);
            assert!(!t.contains("brk #0"), "{rel}:{}: AArch64 brk #0 emitted in x86-64 Mach-O", idx + 1);
            if t == ".section __TEXT,__const" || t == ".static_data" {
                in_data = true;
            } else if t == ".text" {
                in_data = false;
            }
            if in_data {
                assert!(!t.starts_with("ud2") && !t.starts_with("brk"), "{rel}:{}: trap instruction emitted in data section: {line}", idx + 1);
            }
            if let Some(rest) = t.strip_prefix(".global ").or_else(|| t.strip_prefix(".globl ")) {
                let sym = rest.split_whitespace().next().unwrap();
                assert!(sym.starts_with("_blake3_servil_"), "{rel}:{}: Mach-O global lacks single leading _: {sym}", idx + 1);
                assert!(!sym.starts_with("__blake3_servil_"), "{rel}:{}: double underscore on Mach-O global: {sym}", idx + 1);
                total_globals += 1;
            }
            if let Some(rest) = t.strip_prefix(".private_extern ") {
                let sym = rest.split_whitespace().next().unwrap();
                assert!(sym.starts_with("_blake3_servil_"), "{rel}:{}: .private_extern lacks leading _: {sym}", idx + 1);
            }
            if let Some(rest) = t.strip_prefix(".alt_entry ") {
                alt_entries.push(rest.trim());
            }
        }
        if rel == "c/blake3_avx512_32.S" {
            assert_eq!(alt_entries, ["_blake3_servil_avx512_p32"], "only nested p32 should be .alt_entry in {rel}");
        } else {
            assert!(alt_entries.is_empty(), "standalone x86-64 kernels in {rel} must not emit .alt_entry: {alt_entries:?}");
        }
        assert_eq!(out.lines().last(), Some(".text"), "{rel}: preprocessed Mach-O asm must restore .text");
    }
    assert_eq!(total_globals, 65, "expected all 65 x86-64 Mach-O assembly entry points");

    // Controls: AArch64 Mach-O keeps `.alt_entry` atom gluing and `brk #0`
    // sentinel, ELF keeps `.section .text.blake3_servil_asm` + bare symbols,
    // and COFF keeps `.section .rdata,"dr"` + Win64 `.seh_proc` unwind frames.
    let arm_src = std::fs::read_to_string(root.join("c/blake3_neon_hybrid_aarch64.S")).unwrap();
    let arm_out = preprocess_asm("c/blake3_neon_hybrid_aarch64.S", &arm_src, ObjFmt::MachO, false, "neon");
    assert!(arm_out.contains(".alt_entry _blake3_servil_"), "AArch64 Mach-O must keep .alt_entry");
    assert!(arm_out.contains("brk #0"), "AArch64 Mach-O must keep trailing brk #0 sentinel");

    let k32_src = std::fs::read_to_string(root.join("c/blake3_avx512_32.S")).unwrap();
    let elf_out = preprocess_asm("c/blake3_avx512_32.S", &k32_src, ObjFmt::Elf, true, "avx512_32");
    assert!(elf_out.contains(".section .text.blake3_servil_asm"), "ELF must keep custom text section");
    assert!(elf_out.contains(".global blake3_servil_avx512_k32"), "ELF must keep bare symbol name");
    let coff_out = preprocess_asm("c/blake3_avx512_32.S", &k32_src, ObjFmt::Coff, true, "avx512_32");
    assert!(coff_out.contains(".section .rdata,\"dr\""), "COFF must rewrite .rodata");
    assert!(coff_out.contains(".seh_proc "), "COFF x86-64 must emit Win64 SEH unwind frames");
}
