//! Kernel table and `OUT_DIR` staging for `core::arch::global_asm!` includes.

use crate::asm::preprocess_asm;
use crate::target::TargetInfo;
use std::fs;
use std::path::Path;

fn kernels_for_arch(arch: &str) -> &'static [(&'static str, &'static str)] {
    match arch {
        "x86_64" => &[
            ("c/blake3_sse41_x86-64_unix.S", "sse41"),
            ("c/blake3_avx2_x86-64_unix.S", "avx2"),
            ("c/blake3_partial_x86-64_unix.S", "partial"),
            ("c/blake3_chunk_root_x86-64_unix.S", "chunk_root"),
            ("c/blake3_avx512_x86-64_unix.S", "avx512"),
            ("c/blake3_avx512_32.S", "avx512_32"),
            ("c/blake3_output16.S", "output16"),
            ("c/blake3_output8.S", "output8"),
            ("c/blake3_packed_x86-64_unix.S", "packed_x86"),
        ],
        "aarch64" => &[
            ("c/blake3_neon_hybrid_aarch64.S", "neon"),
            ("c/blake3_packed_neon_aarch64.S", "packed_neon"),
            ("c/blake3_sme2_aarch64.S", "sme2"),
            ("c/blake3_packed_sme2_aarch64.S", "packed_sme2"),
            ("c/blake3_sme2_hybrid_aarch64.S", "sme2_hybrid"),
            ("c/blake3_output_neon_aarch64.S", "output_neon"),
            ("c/blake3_output_sme2_aarch64.S", "output_sme2"),
        ],
        "riscv64" => &[("c/blake3_scalar_riscv64.S", "scalar_riscv64"), ("c/blake3_rvv_riscv64.S", "rvv_riscv64")],
        "arm" => &[("c/blake3_scalar_thumbv8m.S", "scalar_thumbv8m")],
        _ => &[],
    }
}

fn stage_one(out_dir: &Path, src_rel: &str, tag: &str, info: &TargetInfo, asm_includes: &mut String) {
    let out_name = format!("blake3_{tag}.s");
    println!("cargo::rerun-if-changed={src_rel}");
    let src = fs::read_to_string(src_rel).unwrap_or_else(|e| panic!("failed to read {src_rel}: {e}"));
    let processed = preprocess_asm(src_rel, &src, info.fmt, info.is_x86_64, tag);
    fs::write(out_dir.join(&out_name), processed).unwrap_or_else(|e| panic!("failed to write {out_name}: {e}"));
    asm_includes.push_str(&format!("core::arch::global_asm!(include_str!(concat!(env!(\"OUT_DIR\"), \"/{out_name}\")), options(raw));\n"));
}

pub(crate) fn stage_kernels(out_dir: &Path, info: &TargetInfo) -> Result<(), Box<dyn std::error::Error>> {
    let mut asm_includes = String::new();
    for &(src, tag) in kernels_for_arch(&info.arch) {
        stage_one(out_dir, src, tag, info, &mut asm_includes);
    }
    if info.cortex_m_mve {
        println!("cargo::rustc-cfg=blake3_cortex_m_mve");
        stage_one(out_dir, "c/blake3_mve_thumbv8m.S", "mve_thumbv8m", info, &mut asm_includes);
    }
    fs::write(out_dir.join("asm_includes.rs"), asm_includes)?;
    Ok(())
}
