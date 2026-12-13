#[path = "build/asm.rs"]
mod asm;
#[path = "build/stage.rs"]
mod stage;
#[path = "build/target.rs"]
mod target;

use std::env;
use std::path::PathBuf;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("cargo::rustc-check-cfg=cfg(blake3_cortex_m_mve)");
    println!("cargo::rerun-if-env-changed=CARGO_ENCODED_RUSTFLAGS");
    for f in ["build.rs", "build/asm.rs", "build/stage.rs", "build/target.rs"] {
        println!("cargo::rerun-if-changed={f}");
    }

    let info = target::validate_target();
    let out_dir = PathBuf::from(env::var("OUT_DIR")?);
    stage::stage_kernels(&out_dir, &info)?;
    Ok(())
}
