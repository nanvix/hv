// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Writes the seed corpora, fuzz/corpus/hypercalls/, vmcall/, root/, root-exits/, hvctl-config/,
//! amdvi-ivrs/, and mov-decoder/, from the seeds that `hv_fuzz` lists: `cargo run --manifest-path
//! fuzz/Cargo.toml --no-default-features --example seeds`.

use std::fs;
use std::io;
use std::path::Path;

/// Writes each seed's bytes to fuzz/corpus/`target`/, under its name.
fn write(target: &str, seeds: impl IntoIterator<Item = (&'static str, Vec<u8>)>) -> io::Result<()> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("corpus")
        .join(target);
    fs::create_dir_all(&dir)?;
    for (name, bytes) in seeds {
        fs::write(dir.join(name), bytes)?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let hypercalls = hv_fuzz::partitions::seeds().into_iter();
    write(
        "hypercalls",
        hypercalls.map(|(name, input)| (name, input.to_bytes())),
    )?;
    let vmcall = hv_fuzz::vmcall::seeds().into_iter();
    write(
        "vmcall",
        vmcall.map(|(name, input)| (name, input.to_bytes())),
    )?;
    let root = hv_fuzz::root::seeds().into_iter();
    write("root", root.map(|(name, input)| (name, input.to_bytes())))?;
    let exits = hv_fuzz::root_exits::seeds().into_iter();
    write(
        "root-exits",
        exits.map(|(name, input)| (name, input.to_bytes())),
    )?;
    let hvctl = hv_fuzz::hvctl::seeds().into_iter();
    write(
        "hvctl-config",
        hvctl.map(|(name, input)| (name, input.to_bytes())),
    )?;
    write("amdvi-ivrs", hv_fuzz::amdvi_ivrs::seeds())?;
    write("mov-decoder", hv_fuzz::mov::seeds())
}
