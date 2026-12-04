// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Writes the seed corpus, fuzz/corpus/hypercalls/, from the seeds that `hv_fuzz` lists:
//! `cargo run --manifest-path fuzz/Cargo.toml --no-default-features --example seeds`.

use std::fs;
use std::io;
use std::path::Path;

fn main() -> io::Result<()> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/hypercalls");
    fs::create_dir_all(&dir)?;
    for (name, input) in hv_fuzz::partitions::seeds() {
        fs::write(dir.join(name), input.to_bytes())?;
    }
    Ok(())
}
