// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Links the probe as a static executable at 1 MiB with the Verus spike probe's linker script, whose
//! PVH entry it reuses.

use std::env;

fn main() {
    let dir = env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    let script = format!("{dir}/../verus-spike/probe/pvh.ld");
    println!("cargo::rustc-link-arg-bins=--no-pie");
    println!("cargo::rustc-link-arg-bins=-T{script}");
    println!("cargo::rerun-if-changed={script}");
}
