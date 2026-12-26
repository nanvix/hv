// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Links the probe as a static executable at 1 MiB, with `link.ld`.

use std::env;

fn main() {
    let dir = env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    println!("cargo::rustc-link-arg-bins=--no-pie");
    println!("cargo::rustc-link-arg-bins=-T{dir}/link.ld");
    println!("cargo::rerun-if-changed=link.ld");
}
