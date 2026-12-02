// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Links the `x86_64-unknown-none` build as a static executable at 1 MiB (`pvh.ld`).

use std::env;

fn main() {
    if env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "none") {
        let dir = env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
        println!("cargo::rustc-link-arg-bins=--no-pie");
        println!("cargo::rustc-link-arg-bins=-T{dir}/pvh.ld");
    }
    println!("cargo::rerun-if-changed=pvh.ld");
}
