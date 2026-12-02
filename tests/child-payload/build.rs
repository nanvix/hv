// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Links the payload with its linker script (`child-payload.ld`).

use std::env;

fn main() {
    let dir = env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    println!("cargo::rustc-link-arg-bins=-T{dir}/child-payload.ld");
    println!("cargo::rerun-if-changed=child-payload.ld");
}
