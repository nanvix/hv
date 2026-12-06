// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Links the payload with child-payload's linker script (`tests/child-payload/child-payload.ld`):
//! hv-testvmm runs both the same way.

use std::env;

fn main() {
    let dir = env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    println!("cargo::rustc-link-arg-bins=-T{dir}/../child-payload/child-payload.ld");
    println!("cargo::rerun-if-changed=../child-payload/child-payload.ld");
}
