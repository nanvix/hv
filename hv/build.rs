//! Links hv with its linker script.

fn main() {
    let directory = std::env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    println!("cargo::rustc-link-arg-bins=-T{directory}/linker.ld");
    println!("cargo::rerun-if-changed=linker.ld");
}
