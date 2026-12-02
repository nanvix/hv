use std::path::Path;

use super::{entries, module};

const TRUSTED: &str = "\
# Trusted base

| Column | Contents |
|---|---|
| Item | What is trusted |
| Location | The file |

### Instruction wrappers

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_intrinsics::msr::rdmsr` | `crates/hv-intrinsics/src/msr.rs` | One instruction | Probes |

### Assembly

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| AP trampoline | `hv/src/trampoline.S` | Real-mode code | QEMU scenarios |

### Without outer pipes, with alignment and an escaped pipe

Item | Location | Why it's trusted | How it's validated
:---|---|---|---:
`hv_console::serial::write` | `crates/hv-console/src/serial.rs` | Port I/O \\| polling | Scenarios
";

#[test]
fn entries_come_from_tables_with_item_and_location_columns() {
    let entry = |item: &str, location: &str| (item.to_owned(), location.to_owned());
    assert_eq!(
        entries(TRUSTED),
        [
            entry(
                "hv_intrinsics::msr::rdmsr",
                "crates/hv-intrinsics/src/msr.rs"
            ),
            entry("AP trampoline", "hv/src/trampoline.S"),
            entry(
                "hv_console::serial::write",
                "crates/hv-console/src/serial.rs"
            ),
        ]
    );
}

#[test]
fn files_map_to_their_module_paths() {
    let path = |file: &str| module("hv-hwspec", Path::new(file)).join("::");
    assert_eq!(path("lib.rs"), "hv_hwspec");
    assert_eq!(path("main.rs"), "hv_hwspec");
    assert_eq!(path("paging.rs"), "hv_hwspec::paging");
    assert_eq!(path("paging/mod.rs"), "hv_hwspec::paging");
    assert_eq!(path("paging/spec.rs"), "hv_hwspec::paging::spec");
}
