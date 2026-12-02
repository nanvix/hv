use super::entries;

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
        ]
    );
}
