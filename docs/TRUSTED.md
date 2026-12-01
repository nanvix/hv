# Trusted base

Everything that hv's verification assumes rather than proves is listed here. PLAN.md §6.3 and §6.4 define the
policy, and the [verification architecture](architecture/verification.md) shows where the boundary lies.

The inventory is empty: no trusted item has landed yet.

## Policy

- No `assume` or `admit` on `main`.
- Every `external_body` and `assume_specification` in the code has exactly one entry here, and so does every
  other trusted item: assembly, hardware models, the linker layout, and the components listed below.
- `cargo xtask trust-report` inventories the trusted items in the code. CI fails when an inventoried item has no
  entry here, or when an entry for a Rust item no longer matches the code.
- The trusted base doesn't grow without review. A PR that adds an entry, or widens what an entry trusts, lists the
  change under "Trusted base" in its description, and the owner approves it explicitly.
- A PR that verifies a trusted item, or removes it, deletes its entry in the same PR.

## Entry format

Each entry is one row in its category's table:

| Column | Contents |
|---|---|
| Item | What is trusted: for a Rust item, its path as the trust report prints it (`crate::module::item`); for anything else, a short name, such as "AP trampoline" |
| Location | The repository-relative file that defines it |
| Why it's trusted | Why it isn't proven, and what exactly is assumed about it |
| How it's validated | The tests, reviews, probes, or references that back the assumption |

Keep each cell to a sentence or two. A longer argument belongs in the item's own documentation, and the entry
points to it.

## Categories

The categories follow PLAN.md §6.3. The last one is proposed, pending the owner's review.

### Assembly entry, exit, and trampolines

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Instruction wrappers

Wrappers for the VMX, MSR, port I/O, control-register, and XSAVE instructions, specified with `external_body`.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### hvloader (the UEFI phase)

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Output-only console drivers

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Hardware models

The models in `hv-hwspec`, reviewed against the Intel manuals.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Linker layout

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Root-side software

`hvdrv`, `libhv`, `hvctl`, and OpenVMM: trusted by the children, not verified. Entries name components, not items.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Library specifications (proposed)

`assume_specification` entries for Rust `core` and `alloc` items, and external type specifications.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
