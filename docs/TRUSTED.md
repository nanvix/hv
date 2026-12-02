# Trusted base

Everything that hv's verification assumes rather than proves is listed here. PLAN.md §6.3 and §6.4 define the
policy, and the [verification architecture](architecture/verification.md) shows where the boundary lies.

## Policy

- No `assume` or `admit` on `main`.
- Every `external_body`, `assume_specification`, `#[verifier::external]` item, and external type specification in
  the code has exactly one entry here, and so does every other trusted item: assembly, hardware models, the linker
  layout, and the components listed below.
- `cargo xtask trust-report` inventories the trusted items in the code. CI fails when an inventoried item has no
  entry here, or when an entry for a Rust item no longer matches the code. For a hardware-model entry, the check is
  that its module still exists.
- The trusted base doesn't grow without review. A PR that adds an entry, or widens what an entry trusts, lists the
  change under "Trusted base" in its description, and the owner approves it explicitly.
- A PR that verifies a trusted item, or removes it, deletes its entry in the same PR.

## Entry format

Each entry is one row in its category's table:

| Column | Contents |
|---|---|
| Item | What is trusted: for a Rust item, its path as the trust report prints it (`crate::module::item`); for a hardware model, its module path (for example `hv_hwspec::paging`); for anything else, a short name, such as "AP trampoline" |
| Location | The repository-relative file that defines it |
| Why it's trusted | Why it isn't proven, and what exactly is assumed about it |
| How it's validated | The tests, reviews, probes, or references that back the assumption |

Keep each cell to a sentence or two. A longer argument belongs in the item's own documentation, and the entry
points to it.

## Categories

The categories follow PLAN.md §6.3, plus one for library specifications. Each entry goes in the category of the code
it belongs to: for example, a `#[verifier::external]` routine of a console driver goes under the console drivers.

### Assembly entry, exit, and trampolines

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Instruction wrappers

Wrappers for the VMX, MSR, port I/O, control-register, and XSAVE instructions, and for the loads and stores through
which hv reaches its page tables, specified with `external_body`.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_paging::mem::direct::DirectMem::new` | `crates/hv-paging/src/mem/direct.rs` | An `unsafe fn`: its caller vouches that each frame the memory adopts is RAM that hv uses for nothing else meanwhile, mapped read-write at its address plus the offset. Assumes that the memory starts out holding no table | Review; host test `mem::tests::direct_mem_reaches_each_frame_at_its_offset`: a memory with an offset reaches each frame that it adopts at the frame's address plus the offset |
| `<hv_paging::mem::direct::DirectMem as TableMem>::read` | `crates/hv-paging/src/mem/direct.rs` | A volatile 8-byte load of an entry of a table that the memory holds, at the frame's address plus the offset: assumes that it returns the entry that the contents hold | Review; host test `mem::tests::direct_mem_reaches_each_frame_at_its_offset`: reads return what writes stored, in the first and the last entry of a frame, and an entry that nothing wrote reads as the buffer holds it |
| `<hv_paging::mem::direct::DirectMem as TableMem>::write` | `crates/hv-paging/src/mem/direct.rs` | A volatile 8-byte store of an entry, so that hardware walks see either the old entry or the new one: assumes that the frame then holds what the contents say | Review; host test `mem::tests::direct_mem_reaches_each_frame_at_its_offset`: a raw view of the buffer shows each stored entry at its frame's address plus the offset |
| `<hv_paging::mem::direct::DirectMem as TableMem>::adopt` | `crates/hv-paging/src/mem/direct.rs` | Takes a frame over without touching it: assumes only that it holds 512 entries, whatever they are (the page-table engine clears every table it adopts) | Review; host test `mem::tests::direct_mem_reaches_each_frame_at_its_offset`: two adopted frames are then written and read at entries 0 and 511 |
| `hv_paging::mem::direct::DirectMem::loads` | `crates/hv-paging/src/mem/direct.rs` | An `unsafe fn`: its caller vouches that every frame its loads reach is RAM mapped at its address plus the offset. In hv, the CPU that walks a partition's EPT withholds its shootdown refresh, so the pool can't hand out a table that the walk may reach before it ends | Review; host test `mem::tests::direct_load_reads_through_the_same_mapping`: the loader reaches the frame that its `DirectMem` wrote, at the same offset |
| `<hv_paging::mem::direct::DirectLoad as Load>::load` | `crates/hv-paging/src/mem/direct.rs` | A volatile, aligned 8-byte load of an entry at the frame's address plus the offset, which reads the entry whole while other processors store it. It assumes nothing about the value | Review; host tests: `mem::tests::direct_load_reads_through_the_same_mapping` reads what `DirectMem::write` stored, before and after a rewrite, and hv-ept's `child::tests::allows_says_whether_the_ept_grants_an_access` and `allows_walks_both_forms_of_a_large_page` walk children's EPTs through it after map, protect, and unmap |

### hvloader (the UEFI phase)

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Output-only console drivers

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Hardware models

The models in `hv-hwspec`, reviewed against the Intel manuals. Entries name a model's module (for example
`hv_hwspec::paging`), not its individual items.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Linker layout

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| hv's linker layout | `hv/linker.ld` | Links hv, built with `-C relocation-model=static`, as an `ET_EXEC` at fixed addresses from `0xffffffff80000000`, where the kernel code model expects it, with one page-aligned `PT_LOAD` segment per permission: code `R X`, read-only data `R`, and data and bss `R W`. hvloader and hv's page tables assume that layout | Review, and a check of the linked image's ELF headers: an `ET_EXEC` whose first `PT_LOAD` segment starts at `0xffffffff80000000` and holds the entry point |

### Root-side software

`hvdrv`, `libhv`, `hvctl`, and OpenVMM: trusted by the children, not verified. Entries name components, not items.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Library specifications

`assume_specification` entries for Rust `core` and `alloc` items, and external type specifications.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
