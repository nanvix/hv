# Trusted base

Everything that hv's verification assumes rather than proves is listed here. PLAN.md §6.3 and §6.4 define the
policy, and the [verification architecture](architecture/verification.md) shows where the boundary lies.

## Policy

- No `assume` or `admit` on `main`.
- Every `external_body`, `assume_specification`, `#[verifier::external]` item, and external type specification in
  the code has exactly one entry here, and so does every other trusted item: assembly, hv's unverified wiring,
  hardware models, the linker layout, and the components listed below.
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

The categories follow PLAN.md §6.3, plus two: hv's wiring and library specifications. Each entry goes in the category
of the code it belongs to: for example, a `#[verifier::external]` routine of a console driver goes under the console
drivers.

### Assembly entry, exit, and trampolines

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### hv wiring

Rust in the hv binary that isn't verified and that no hardware model covers: descriptor tables, the IDT and
exception dispatch, and the boot sequence that composes the verified components.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Instruction wrappers

Wrappers for the VMX, MSR, port I/O, control-register, and XSAVE instructions, specified with `external_body`.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### hvloader (the UEFI phase)

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| hvloader | `hvloader/`, `crates/hvloader-core/` | Unverified UEFI glue (PLAN.md §6.3). hv assumes that it loads what `hv.toml` names, reserves hv's memory, builds the entry page tables, and hands over a BootInfo as `hv_abi::boot` describes; hv still validates BootInfo in verified code before it relies on it | Review; `hvloader-core`'s host tests; and `boot-smoke`, in which hvloader loads the files that `hv.toml` names and enters hv, which gets a BootInfo of the expected version and reads the command line back through it (of the other payloads, it reports only the addresses and sizes) |

### Output-only console drivers

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Hardware models

The models in `hv-hwspec`, reviewed against the Intel manuals. Entries name a model's module (for example
`hv_hwspec::paging`), not its individual items.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_hwspec::bits` | `crates/hv-hwspec/src/bits.rs` | The bit-range notation that the models transcribe the specifications' formats in: `mask(hi, lo)`, `bit`, and `bits` are assumed to select exactly bits `hi:lo` | Review against the SDM's and the VT-d specification's notation; `bits::proofs` evaluates the address-field masks |
| `hv_hwspec::addr` | `crates/hv-hwspec/src/addr.rs` | The translation models' vocabulary: address kinds and frame numbers, page sizes, memory as walks read it (one 64-bit value per 8-byte-aligned address), and permissions that a hierarchical translation ANDs across the entries it uses | Review against SDM Vol. 3A §5.1.4, §5.5.4, and §5.6, Vol. 3C §31.3.1 and §31.3.3.2, and VT-d §3.2; `addr::proofs` evaluates the page sizes |
| `hv_hwspec::table` | `crates/hv-hwspec/src/table.rs` | How paging, EPT, and VT-d second-stage translation index their 4-KByte tables of 512 entries: 9 address bits per level above the page offset | Review against SDM Vol. 3A §5.2 and §5.5.4, Vol. 3C §31.3.2, and VT-d §3.7 |
| `hv_hwspec::paging` | `crates/hv-hwspec/src/paging.rs` | 4-level and 5-level paging: canonical addresses, entry formats and reserved bits, the walk, access rights, and the accessed and dirty updates. Assumes that HLAT paging, protection keys, and shadow stacks are off, as hv keeps them | Review against SDM Vol. 3A §5.5 to §5.8, Tables 5-14 to 5-20, and §5.10.2.2, case by case for the access rights of §5.6.1; `paging::proofs` shows that accessed and dirty updates never change a translation |
| `hv_hwspec::ept` | `crates/hv-hwspec/src/ept.rs` | The EPT walk: entry formats, misconfigurations, permissions, and memory-type fields, for 4-level and 5-level EPT. Assumes that EPT accessed and dirty flags and supervisor shadow-stack control (EPTP bits 6 and 7), mode-based execute control, EPT paging-write control, sub-page write permissions, guest-paging verification, and #VE are off, so that the processor never writes EPT entries | Review against SDM Vol. 3C §31.3.2, §31.3.3, Tables 31-1 to 31-7, Table 27-9, and Appendix A.10; `ept::proofs` shows that a walk depends only on the entries it reads |
| `hv_hwspec::memtype` | `crates/hv-hwspec/src/memtype.rs` | Memory types: the MTRR, PAT, and EPT encodings, the fixed, variable, and default MTRRs (with the overlaps that the SDM leaves undefined), how the MTRR or EPT type combines with the PAT type, and the types of EPT-translated accesses and of EPT paging structures. Assumes normal caching (CR0.CD = 0), except where the EPT types handle CR0.CD = 1. SMRRs and the other range registers are left out | Review against SDM Vol. 3A §14.11, §14.12, and Tables 14-7 to 14-11 (Table 14-7 entry by entry), and Vol. 3C §31.3.7 and Table 27-9; `memtype::proofs` shows that, with CR0.CD = 0, EPT with IPAT clear keeps the PAT's effect |
| `hv_hwspec::vtd` | `crates/hv-hwspec/src/vtd.rs` | VT-d DMA remapping in legacy mode for requests without PASID: root and context entries, second-stage and pass-through translation, the interrupt address range, and what a request does. Assumes legacy mode (RTADDR_REG.TTM = 00b), SSIRWE = 0, CM = 0, and RWBF = 0, which hv must check at boot | Review against VT-d §3.4.2, §3.7, §3.9, §3.15, §9.1, §9.3, §11.4.2, §11.4.3, and Tables 30 and 41 to 47 |
| `hv_hwspec::tlb` | `crates/hv-hwspec/src/tlb.rs` | The ghost TLB: the guest-physical and combined mappings that a processor may cache (at any time, from walks or from cached entries) and use (only with its current EPTRTA and VPID), its evictions, and what INVEPT, INVVPID, and VM entries and exits guarantee to invalidate | Review against SDM Vol. 3A §5.10.2 and §5.10.3, Vol. 3C §31.4, and the INVEPT and INVVPID instruction references; `tlb::proofs` shows that fresh cached mappings translate as walks do, which tags invalidation cleans, and that fresh caches give only fresh accesses |
| `hv_hwspec::iotlb` | `crates/hv-hwspec/src/iotlb.rs` | The VT-d translation caches: the context-cache, the IOTLB (fractured entries included), and the second-stage paging-structure caches, with their source-id and domain-id tags; pending requests; and what context-cache invalidation, IOTLB invalidation, and draining guarantee. Assumes VER_REG major version 2 or later, which drains whatever DR and DW ask for | Review against VT-d §6.2, §6.5.1 to §6.5.4, and Tables 17 to 23; `iotlb::proofs` shows when invalidation leaves translation to memory |

### Linker layout

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| hv's linker layout | `hv/linker.ld` | Links hv, built with `-C relocation-model=static`, as an `ET_EXEC` at fixed addresses from `0xffffffff80000000`, where the kernel code model expects it, with one page-aligned `PT_LOAD` segment per permission: code `R X`, read-only data `R`, and data and bss `R W`. hvloader and hv's page tables assume that layout | Review; a check of the linked image's ELF headers (an `ET_EXEC` whose first `PT_LOAD` segment starts at `0xffffffff80000000` and holds the entry point); hvloader's ELF validation, which rejects images whose segments aren't page aligned or overlap, or whose entry point isn't in code; and `boot-smoke`, which runs hv at its link addresses |

### Root-side software

`hvdrv`, `libhv`, `hvctl`, and OpenVMM: trusted by the children, not verified. Entries name components, not items.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Library specifications

`assume_specification` entries for Rust `core` and `alloc` items, and external type specifications.

hv-abi is plain Rust, so `hv-abi-verus` specifies its types for Verus (see that crate's docs). The specifications are
transparent: Verus sees a type's fields, and accepts such a specification only if they're all public, so it assumes
nothing about the type beyond what safe Rust allows on it.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_abi_verus::boot::spec::ExBootInfo` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::BootInfo` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExPhysRange` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::PhysRange` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExConsole` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::Console` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExLogLevel` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::LogLevel` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExMemoryMap` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::MemoryMap` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExMemoryDescriptor` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::MemoryDescriptor` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExMemoryType` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::MemoryType` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExFirmwareTables` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::FirmwareTables` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExFramebuffer` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::Framebuffer` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExPixelFormat` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::PixelFormat` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExHvMemory` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::HvMemory` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExEntryState` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::EntryState` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::boot::spec::ExRootPayloads` | `crates/hv-abi-verus/src/boot/spec.rs` | Makes hv-abi's `boot::RootPayloads` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
