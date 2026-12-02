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
| VM entry and exit trampoline | `crates/hv-intrinsics/src/vmx.rs` | `vm_enter` saves hv's callee-saved registers, points the host RSP field at its own frame, loads the guest's general-purpose registers, and runs VMLAUNCH or VMRESUME; `vm_exit`, where the host RIP field points, saves the guest's registers and returns to `vm_enter`'s caller | Review against SDM Vol. 3C §28.5 and §32.3; the trivial guest of `vmx-enable`'s QEMU scenario runs and exits on every CPU |

### hv wiring

Rust in the hv binary that isn't verified and that no hardware model covers: descriptor tables, the IDT and
exception dispatch, and the boot sequence that composes the verified components.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|

### Instruction wrappers

Wrappers for the VMX, MSR, port I/O, control-register, and XSAVE instructions, specified with `external_body`.

Each wrapper in `hv-intrinsics` is inline assembly, which Verus can't check. Its specification assumes only that
it doesn't unwind or open invariants: nothing about its results or effects. The `unsafe` ones state their
callers' obligations in their documentation. All of them are reviewed against the SDM, and hv's boot runs them
in every QEMU scenario.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_intrinsics::cpu::cpuid` | `crates/hv-intrinsics/src/cpu.rs` | Executes `cpuid` | Feature checks at boot |
| `hv_intrinsics::cpu::halt` | `crates/hv-intrinsics/src/cpu.rs` | Executes `hlt` | Halts after the QEMU exit |
| `hv_intrinsics::cr::read_cr0` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov r64, cr0` | Boot sets CR0.WP |
| `hv_intrinsics::cr::write_cr0` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov cr0, r64` | Boot sets CR0.WP |
| `hv_intrinsics::cr::read_cr2` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov r64, cr2` | The page-fault scenario prints it |
| `hv_intrinsics::cr::read_cr3` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov r64, cr3` | Exception diagnostics print it |
| `hv_intrinsics::cr::write_cr3` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov cr3, r64` | Boot switches to hv's page tables |
| `hv_intrinsics::cr::read_cr4` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov r64, cr4` | Boot enables SMEP and SMAP |
| `hv_intrinsics::cr::write_cr4` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov cr4, r64` | Boot enables SMEP and SMAP |
| `hv_intrinsics::msr::read` | `crates/hv-intrinsics/src/msr.rs` | Executes `rdmsr` | Boot sets IA32_EFER.NXE |
| `hv_intrinsics::msr::write` | `crates/hv-intrinsics/src/msr.rs` | Executes `wrmsr` | Boot sets IA32_EFER.NXE and the GS base |
| `hv_intrinsics::port::read_u8` | `crates/hv-intrinsics/src/port.rs` | Executes `in al, dx` | The serial console polls its UART |
| `hv_intrinsics::port::write_u8` | `crates/hv-intrinsics/src/port.rs` | Executes `out dx, al` | The serial console and isa-debug-exit |
| `hv_intrinsics::segment::load_gdt` | `crates/hv-intrinsics/src/segment.rs` | Executes `lgdt` | Boot loads hv's GDT |
| `hv_intrinsics::segment::load_idt` | `crates/hv-intrinsics/src/segment.rs` | Executes `lidt` | Boot loads hv's IDT; the exception scenarios |
| `hv_intrinsics::segment::load_tr` | `crates/hv-intrinsics/src/segment.rs` | Executes `ltr` | Boot loads hv's TSS; IST stacks in the exception scenarios |
| `hv_intrinsics::segment::load_segments` | `crates/hv-intrinsics/src/segment.rs` | Reloads CS with a far return, then DS, ES, SS, FS, and GS | Boot switches to hv's GDT |
| `hv_intrinsics::vmx::vmxon` | `crates/hv-intrinsics/src/vmx.rs` | Executes `vmxon` and reports CF and ZF | VMXON on every CPU in `vmx-enable`'s QEMU scenario |
| `hv_intrinsics::vmx::vmxoff` | `crates/hv-intrinsics/src/vmx.rs` | Executes `vmxoff` and reports CF and ZF | The same scenario leaves VMX operation |
| `hv_intrinsics::vmx::vmclear` | `crates/hv-intrinsics/src/vmx.rs` | Executes `vmclear` and reports CF and ZF | The same scenario clears each VMCS before its first VMPTRLD |
| `hv_intrinsics::vmx::vmptrld` | `crates/hv-intrinsics/src/vmx.rs` | Executes `vmptrld` and reports CF and ZF | The same scenario loads each CPU's VMCS |
| `hv_intrinsics::vmx::vmread` | `crates/hv-intrinsics/src/vmx.rs` | Executes `vmread` and reports CF and ZF | The same scenario reads the exit reason and the guest state |
| `hv_intrinsics::vmx::vmwrite` | `crates/hv-intrinsics/src/vmx.rs` | Executes `vmwrite` and reports CF and ZF | VM entry checks every field the scenario writes |
| `hv_intrinsics::vmx::exit_rip` | `crates/hv-intrinsics/src/vmx.rs` | Returns the address of the trampoline's exit path, which hv writes to the host RIP field | Every VM exit in the scenario returns through it |
| `hv_intrinsics::vmx::vmlaunch` | `crates/hv-intrinsics/src/vmx.rs` | Runs the entry trampoline with VMLAUNCH | The scenario's trivial guest runs and exits on every CPU |
| `hv_intrinsics::vmx::vmresume` | `crates/hv-intrinsics/src/vmx.rs` | Runs the entry trampoline with VMRESUME | The scenario's trivial guest resumes after its first exit |
| `hv_intrinsics::vmx::invept` | `crates/hv-intrinsics/src/vmx.rs` | Executes `invept` with a descriptor and reports CF and ZF | The scenario invalidates its EPT on every CPU |
| `hv_intrinsics::vmx::invvpid` | `crates/hv-intrinsics/src/vmx.rs` | Executes `invvpid` with a descriptor and reports CF and ZF | The scenario invalidates its VPID on every CPU |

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
| `hv_hwspec::vmx::caps` | `crates/hv-hwspec/src/vmx/caps.rs` | The capabilities that VM entry checks against, which hv reads at boot: the VMX capability MSRs, MAXPHYADDR less TME's key-ID bits, the linear-address width, and CPUID features, with the checks that depend on them alone. Which IA32_DEBUGCTL bits are supported is model-specific, so hv must supply a conservative `debugctl_supported` | Review against SDM Vol. 3D Appendix A, Vol. 3A §2.2.1, §2.5, §4.5, and §5.5.1, and Vol. 3C §29.2.1, §29.2.2, and §29.3.1.1 |
| `hv_hwspec::vmx::controls` | `crates/hv-hwspec/src/vmx/controls.rs` | The VMX control fields and their bit positions; the modeled subset of the controls, outside of which hv sets nothing; and the VM-entry checks on the control vectors, the VM-execution and VM-exit controls, the EPT pointer, and event injection | Review against SDM Vol. 3C §27.6 to §27.8, Tables 27-5 to 27-18, and §29.2.1, and Vol. 3D A.3 to A.6 and A.10, each modeled control against every check that names it |
| `hv_hwspec::vmx::host` | `crates/hv-hwspec/src/vmx/host.rs` | The host-state area and the VM-entry checks on it, for VM entries from 64-bit mode | Review against SDM Vol. 3C §27.5 and §29.2.2 to §29.2.4 |
| `hv_hwspec::vmx::guest` | `crates/hv-hwspec/src/vmx/guest.rs` | The guest-state area and the VM-entry checks on its control registers, MSRs, segment and descriptor-table registers, RIP and RFLAGS, non-register state, and PDPTEs, applied to guest-settable state as the hardware applies them. FRED and shadow VMCSs are left out | Review against SDM Vol. 3C §27.4, Tables 27-2 to 27-4, and §29.3.1.1 to §29.3.1.6, and Vol. 3A §5.4.1 |
| `hv_hwspec::vmx::entry` | `crates/hv-hwspec/src/vmx/entry.rs` | `vm_entry_checks_pass`, the VM-entry checks as a whole, which T8 is stated with, for VM entries in 64-bit mode at CPL 0 outside SMM and SEAM, without blocking by MOV SS, and with a current VMCS that isn't a shadow VMCS. Assumed sound in one direction: such a VMCS that passes the modeled checks passes the hardware's | Review against SDM Vol. 3C §29.1 to §29.3 |
| `hv_hwspec::vmx::exits` | `crates/hv-hwspec/src/vmx/exits.rs` | Which RDMSR, WRMSR, IN, INS, OUT, OUTS, and control-register accesses cause VM exits in VMX non-root operation: the MSR and I/O bitmaps, their layouts, and the controls that select them, and the CR0 and CR4 guest/host masks and read shadows and the CR3 and CR8 controls, for executions that pass the checks that have priority over VM exits; what CR0 and CR4 reads and writes that don't exit return, change, and fault on; and, for the modeled controls, which other instructions exit unconditionally or through their controls and which raise #UD because the controls that enable them are 0 | Review against SDM Vol. 3C §27.6.4, §27.6.6, §27.6.7, §27.6.9, §28.1.1 to §28.1.3, §28.2, and §28.3; `vmx::exits::proofs` shows that the bitmaps tile their pages, that the masks and shadows read back what the guest wrote, and which unmodeled controls the modeled ones keep 0 |
| `hv_hwspec::vmx::exit_info` | `crates/hv-hwspec/src/vmx/exit_info.rs` | What a VM exit reports: the basic exit reasons that the modeled VMCS configurations allow, VM-entry failures, the exit qualifications of debug exceptions, control-register accesses, MOV DR, I/O instructions, and EPT violations, the interruption and IDT-vectoring information, and the meaning of the saved RIP and the instruction length for instruction-caused VM exits | Review against SDM Vol. 3C §27.9, §30.1, §30.2, and §30.3.3, and Appendix C, bit by bit for each decoded field |
| `hv_hwspec::cr` | `crates/hv-hwspec/src/cr.rs` | Writes to CR0, CR4, and XCR0 at CPL 0: which MOV-to-CR0, MOV-to-CR4, and XSETBV executions fault, what MOV to CR0 leaves in CR0 and IA32_EFER.LMA, and which CR4 bits each CPUID feature makes available. Leaves out PAE paging's PDPTE checks, the conditions of SMXE in SMX operation and of KL, PKS, UINTR, LASS, LAM_SUP, and FRED beyond their reserved bits, the XCR0 state components after AMX's, and TLB invalidation | Review against SDM Vol. 3A §2.5, §2.6, and §12.8.5, Vol. 1 §13.3, and the MOV CR and XSETBV references, condition by condition; `cr::proofs` shows that writes that don't fault leave CR0 consistent, and that Linux's usual CR0 and XCR0 values pass |
| `hv_hwspec::apic` | `crates/hv-hwspec/src/apic.rs` | x2APIC IPIs: the ICR fields and reserved bits, the delivery modes, which local APICs an IPI addresses, and what an accepted IPI does in VMX root and non-root operation, including blocking by NMI and virtual NMIs. xAPIC mode, lowest-priority delivery, and SMIs are left out. The model keeps the architectural INIT VM exit; under the nested VT-x setup that docs/nested-probe.md tested (QEMU with WHPX), INIT IPIs to a CPU that runs a guest were dropped instead, so hv doesn't rely on INIT exits there, a limitation of that deployment | Review against SDM Vol. 3A §13.6, §13.12.1.3, §13.12.9, and §13.12.10, and Vol. 3C §26.8, §28.2, and Tables 27-3 and 27-5 |
| `hv_hwspec::regs` | `crates/hv-hwspec/src/regs.rs` | Which registers a VM entry loads, which a VM exit saves and overwrites, and which neither touches, so that software must switch them (T6), for the modeled controls. A register that a transition changes only in part counts as untouched; a segment register's value leaves out the fields of an unusable segment, which transitions may leave undefined and software can't observe; and a save counts only where the control settings guarantee it | Review against SDM Vol. 3C §29.3.2, §30.3, §30.5, and Table 27-14, and the MSR indices in SDM Vol. 4 |
| `hv_hwspec::init` | `crates/hv-hwspec/src/init.rs` | The processor state after INIT and after a SIPI: the value that INIT gives each register or that it keeps, with the LDTR and TR attribute types, MPX's BNDCSR state component, the shadow-stack pointer, and the CET MSRs left open, since the SDM doesn't give them; that an AP waits for a SIPI after INIT and the BSP doesn't; and the real-mode start (CS and RIP) that a SIPI gives. The local APIC's registers after INIT aren't modeled | Review against SDM Vol. 3A §12.1, Table 12-1 row by row, §11.4, §13.4.7.3, and §13.12.5.1; `init::proofs` shows that INIT is idempotent and overwrites what a SIPI sets |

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
