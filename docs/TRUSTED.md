# Trusted base

Everything that hv's verification assumes rather than proves is listed here. PLAN.md §6.3 and §6.4 define the
policy, and the [verification architecture](architecture/verification.md) shows where the boundary lies.

## Policy

- No `assume` or `admit` on `main`.
- Every `external_body`, `axiom fn`, `assume_specification`, `#[verifier::external]` item, and external type
  specification in the code has exactly one entry here, and so does every other trusted item: assembly, hv's
  unverified wiring, hardware models, the linker layout, and the components listed below.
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
callers' obligations in their documentation. All of them are reviewed against the SDM. The last column names the
boot step that is to run each one in every QEMU scenario; until hv calls a wrapper, review is its only check.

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
