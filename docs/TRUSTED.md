# Trusted base

Everything that hv's verification assumes rather than proves is listed here. PLAN.md §6.3 and §6.4 define the
policy, and the [verification architecture](architecture/verification.md) shows where the boundary lies.

## Policy

- No `assume` or `admit` on `main`.
- A verified crate keeps its code inside `verus!`, apart from tests: `#[cfg(test)]` items, and the files that only
  `#[cfg(test)]` module declarations reach. Outside it, Verus sees nothing, so `cargo xtask trust-report` fails on a
  function, impl, trait, static, derive, or macro invocation there, also anywhere in a constant's value or a type,
  where a closure counts too and only standard macros that expand to an expression, such as `assert!` and
  `offset_of!`, may run. Declarations, constants, type definitions, `macro_rules!`, VerusSync's state machines, and
  vstd's `struct_with_invariants!`, which wraps what it makes in `verus!`, are fine. Any other macro's invocation
  among the items of an outermost `verus!`, or of a `verus!` in it, counts as code outside it too: `verus!` marks only
  the items that it reads, and Verus leaves an unmarked item external unless a module that `verus!` marked holds it,
  as it marks a module declared inside it, inline or in a file of its own. The report knows `verus!`, those macros,
  and the standard ones only by their bare names, so `other::verus!` counts as code outside, and no macro or import of
  the crate may take those names. It can't follow a module's `#[path]` under `#[cfg_attr]`, or a file's own
  `#![path]`, so it rejects them. Code that can't be verified goes inside `verus!` with `#[verifier::external_body]`
  and an entry here, or into an unverified crate. The report reads tokens rather than parsing Rust, so where it can't
  tell exactly where a test-only element, field, statement, or arm ends, as in rare syntax, it ends the exemption early
  and counts the rest as code. If it flags test code that way, move the code into a `#[cfg(test)]` item or module.
- A verified crate builds only on workspace packages and on the crates that Verus ships from crates.io (`vstd`,
  `verus_builtin`, `verus_builtin_macros`, and `verus_state_machines_macros`), directly or through workspace packages,
  and on no procedural macro. Their macros expand in it, and the report reads only the workspace's own `macro_rules!`,
  so it fails on any other dependency (`FOREIGN`), as cargo resolves it: that includes a crate from elsewhere that takes
  one of Verus's names, or that a `[patch]` or `[replace]` puts in place of one of Verus's crates or of anything that
  they build on. A trust annotation in the `macro_rules!` of a workspace package that a verified crate builds on needs
  an entry here too, and so does an attribute there that the macro builds from what it's given, which may be any of
  them: one whose path a metavariable gives (`#[$attr]`), or that one gives whole (`# $attr`), or a `verifier`,
  `verus_verify`, or `cfg_attr` attribute, by its bare name or a qualified path, raw or not, that holds one
  (`#[verifier::$kind]`, `#[verus_builtin_macros::verus_verify($kind)]`). Such an attribute counts even when the
  macro is given its `#` (`$hash[verifier::external_body]`), and none counts in a matcher, which emits nothing
  (`(#[$attr:meta]) => { ... }`). In these packages and in the verified
  crates, no `macro_rules!` or
  `use ... as` may take a name that the report trusts, or a name that a macro generates (`macro_rules! $name`), and
  no `use` may rename `verus_verify`, whose trusting arguments would hide behind the new name. The identifier
  `include` may not appear, so no code comes from `include!` under any name. The identifiers `assume` and `admit` may
  not appear at all, raw or not: main calls neither, and a macro given one, or a whole call, could make a call that
  the inventory doesn't see. Nor may `macro_rules` appear
  other than in a definition, a definition in a macro's arguments, which the macro could pass on under any name (an
  outermost `verus!`'s arguments are items), or a definition whose `macro_rules` a macro passes on
  (`$kw! name { ... }`). The keyword `mod` appears only
  among a module's items (a file's, an inline module's, or an outermost `verus!`'s), not in a function or a macro, and
  every crate root and module file is a `.rs` file in the package's `src`, outside any directory named `target`: the
  report reads nothing else. A macro can't make up those identifiers and keywords, so it can't assemble what they build
  from its arguments either. The report reads tokens without expanding macros, though, so a macro that assembles an
  import only from keywords passed to it, `use` and `as` among them, is for review to reject: other code needs those
  keywords too often to reject them the same way. So is a macro that assembles an attribute wholly from tokens passed
  to it, its `#` and its brackets' contents both (`$hash $attr`), which reads like any other code.
- Every `external_body`, `axiom fn`, `assume_specification`, `#[verifier::external]` item, and external type
  specification in the code has exactly one entry here, and so does every other trusted item: assembly, hv's
  unverified wiring, hardware models, the linker layout, and the components listed below.
- `cargo xtask trust-report` inventories the trusted items in the code. CI fails when an inventoried item has no
  entry here, when an entry for a Rust item no longer matches the code, when an entry appears twice, or when two
  trusted items in one file share a path, since their one entry (path and file) would then stand for both. For a
  hardware-model entry, the check is that its module still exists.
- The trusted base doesn't grow without review. A PR that adds an entry, or widens what an entry trusts, lists the
  change under "Trusted base" in its description and needs explicit approval. The owner delegated routine
  approvals on 2026-12-02:
  - **Routine additions** are approved explicitly by the orchestrator:
    - assembly entry and exit paths, and trampolines;
    - thin hardware-access wrappers: MSRs, port I/O, control registers, VMX and SVM instructions, atomic
      physical-memory loads and stores, and MMIO;
    - hv's unverified wiring that only connects verified components;
    - boot glue and the linker layout;
    - external type specifications that make plain-data types usable in verified code, such as `hv-abi-verus`'s
      `Ex*` types;
    - test-only items.
  - **Novel additions** go to the owner:
    - new axioms, or `assume_specification` on library functions;
    - new or changed hardware models: `hv-hwspec`'s, and the device models that hv's drivers are proven against,
      such as `hv-iommu`'s VT-d models;
    - trusted code that makes an isolation or security decision by itself.
  - **A widened entry** is judged by what it adds, since entries widen as hv's glue grows. It's routine if the
    added trust falls in a routine category, and it goes to the owner if it adds a new kind of assumption: a new
    axiom or library `assume_specification`, a new or changed hardware model, or trusted code that makes an
    isolation or security decision by itself.
  - **How approval shows:** the PR's "Trusted base" section records it, for example "approved by the
    orchestrator (2026-12-02)".
  - **Digest:** the owner gets a daily digest of the rows added on `main`.
- A PR that verifies a trusted item, or removes it, deletes its entry in the same PR.

## Entry format

Each entry is one row in its category's table:

| Column | Contents |
|---|---|
| Item | What is trusted: for a Rust item, its path as the trust report prints it (`crate::module::item`; for a trait impl's item, `<crate::module::Type as Trait>::item`; for an annotation in a `macro_rules!` body, the macro, `crate::module::name!`; for an inner attribute, the module or function it's in); for a hardware model, its module path (for example `hv_hwspec::paging`); for anything else, a short name, such as "AP trampoline" |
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
| hv's entry stub, `_start` | `hv/src/entry.rs` | Assembly: moves to the boot stack in hv's image and calls hv's Rust entry with the BootInfo address that hvloader passes | Every QEMU scenario that boots hv enters it through the stub |
| hv's exception stubs | `hv/src/exception.rs` | Assembly: each vector's stub pushes the vector (and an error code of 0 where the processor pushes none), saves the general-purpose registers, and calls the handler with the frame they form; if the handler returns, the common stub restores the registers from the frame, drops the vector and the error code, and returns with `iretq` | Review against SDM Vol. 3A §7.13 and §7.14.2; the exception scenarios, and exception-gp for the return |
| hv's NMI entry, `hv_nmi_entry` | `hv/src/nmi.rs` | Assembly: saves the registers that a call may clobber, calls the NMI handler, restores them, and returns with `iretq` | Review against SDM Vol. 3A §7.14.2 and the System V ABI; boot-smoke's kick round trip |
| hv's AP trampoline, `hv_ap_trampoline` | `hv/src/trampoline.rs` | Assembly that the bootstrap processor copies below 1 MiB with its parameters: takes an AP from real mode through protected mode into 64-bit mode, with a temporary GDT, the bootstrap processor's CR0, CR4, and IA32_EFER, and startup page tables in its second page, which map it at its own address and share the upper half of hv's page tables; then calls the AP's entry on the AP's stack | Review against SDM Vol. 3A §11.4.4 and §12.8.5; smp-smoke starts seven APs through it |
| `hv_intrinsics::vmx::vm_enter` | `crates/hv-intrinsics/src/vmx.rs` | Assembly (`#[verifier::external]`), the VM entry trampoline: saves hv's callee-saved registers, points the host RSP field at its own frame, loads the guest's general-purpose registers, and runs VMLAUNCH or VMRESUME | Review against SDM Vol. 3C §30.5 and §33.3; the trivial guest of `vmx-enable`'s QEMU scenario runs and exits on every CPU |
| `hv_intrinsics::vmx::vm_exit` | `crates/hv-intrinsics/src/vmx.rs` | Assembly (`#[verifier::external]`), the trampoline's exit path, where the host RIP field points: saves the guest's registers and returns to `vm_enter`'s caller | The same scenario: every VM exit returns through it |

### hv wiring

Rust in the hv binary that isn't verified and that no hardware model covers: descriptor tables, the IDT and
exception dispatch, and the boot sequence that composes the verified components. Entries name modules, not items.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| hv's boot sequence | `hv/src/main.rs` | Copies BootInfo out of loader memory, loads hv's descriptor tables, starts the log, and runs the boot steps in order | Every QEMU scenario that boots hv runs it |
| hv's ACPI lookup | `hv/src/acpi.rs` | Reads firmware tables only from the memory map's ACPI regions on the entry identity map, and hands them to `hv_acpi`'s verified lookup and parsers | boot-smoke logs what it finds in QEMU's tables |
| hv's AP startup | `hv/src/ap.rs` | Starts each listed AP in turn with INIT and two start-up IPIs, at the SDM's delays. An AP claims its start when it leaves the trampoline; one that doesn't claim it within a second gets INIT again, before the next AP reuses the trampoline, and one that claims it gets another second to come online. Each AP moves onto hv's page tables, loads its tables and its IDT, enables x2APIC mode, comes online, and parks | smp-smoke: 8 of 8 CPUs online, then a kick round trip on each |
| hv's BootInfo validation glue | `hv/src/validation.rs` | Hands hv-boot's verified validation and region sort the memory map and the command line, read through the entry identity map at the addresses that BootInfo gives, if they lie within it, the physical-address limit from CPUID, and hv's extent from the linker script; stops hv with the reason if the record is invalid | boot-smoke validates QEMU's record; hv-boot's tests cover every check |
| hv's boot memory | `hv/src/memory.rs` | The heap, a global allocator that hands out the boot pool through hv-boot's verified bump allocator, under hv-smp's verified ticket lock, and never frees; frames taken from the pool; and the addresses through which hv reaches physical memory: the entry page tables' identity map, then hv's direct map | Review; hv-boot's proofs and tests of the bump allocator; every scenario that boots hv uses it |
| hv's page-table glue | `hv/src/paging.rs` | Describes hv's address space to hv-paging's verified builder: the image's parts from the linker script, the boot pool and the framebuffer at their identity addresses, and RAM and the ACPI tables, without the image, in the direct map, with frames from the boot pool; then moves the processor onto the tables with the protections that their entries assume (IA32_PAT, EFER.NXE, CR0.WP, CR4.SMEP, SMAP, and PGE) | hv-paging's proofs that the tables map exactly the layout, with W^X, NX, and supervisor-only mappings; every scenario that boots hv runs on them, and the page-fault scenario shows the protections in CR0 and CR4 |
| hv's GDT and TSS | `hv/src/gdt.rs` | Descriptor encodings and their load sequence: the processor trusts them for every segment load and IST stack switch. The bootstrap processor's IST moves to its own stacks once hv's page tables map them, one aligned store per entry | Review against SDM Vol. 3A §3.4.5 and §10.2.3; every scenario that boots hv loads them, and smp-smoke's kick round trips run the NMI handler on every CPU's own IST stack |
| hv's stacks | `hv/src/stacks.rs` | Lays out each CPU's own stack and IST stacks in a region below hv's image, each above a guard page that hv's page tables leave unmapped, with frames from the boot pool; the bootstrap processor's static IST stacks serve until then | smp-smoke runs every AP on them; a probe that overflowed an AP's stack stopped with #DF on IST1 |
| hv's IDT | `hv/src/idt.rs` | Gate encodings: the processor trusts them for every exception and NMI it delivers | Review against SDM Vol. 3A §7.14.1; the exception scenarios and boot-smoke's kick round trip |
| hv's exception handler | `hv/src/exception.rs` | Reports the frame that the stubs saved, then stops hv. The one exception is a #GP in hv's code (CS is hv's code selector) at an instruction that the fixup table lists exactly, after which it returns, with the frame's RIP set to the address that the table gives | The exception scenarios; exception-gp recovers from a WRMSR's #GP |
| hv's x2APIC driver | `hv/src/apic.rs` | Switches the local APIC to x2APIC mode, through xAPIC mode, and writes the ICR values that `hv_smp::x2apic` composes | Review against SDM Vol. 3A §13.12; boot-smoke's kick round trip |
| hv's log | `hv/src/log.rs` | Sends each record to the consoles and the log ring, one CPU at a time through an `hv_smp` ticket lock. A fatal error's report, and a record from the NMI handler, don't wait for the lock; if one runs beside or inside another record, a busy flag lets one of them at a time into the ring and the GOP console, and the other skips them | Every scenario that boots hv checks its serial log |
| hv's NMI handler | `hv/src/nmi.rs` | Consumes the CPU's kick flag and serves its mailbox, then returns; drops the NMIs that no kick explains, until root-vmx passes the root's on to it. Marks the CPU as in its NMI handler, so that what it logs skips the log's lock | smp-smoke's kick round trips |
| hv's per-CPU data | `hv/src/percpu.rs` | Lists the CPUs: the bootstrap processor, then the MADT's other enabled processors, with the roles that `hv_smp::topology`'s verified rule gives them from the CPUID leaf 0x0B registers that this module reads. Points each CPU's GS base at that CPU's data, after the segment loads that may clear it, and reads it back: code that runs on any CPU finds its own CPU's data this way | boot-smoke logs the bootstrap processor's index and x2APIC ID through it; QEMU with `-smp 8,cores=4,threads=2` lists 8 CPUs, 4 of them SMT siblings |
| hv's cross-CPU requests | `hv/src/smp.rs` | Posts a request and kicks the target with an NMI until it acks, sending one only when it sets the target's kick flag, so at most one kick is in flight to a CPU. A CPU that takes an NMI consumes its flag, which tells kicks from the root's NMIs, and serves its own mailbox, one service at a time, until a round comes back empty | smp-smoke's kick round trips |
| hv's stop path | `hv/src/stop.rs` | Ends a test run through isa-debug-exit when CPUID reports a hypervisor, and otherwise resets the platform through port 0xcf9 | boot-smoke checks the success exit; the exception scenarios check the failure exit |
| hv's TSC calibration | `hv/src/tsc.rs` | Reads CPUID leaves 0x15 and 0x16 where they exist, else counts TSC ticks over 10 ms of the PM timer or the HPET, whose registers the FADT and the HPET table name; at each end of the 10 ms, of 8 timer reads, each between two TSC reads in program order, it keeps the one with the closest pair; it adds the timer's ticks up read by read, and starts over unless the TSC reads around two successive timer reads rule out the timer's counter wrapping between them, for any TSC of at least 500 MHz; reads the HPET only where its registers are aligned and on the entry identity map; `hv_smp::tsc` does the arithmetic. hv's timed waits use the result | boot-smoke logs the frequency: under WHPX, the PM timer and the HPET both give the host's 2918.4 MHz (38.4 MHz × 76) within 0.01%; probes that stalled 5 s between two reads of the 24-bit PM timer, at once or in two halves around a TSC read with the minimum raised to 1.6 GHz, started over and got the same result |
| hv's VMX bring-up | `hv/src/vmx.rs` | Puts each CPU into VMX root operation through the verified `hv_vmx::cpu::enter`, on hv's page tables, which it keeps, so that its host state holds their CR3: the bootstrap processor before it starts the APs, and each AP as it starts, once it has moved onto them. Each CPU has a VMXON region of its own in hv's image, whose physical address it derives from where BootInfo says the image is, and the host state of its descriptor tables: hv's GDT selectors, the CPU's GDT and TSS, and the shared IDT. It records the CPU's VMX state in its per-CPU data, which only that CPU sets, once, before it comes online | vmx-smoke: VMXON on 4 of 4 CPUs, all on hv's page tables, each of which then runs a trivial guest; smp-smoke: 8 of 8 online CPUs in VMX operation |

### Instruction wrappers

Wrappers for processor instructions, specified with `external_body`: `cpuid` and `hlt`; the VMX, MSR, port I/O,
control-register, segmentation, and XSAVE instructions; the loads and stores through which hv reaches its page
tables; and the memory-mapped registers of the devices that hv drives.

Each wrapper in `hv-intrinsics` is inline assembly, which Verus can't check. Its specification assumes only that
it doesn't unwind or open invariants: nothing about its results or effects. The `unsafe` ones state their
callers' obligations in their documentation. All of them are validated by review against the SDM, and the last
column adds the boot step, scenario, or test that runs each one; until hv calls a wrapper, review is its only
check.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_intrinsics::cpu::cpuid` | `crates/hv-intrinsics/src/cpu.rs` | Executes `cpuid` | Feature checks at boot |
| `hv_intrinsics::cpu::pause` | `crates/hv-intrinsics/src/cpu.rs` | Executes `pause` | The spin loops of hv-smp's ticket lock, which its threaded tests contend, and of hv's kick round trips |
| `hv_intrinsics::cpu::halt` | `crates/hv-intrinsics/src/cpu.rs` | Executes `hlt` | Halts after the QEMU exit |
| `hv_intrinsics::cpu::read_tsc` | `crates/hv-intrinsics/src/cpu.rs` | Executes `rdtsc` | The AP startup delays in smp-smoke |
| `hv_intrinsics::cpu::read_tsc_ordered` | `crates/hv-intrinsics/src/cpu.rs` | Executes `lfence`, `rdtsc`, and `lfence` | TSC calibration against the PM timer and the HPET: boot-smoke logs the frequency under WHPX and TCG |
| `hv_intrinsics::cr::read_cr0` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov r64, cr0` | Boot sets CR0.WP |
| `hv_intrinsics::cr::write_cr0` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov cr0, r64` | Boot sets CR0.WP |
| `hv_intrinsics::cr::read_cr2` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov r64, cr2` | The page-fault scenario prints it |
| `hv_intrinsics::cr::read_cr3` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov r64, cr3` | Exception diagnostics print it |
| `hv_intrinsics::cr::write_cr3` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov cr3, r64` | Boot switches to hv's page tables |
| `hv_intrinsics::cr::read_cr4` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov r64, cr4` | Boot enables SMEP and SMAP |
| `hv_intrinsics::cr::write_cr4` | `crates/hv-intrinsics/src/cr.rs` | Executes `mov cr4, r64` | Boot enables SMEP and SMAP |
| `hv_intrinsics::msr::read` | `crates/hv-intrinsics/src/msr.rs` | Executes `rdmsr` | Boot sets IA32_EFER.NXE |
| `hv_intrinsics::msr::write` | `crates/hv-intrinsics/src/msr.rs` | Executes `wrmsr` | Boot sets IA32_EFER.NXE and the GS base |
| `hv_intrinsics::msr::fence` | `crates/hv-intrinsics/src/msr.rs` | Executes `mfence` and `lfence` | Every IPI that hv sends: the AP startup and the kick round trips in smp-smoke |
| `hv_intrinsics::msr::try_write` | `crates/hv-intrinsics/src/msr.rs` | Executes `wrmsr`, listed in the fixup table with the address after it, where hv's #GP handler resumes with the result still false | exception-gp: a write to the read-only x2APIC ID register is refused, and one that the processor takes is reported |
| `hv_intrinsics::port::read_u8` | `crates/hv-intrinsics/src/port.rs` | Executes `in al, dx` | The serial console polls its UART |
| `hv_intrinsics::port::read_u32` | `crates/hv-intrinsics/src/port.rs` | Executes `in eax, dx` | The ACPI PM timer reads of TSC calibration |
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
| `hv_paging::mem::direct::DirectMem::new` | `crates/hv-paging/src/mem/direct.rs` | An `unsafe fn`: its caller vouches that each frame the memory adopts is RAM that hv uses for nothing else meanwhile, mapped read-write at its address plus the offset. Assumes that the memory starts out holding no table | Review; host test `mem::tests::direct_mem_reaches_each_frame_at_its_offset`: a memory with an offset reaches each frame that it adopts at the frame's address plus the offset |
| `<hv_paging::mem::direct::DirectMem as TableMem>::read` | `crates/hv-paging/src/mem/direct.rs` | An atomic 8-byte load of an entry of a table that the memory holds, at the frame's address plus the offset: assumes that it returns the entry that the contents hold | Review; host test `mem::tests::direct_mem_reaches_each_frame_at_its_offset`: reads return what writes stored, in the first and the last entry of a frame, and an entry that nothing wrote reads as the buffer holds it |
| `<hv_paging::mem::direct::DirectMem as TableMem>::write` | `crates/hv-paging/src/mem/direct.rs` | An atomic 8-byte store of an entry with release ordering, so that hardware walks see either the old entry or the new one, and a load that reads a link to a table also reads the entries stored before it: assumes that the frame then holds what the contents say. Ghost bookkeeping: it records the new contents in the memory's history, which no executable code reads | Review; host test `mem::tests::direct_mem_reaches_each_frame_at_its_offset`: a raw view of the buffer shows each stored entry at its frame's address plus the offset |
| `<hv_paging::mem::direct::DirectMem as TableMem>::adopt` | `crates/hv-paging/src/mem/direct.rs` | Takes a frame over without touching it: assumes only that it holds 512 entries, whatever they are (the page-table engine clears every table it adopts). Ghost bookkeeping: it records the new contents in the memory's history, which no executable code reads | Review; host test `mem::tests::direct_mem_reaches_each_frame_at_its_offset`: two adopted frames are then written and read at entries 0 and 511 |
| `hv_paging::mem::direct::DirectMem::loads` | `crates/hv-paging/src/mem/direct.rs` | An `unsafe fn`: its caller vouches that every frame its loads reach is RAM mapped at its address plus the offset. In hv, the CPU that walks a partition's EPT withholds its shootdown refresh, so the pool can't hand out a table that the walk may reach before it ends | Review; host test `mem::tests::direct_load_reads_through_the_same_mapping`: the loader reaches the frame that its `DirectMem` wrote, at the same offset |
| `<hv_paging::mem::direct::DirectLoad as Load>::load` | `crates/hv-paging/src/mem/direct.rs` | An atomic 8-byte load of an entry with acquire ordering, at the frame's address plus the offset, which reads the entry whole while other processors store it. It assumes nothing about the value | Review; host tests: `mem::tests::direct_load_reads_through_the_same_mapping` reads what `DirectMem::write` stored, before and after a rewrite, and hv-ept's `child::tests::allows_says_whether_the_ept_grants_an_access` and `allows_walks_both_forms_of_a_large_page` walk children's EPTs through it after map, protect, and unmap |
| `hv_iommu::regs::Mmio` | `crates/hv-iommu/src/regs.rs` | `Mmio`'s constructor and offset check (`#[verifier::external]`): it takes the base where hv maps a VT-d unit's first 4-KByte page (`WINDOW`) uncached, and an access panics unless its register is aligned to its size and lies in that page | Review against VT-d §8.3 and §11.2; host tests; QEMU scenarios once hv maps the units |
| `<hv_iommu::regs::Mmio as Bus>` | `crates/hv-iommu/src/regs.rs` | The `Bus` that the wrappers below use on hardware (`#[verifier::external]`): volatile 32- and 64-bit accesses to the unit's registers, through `Mmio`'s offset check. `Bus` is sealed: only `Mmio` and the simulated unit of host tests implement it | Review against VT-d §8.3 and §11.2; host tests; QEMU scenarios once hv maps the units |
| `hv_iommu::regs::Regs::new` | `crates/hv-iommu/src/regs.rs` | Takes a unit over: assumes that firmware hands it over with no command in progress, and keeps GSTS_REG's enables for hv's commands to repeat | Review against VT-d §11.4.4 and §11.4.5; host tests with a simulated unit |
| `hv_iommu::regs::Regs::ver` | `crates/hv-iommu/src/regs.rs` | Reads VER_REG, the model's version register | Review against VT-d §11.4.1; host tests |
| `hv_iommu::regs::Regs::cap` | `crates/hv-iommu/src/regs.rs` | Reads CAP_REG, the model's capability register | Review against VT-d §11.4.2; host tests |
| `hv_iommu::regs::Regs::ecap` | `crates/hv-iommu/src/regs.rs` | Reads ECAP_REG, the model's extended capability register | Review against VT-d §11.4.3; host tests |
| `hv_iommu::regs::Regs::status` | `crates/hv-iommu/src/regs.rs` | Reads GSTS_REG: TES and RTPS report the model's state, which may progress as `regs::spec::progress` allows | Review against VT-d §11.4.5; host tests |
| `hv_iommu::regs::Regs::set_rtaddr` | `crates/hv-iommu/src/regs.rs` | Writes RTADDR_REG with a 4-KByte-aligned root table and TTM = 00b (legacy mode), when no "set root table pointer" is in progress | Review against VT-d §11.4.6; host tests |
| `hv_iommu::regs::Regs::set_root_table_pointer` | `crates/hv-iommu/src/regs.rs` | Writes GCMD_REG with SRTP and the current enables, with no command in progress: RTPS clears until the unit latches RTADDR_REG | Review against VT-d §11.4.4 and §11.4.5; host tests |
| `hv_iommu::regs::Regs::set_te` | `crates/hv-iommu/src/regs.rs` | Writes GCMD_REG with TE set and the other enables unchanged, with no command in progress | Review against VT-d §11.4.4; host tests |
| `hv_iommu::regs::Regs::fault_status` | `crates/hv-iommu/src/regs.rs` | Reads FSTS_REG, which has no side effect and leaves the model's state alone | Review against VT-d §11.4.9; host tests with a simulated unit |
| `hv_iommu::regs::Regs::fault_record` | `crates/hv-iommu/src/regs.rs` | Reads one of the 128-bit fault-recording registers that the unit's CAP_REG locates (FRO and NFR, `fault::spec::record`), in the register page that hv maps, as two 64-bit reads without side effects, the high half first: the unit sets F, in the high half, once it has filled the record, and leaves the record alone while F is set, so the low half read after a set F is the same fault's | Review against VT-d §11.4.2 and §11.4.14; host tests with a simulated unit |
| `hv_iommu::regs::Regs::clear_fault` | `crates/hv-iommu/src/regs.rs` | Writes 1 to the F bit (bit 127) of one of the fault-recording registers that the unit's CAP_REG locates (`fault::spec::record`), which clears only that record and leaves the model's state alone | Review against VT-d §7.1.3, §11.4.2, and §11.4.14; host tests with a simulated unit |
| `hv_iommu::regs::Regs::clear_overflow` | `crates/hv-iommu/src/regs.rs` | Writes FSTS_REG with only PFO set, which clears PFO alone (its other write-1-to-clear bits are written 0) and leaves the model's state alone | Review against VT-d §11.4.9; host tests with a simulated unit |

### hvloader (the UEFI phase)

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| hvloader | `hvloader/`, `crates/hvloader-core/` | Unverified UEFI glue (PLAN.md §6.3). hv assumes that it loads what `hv.toml` names, reserves hv's memory, builds the entry page tables, and hands over a BootInfo as `hv_abi::boot` describes; hv still validates BootInfo in verified code before it relies on it. Before any other allocation, it claims the persistent log region at the address that its UEFI variable `HvPersistentLog` keeps, or at a new one that it saves there, and never writes to the region; hv treats the region's contents as untrusted | Review; `hvloader-core`'s host tests, among them the variable's checks; and `boot-smoke`, in which hvloader claims the persistent log region, loads the files that `hv.toml` names, and enters hv, which gets a BootInfo of the expected version and reads the command line back through it (of the other payloads, it reports only the addresses and sizes) |

### Output-only console drivers

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_console::serial::init` | `crates/hv-console/src/serial.rs` | Port I/O to a 16550 UART's registers: 115200 baud, 8N1, FIFOs on, interrupts off | Review against the 16550 register set; boot-smoke, which checks hv's serial log |
| `hv_console::serial::write` | `crates/hv-console/src/serial.rs` | Port I/O: sends bytes through the transmit register, polling the line status a bounded number of times; it reads nothing else | boot-smoke checks hv's serial log |
| `hv_console::serial::put` | `crates/hv-console/src/serial.rs` | Port I/O (`#[verifier::external]`), `write`'s helper: polls the line status a bounded number of times, then writes one byte to the transmit register | Review against the 16550 register set; boot-smoke, which checks hv's serial log |
| `hv_console::gop::Gop` | `crates/hv-console/src/gop.rs` | The console's methods (`#[verifier::external]`): write pixels with volatile stores through raw pointers into the framebuffer that GOP reported, after checking that its scan lines fit; read it, with volatile loads, only to scroll | Host tests on an in-memory framebuffer with guard pixels past its end; boot-smoke draws hv's log |
| `<hv_mm::table::build::Range as fmt::Display>` | `crates/hv-mm/src/table/build.rs` | Formatting for hv's log (`#[verifier::external]`, since Verus has no model of `core::fmt`): writes a frame range as the physical addresses it spans, and changes no state | Review; output only, and nothing that hv decides depends on it |
| `<hv_mm::table::build::Refusal as fmt::Display>` | `crates/hv-mm/src/table/build.rs` | Formatting for hv's log (`#[verifier::external]`): says why the frame table refuses the memory map, with `Range`'s formatting, and changes no state | Review; output only: hv refuses to start whatever it writes |

### Hardware models

The models in `hv-hwspec`, and the register layouts that hv's drivers decode, reviewed against the Intel manuals.
Entries name a model's module (for example `hv_hwspec::paging`), not its individual items.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_hwspec::bits` | `crates/hv-hwspec/src/bits.rs` | The bit-range notation that the models transcribe the specifications' formats in: `mask(hi, lo)`, `bit`, and `bits` are assumed to select exactly bits `hi:lo` | Review against the SDM's and the VT-d specification's notation; `bits::proofs` evaluates the address-field masks |
| `hv_hwspec::addr` | `crates/hv-hwspec/src/addr.rs` | The translation models' vocabulary: address kinds and frame numbers, page sizes, memory as walks read it (one 64-bit value per 8-byte-aligned address), and permissions that a hierarchical translation ANDs across the entries it uses | Review against SDM Vol. 3A §5.1.4, §5.5.4, and §5.6, Vol. 3C §31.3.1 and §31.3.3.2, and VT-d §3.2; `addr::proofs` evaluates the page sizes |
| `hv_hwspec::table` | `crates/hv-hwspec/src/table.rs` | How paging, EPT, and VT-d second-stage translation index their 4-KByte tables of 512 entries: 9 address bits per level above the page offset | Review against SDM Vol. 3A §5.2 and §5.5.4, Vol. 3C §31.3.2, and VT-d §3.7 |
| `hv_hwspec::paging` | `crates/hv-hwspec/src/paging.rs` | 4-level and 5-level paging: canonical addresses, entry formats and reserved bits, the walk, access rights, and the accessed and dirty updates. Assumes that HLAT paging and shadow stacks are off, as hv keeps them; `hv_hwspec::pkeys` adds protection keys; linear-address pre-processing (LAM, LASS), which comes before paging, is left out | Review against SDM Vol. 3A §5.5 to §5.8, Tables 5-14 to 5-20, and §5.10.2.2, case by case for the access rights of §5.6.1; `paging::proofs` shows that accessed and dirty updates never change a translation |
| `hv_hwspec::paging32` | `crates/hv-hwspec/src/paging32.rs` | 32-bit paging: 4-byte entries in little-endian memory, the walk, and 4-MByte pages with PSE-36; the access rights are `paging`'s, without execute-disable. Assumes that the processor supports the PAT, as every processor with VMX does | Review against SDM Vol. 3A §5.3, Tables 5-3 to 5-6, and §5.1.4, and against `Translate_With_32Bit_Paging` in Intel's executable SDM preview (intel.github.io/SDM); `paging32::proofs` shows that 4-MByte pages are aligned and lie below 2^M |
| `hv_hwspec::pae` | `crates/hv-hwspec/src/pae.rs` | PAE paging: translation through the PDPTE registers rather than the PDPT in memory, the reserved bits of PDPTEs, PDEs, and PTEs, and the walk; the access rights are `paging`'s | Review against SDM Vol. 3A §5.4 and Tables 5-7 to 5-11, Vol. 3C §29.3.1.6, and `Translate_With_PAE_Paging` in Intel's executable SDM preview; `pae::proofs` shows that entries without reserved bits stay below 2^MAXPHYADDR |
| `hv_hwspec::pkeys` | `crates/hv-hwspec/src/pkeys.rs` | Protection keys: the key of a translation selects access-disable and write-disable bits in PKRU for user-mode addresses and in IA32_PKRS for supervisor-mode ones, which restrict data accesses but never instruction fetches | Review against SDM Vol. 3A §5.6.2 and `Check_Protection_Key_Access_Violation` in Intel's executable SDM preview |
| `hv_hwspec::linear` | `crates/hv-hwspec/src/linear.rs` | Translation in every paging mode: the mode that CR0.PG, CR4.PAE, IA32_EFER.LME, and CR4.LA57 select, the controls each mode takes from CR0, CR4, and IA32_EFER, untranslated 32-bit linear addresses with paging off, and access rights everywhere, with protection keys only in 4-level and 5-level paging. Linear-address pre-processing (LAM, LASS) is left out | Review against SDM Vol. 3A §5.1, Table 5-1, and §5.6, and `Translate` and `Translate_Linear_To_Physical` in Intel's executable SDM preview |
| `hv_hwspec::fetch` | `crates/hv-hwspec/src/fetch.rs` | The linear address of each instruction byte: RIP plus the byte's index in 64-bit mode, and otherwise CS.base plus that offset, truncated to 32 bits, with a fault beyond CS.limit | Review against SDM Vol. 3A §3.2.4 and §3.4, and `Mem_Fetch`, `Compute_Linear_Address`, and `Is_Segment_Limit_Violation` in Intel's executable SDM preview |
| `hv_hwspec::ept` | `crates/hv-hwspec/src/ept.rs` | The EPT walk: entry formats, misconfigurations, permissions, and memory-type fields, for 4-level and 5-level EPT. Assumes that EPT accessed and dirty flags and supervisor shadow-stack control (EPTP bits 6 and 7), mode-based execute control, EPT paging-write control, sub-page write permissions, guest-paging verification, and #VE are off, so that the processor never writes EPT entries | Review against SDM Vol. 3C §31.3.2, §31.3.3, Tables 31-1 to 31-7, Table 27-9, and Appendix A.10; `ept::proofs` shows that a walk depends only on the entries it reads |
| `hv_hwspec::memtype` | `crates/hv-hwspec/src/memtype.rs` | Memory types: the MTRR, PAT, and EPT encodings, the fixed, variable, and default MTRRs (with the overlaps that the SDM leaves undefined), how the MTRR or EPT type combines with the PAT type, and the types of EPT-translated accesses and of EPT paging structures. Assumes normal caching (CR0.CD = 0), except where the EPT types handle CR0.CD = 1. SMRRs and the other range registers are left out | Review against SDM Vol. 3A §14.11, §14.12, and Tables 14-7 to 14-11 (Table 14-7 entry by entry), and Vol. 3C §31.3.7 and Table 27-9; `memtype::proofs` shows that, with CR0.CD = 0, EPT with IPAT clear keeps the PAT's effect |
| `hv_hwspec::vtd` | `crates/hv-hwspec/src/vtd.rs` | VT-d DMA remapping in legacy mode for requests without PASID: root and context entries, second-stage and pass-through translation, the interrupt address range, what a request does, and how a unit's DMAR entry and its VER_REG, CAP_REG, and ECAP_REG report its capabilities. Assumes legacy mode (RTADDR_REG.TTM = 00b), SSIRWE = 0, CM = 0, and RWBF = 0, which hv must check at boot | Review against VT-d §3.4.2, §3.7, §3.9, §3.15, §8.1, §9.1, §9.3, §11.4.1 to §11.4.3, and Tables 30 and 41 to 47; `vtd::proofs` decodes the registers of QEMU's unit |
| `hv_hwspec::tlb` | `crates/hv-hwspec/src/tlb.rs` | The ghost TLB: the guest-physical and combined mappings that a processor may cache (at any time, from walks or from cached entries) and use (only with its current EPTRTA and VPID), its evictions, and what INVEPT, INVVPID, and VM entries and exits guarantee to invalidate | Review against SDM Vol. 3A §5.10.2 and §5.10.3, Vol. 3C §31.4, and the INVEPT and INVVPID instruction references; `tlb::proofs` shows that fresh cached mappings translate as walks do, which tags invalidation cleans, and that fresh caches give only fresh accesses |
| `hv_hwspec::iotlb` | `crates/hv-hwspec/src/iotlb.rs` | The VT-d translation caches: the context-cache, the IOTLB (fractured entries included), and the second-stage paging-structure caches, with their source-id and domain-id tags; pending requests; and what context-cache invalidation, IOTLB invalidation, and draining guarantee. Draining follows the unit's version and the invalidation's hints: a unit with VER_REG major version 2 or later always drains, and an older one drains reads and writes only when DR and DW ask and CAP_REG reports DRD and DWD | Review against VT-d §6.2, §6.5.1 to §6.5.4, §11.4.1, §11.4.2, and Tables 17 to 23; `iotlb::proofs` shows when invalidation leaves translation to memory, that fills keep fresh caches fresh, and that fresh caches give only the accesses that memory allows |
| `hv_hwspec::vmx::caps` | `crates/hv-hwspec/src/vmx/caps.rs` | The capabilities that VM entry checks against, which hv reads at boot: the VMX capability MSRs, MAXPHYADDR less TME's key-ID bits, the linear-address width, and CPUID features, with the checks that depend on them alone. Which IA32_DEBUGCTL bits are supported is model-specific, so hv must supply a conservative `debugctl_supported` | Review against SDM Vol. 3D Appendix A, Vol. 3A §2.2.1, §2.5, §4.5, and §5.5.1, and Vol. 3C §29.2.1, §29.2.2, and §29.3.1.1 |
| `hv_hwspec::vmx::controls` | `crates/hv-hwspec/src/vmx/controls.rs` | The VMX control fields and their bit positions; the modeled subset of the controls, outside of which hv sets nothing; and the VM-entry checks on the control vectors, the VM-execution and VM-exit controls, the EPT pointer, and event injection | Review against SDM Vol. 3C §27.6 to §27.8, Tables 27-5 to 27-18, and §29.2.1, and Vol. 3D A.3 to A.6 and A.10, each modeled control against every check that names it |
| `hv_hwspec::vmx::host` | `crates/hv-hwspec/src/vmx/host.rs` | The host-state area and the VM-entry checks on it, for VM entries from 64-bit mode | Review against SDM Vol. 3C §27.5 and §29.2.2 to §29.2.4 |
| `hv_hwspec::vmx::guest` | `crates/hv-hwspec/src/vmx/guest.rs` | The guest-state area and the VM-entry checks on its control registers, MSRs, segment and descriptor-table registers, RIP and RFLAGS, non-register state, and PDPTEs, applied to guest-settable state as the hardware applies them. FRED and shadow VMCSs are left out | Review against SDM Vol. 3C §27.4, Tables 27-2 to 27-4, and §29.3.1.1 to §29.3.1.6, and Vol. 3A §5.4.1 |
| `hv_hwspec::vmx::entry` | `crates/hv-hwspec/src/vmx/entry.rs` | `vm_entry_checks_pass`, the VM-entry checks as a whole, which T8 is stated with, for VM entries in 64-bit mode at CPL 0 outside SMM and SEAM, without blocking by MOV SS, and with a current VMCS that isn't a shadow VMCS. Assumed sound in one direction: such a VMCS that passes the modeled checks passes the hardware's | Review against SDM Vol. 3C §29.1 to §29.3 |
| `hv_hwspec::vmx::exits` | `crates/hv-hwspec/src/vmx/exits.rs` | Which RDMSR, WRMSR, IN, INS, OUT, OUTS, and control-register accesses cause VM exits in VMX non-root operation: the MSR and I/O bitmaps, their layouts, and the controls that select them, and the CR0 and CR4 guest/host masks and read shadows and the CR3 and CR8 controls, for executions that pass the checks that have priority over VM exits; what CR0 and CR4 reads and writes that don't exit return, change, and fault on; and, for the modeled controls, which other instructions exit unconditionally, through their controls, or through the XSS-exiting and ENCLS-exiting bitmaps, and which raise #UD because the controls that enable them are 0 | Review against SDM Vol. 3C §27.6.4, §27.6.6, §27.6.7, §27.6.9, §27.6.16, §28.1.1 to §28.1.3, §28.2, and §28.3, and the ENCLS reference (Vol. 3D §41.2); `vmx::exits::proofs` shows that the bitmaps tile their pages, that the masks and shadows read back what the guest wrote, which unmodeled controls the modeled ones keep 0, and that an all-ones ENCLS-exiting bitmap makes every ENCLS exit |
| `hv_hwspec::vmx::exit_info` | `crates/hv-hwspec/src/vmx/exit_info.rs` | What a VM exit reports: the basic exit reasons that the modeled VMCS configurations allow, VM-entry failures, the exit qualifications of debug exceptions, control-register accesses, MOV DR, I/O instructions, and EPT violations, the interruption and IDT-vectoring information, and the meaning of the saved RIP and the instruction length for instruction-caused VM exits | Review against SDM Vol. 3C §27.9, §30.1, §30.2, and §30.3.3, and Appendix C, bit by bit for each decoded field |
| `hv_hwspec::cr` | `crates/hv-hwspec/src/cr.rs` | Writes to CR0, CR4, and XCR0 at CPL 0: which MOV-to-CR0, MOV-to-CR4, and XSETBV executions fault, what MOV to CR0 leaves in CR0 and IA32_EFER.LMA, also under a CR0 guest/host mask in VMX non-root operation, and which CR4 bits each CPUID feature makes available. Leaves out PAE paging's PDPTE checks, the conditions of SMXE in SMX operation and of KL, PKS, UINTR, LASS, LAM_SUP, and FRED beyond their reserved bits, the XCR0 state components after AMX's, and TLB invalidation | Review against SDM Vol. 3A §2.5, §2.6, and §12.8.5, Vol. 3C §28.3, Vol. 1 §13.3, and the MOV CR and XSETBV references, condition by condition; `cr::proofs` shows that writes that don't fault leave CR0 consistent, what a guest reads back after writing CR0 without a VM exit, and that Linux's usual CR0 and XCR0 values pass |
| `hv_hwspec::apic` | `crates/hv-hwspec/src/apic.rs` | x2APIC IPIs: the ICR fields and reserved bits, the delivery modes, which local APICs an IPI addresses, and what an accepted IPI does in VMX root and non-root operation, including blocking by NMI and virtual NMIs. xAPIC mode, lowest-priority delivery, and SMIs are left out. The model keeps the architectural INIT VM exit; under the nested VT-x setup that docs/nested-probe.md tested (QEMU with WHPX), INIT IPIs to a CPU that runs a guest were dropped instead, so hv doesn't rely on INIT exits there, a limitation of that deployment | Review against SDM Vol. 3A §13.6, §13.12.1.3, §13.12.9, and §13.12.10, and Vol. 3C §26.8, §28.2, and Tables 27-3 and 27-5 |
| `hv_hwspec::msr` | `crates/hv-hwspec/src/msr.rs` | When WRMSR to the MSRs whose writes hv checks raises #GP: IA32_APIC_BASE's reserved bits, its modes and the transitions between them, and the x2APIC lock (IA32_XAPIC_DISABLE_STATUS), and IA32_XSS without XSAVES or with unsupported bits | Review against SDM Vol. 3A §13.4.4 and §13.12.5, Vol. 1 §13.3, and Vol. 4 Table 2-2; `msr::proofs` shows that a locked x2APIC stays in x2APIC mode |
| `hv_hwspec::regs` | `crates/hv-hwspec/src/regs.rs` | Which registers a VM entry loads, which a VM exit saves and overwrites, and which neither touches, so that software must switch them (T6), for the modeled controls. A register that a transition changes only in part counts as untouched; a segment register's value leaves out the fields of an unusable segment, which transitions may leave undefined and software can't observe; and a save counts only where the control settings guarantee it | Review against SDM Vol. 3C §29.3.2, §30.3, §30.5, and Table 27-14, and the MSR indices in SDM Vol. 4 |
| `hv_hwspec::init` | `crates/hv-hwspec/src/init.rs` | The processor state after INIT and after a SIPI: the value that INIT gives each register or that it keeps, with the LDTR and TR attribute types, MPX's BNDCSR state component, the shadow-stack pointer, and the CET MSRs left open, since the SDM doesn't give them; that an AP waits for a SIPI after INIT and the BSP doesn't; and the real-mode start (CS and RIP) that a SIPI gives. The local APIC's registers after INIT aren't modeled | Review against SDM Vol. 3A §12.1, Table 12-1 row by row, §11.4, §13.4.7.3, and §13.12.5.1; `init::proofs` shows that INIT is idempotent and overwrites what a SIPI sets |
| `hv_iommu::caps::spec` | `crates/hv-iommu/src/caps/spec.rs` | Where CAP_REG and ECAP_REG hold RWBF, CM, QI, FRO, and NFR, the capabilities that hv reads besides those of the model's `vtd_caps` (FRO and NFR locate the fault-recording registers); `Caps::new` proves that its view is `hv_hwspec::vtd::vtd_caps`. `supported`, hv's requirements, is a definition, not an assumption | Review against VT-d §11.4.2 and §11.4.3; host tests decode the registers of QEMU's intel-iommu |
| `hv_iommu::regs::spec` | `crates/hv-iommu/src/regs/spec.rs` | How a unit's command interface changes on its own between hv's accesses (`progress`): a command in progress may complete, a completed "set root table pointer" latches RTADDR_REG as the root table the unit translates with, and TES follows TE | Review against VT-d §11.4.4 to §11.4.6; host tests with a simulated unit |
| `hv_iommu::descriptor::spec` | `crates/hv-iommu/src/descriptor/spec.rs` | The layout of the invalidation descriptors that hv submits (`decode`): global context-cache invalidations, global and domain-selective IOTLB invalidations with their drain hints, and invalidation waits with a status write, as the model's `ContextInvalidation`, `IotlbInvalidation`, and `DrainHints` | Review against VT-d §6.5.2.1, §6.5.2.3, and §6.5.2.8; host tests encode each descriptor |

### Linker layout

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| hv's linker layout | `hv/linker.ld` | Links hv, built with `-C relocation-model=static`, as an `ET_EXEC` at fixed addresses from `0xffffffff80000000`, where the kernel code model expects it, with one page-aligned `PT_LOAD` segment per permission: code `R X`, read-only data `R`, and data and bss `R W`, between the symbols `__hv_start` and `__hv_end` (page-aligned), with `__rodata_start` and `__data_start` where the read-only data and the data start, the fixup table (pairs of 8-byte addresses, from every `.hv_fixup` input) at the end of the read-only data, between `__hv_fixup_start` and `__hv_fixup_end`, and the boot stack's section last, at `__boot_stack`, above a guard page at `__stack_guard`. hvloader and hv's page tables assume that layout | Review; a check of the linked image's ELF headers (an `ET_EXEC` whose first `PT_LOAD` segment starts at `0xffffffff80000000` and holds the entry point); hvloader's ELF validation, which rejects images whose segments aren't page aligned or overlap, or whose entry point isn't in code; and `boot-smoke`, which runs hv at its link addresses |

### Root-side software

`hvdrv`, `libhv`, `hvctl`, and OpenVMM: trusted by the children, not verified. Entries name components, not items.

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hvdrv` | `root/hvdrv` | The root kernel's driver, and hv's only caller: it hands hv the frames of child RAM, run pages, and deposits, and it runs the VPs. Children trust the root ([threat model](threat-model.md)) | Review; builds without warnings under the kernel's clippy lints, and host unit tests, in every `hvdrv-kmod` build; load tests on the root disk ([hvdrv](hvdrv.md)) |
| `libhv` | `root/libhv` | The VMMs' library over `/dev/hv`: `hvctl`, `hv-testvmm` and OpenVMM's `virt_hv` make their requests to hvdrv through it, and it maps the VPs' run pages and decodes the exits that hv reports there. Children trust the root ([threat model](threat-model.md)) | Review; clippy without warnings, and tests against an in-memory fake of hvdrv and hv, in CI; the same tests with OpenVMM's Rust 1.97.1; the `child-payload` scenario on the root disk ([root software](architecture/root-software.md)) |
| `hvctl` | `root/hvctl` | The root's partition manager: it installs each child's manifest in `/etc/hv/partitions`, and starts, stops, pauses, resumes, and destroys the child's VMM through the partition's `hv-partition@.service` unit. Children trust the root ([threat model](threat-model.md)) | Review; clippy without warnings, and unit tests, in CI; the `child-payload` scenario takes a child through its whole lifecycle on the root disk ([hvctl](hvctl.md)) |

### Library specifications

`assume_specification` entries for Rust `core` and `alloc` items, and external type specifications.

hv-abi is plain Rust, so `hv-abi-verus` specifies its types for Verus (see that crate's docs). The specifications are
transparent: Verus sees a type's fields, and accepts such a specification only if they're all public, so it assumes
nothing about the type beyond what safe Rust allows on it. They live in private `spec` modules that exist only in
Verus builds (`cfg(verus_keep_ghost)`): Verus applies them to the types that they specify, so no code names them.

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
| `hv_abi_verus::hypercall::spec::ExControl` | `crates/hv-abi-verus/src/hypercall/spec.rs` | Makes hv-abi's `hypercall::Control` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::hypercall::spec::ExCallResult` | `crates/hv-abi-verus/src/hypercall/spec.rs` | Makes hv-abi's `hypercall::CallResult` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::hypercall::spec::ExStatus` | `crates/hv-abi-verus/src/hypercall/spec.rs` | Makes hv-abi's `hypercall::Status` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::hypercall::spec::ExCallCode` | `crates/hv-abi-verus/src/hypercall/spec.rs` | Makes hv-abi's `hypercall::CallCode` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::partition::spec::ExPartitionId` | `crates/hv-abi-verus/src/partition/spec.rs` | Makes hv-abi's `partition::PartitionId` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::partition::spec::ExProperty` | `crates/hv-abi-verus/src/partition/spec.rs` | Makes hv-abi's `partition::Property` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::partition::spec::ExCreatePartitionInput` | `crates/hv-abi-verus/src/partition/spec.rs` | Makes hv-abi's `partition::CreatePartitionInput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::partition::spec::ExCreatePartitionOutput` | `crates/hv-abi-verus/src/partition/spec.rs` | Makes hv-abi's `partition::CreatePartitionOutput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::partition::spec::ExGetPropertyInput` | `crates/hv-abi-verus/src/partition/spec.rs` | Makes hv-abi's `partition::GetPropertyInput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::partition::spec::ExSetPropertyInput` | `crates/hv-abi-verus/src/partition/spec.rs` | Makes hv-abi's `partition::SetPropertyInput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::partition::spec::ExPropertyOutput` | `crates/hv-abi-verus/src/partition/spec.rs` | Makes hv-abi's `partition::PropertyOutput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::memory::spec::ExDepositHeader` | `crates/hv-abi-verus/src/memory/spec.rs` | Makes hv-abi's `memory::DepositHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::memory::spec::ExWithdrawHeader` | `crates/hv-abi-verus/src/memory/spec.rs` | Makes hv-abi's `memory::WithdrawHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::memory::spec::ExGpaPagesHeader` | `crates/hv-abi-verus/src/memory/spec.rs` | Makes hv-abi's `memory::GpaPagesHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::memory::spec::ExAccess` | `crates/hv-abi-verus/src/memory/spec.rs` | Makes hv-abi's `memory::Access` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::memory::spec::ExGpaMapping` | `crates/hv-abi-verus/src/memory/spec.rs` | Makes hv-abi's `memory::GpaMapping` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::vp::spec::ExVpIndex` | `crates/hv-abi-verus/src/vp/spec.rs` | Makes hv-abi's `vp::VpIndex` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::vp::spec::ExCreateVpInput` | `crates/hv-abi-verus/src/vp/spec.rs` | Makes hv-abi's `vp::CreateVpInput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::vp::spec::ExDispatchOutcome` | `crates/hv-abi-verus/src/vp/spec.rs` | Makes hv-abi's `vp::DispatchOutcome` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::vp::spec::ExVpRegistersHeader` | `crates/hv-abi-verus/src/vp/spec.rs` | Makes hv-abi's `vp::VpRegistersHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::vp::spec::ExStateType` | `crates/hv-abi-verus/src/vp/spec.rs` | Makes hv-abi's `vp::StateType` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::vp::spec::ExVpStateHeader` | `crates/hv-abi-verus/src/vp/spec.rs` | Makes hv-abi's `vp::VpStateHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::vp::spec::ExVpStateOutput` | `crates/hv-abi-verus/src/vp/spec.rs` | Makes hv-abi's `vp::VpStateOutput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::register::spec::ExRegisterName` | `crates/hv-abi-verus/src/register/spec.rs` | Makes hv-abi's `register::RegisterName` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::register::spec::ExRegisterAssoc` | `crates/hv-abi-verus/src/register/spec.rs` | Makes hv-abi's `register::RegisterAssoc` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::register::spec::ExSegmentRegister` | `crates/hv-abi-verus/src/register/spec.rs` | Makes hv-abi's `register::SegmentRegister` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::register::spec::ExTableRegister` | `crates/hv-abi-verus/src/register/spec.rs` | Makes hv-abi's `register::TableRegister` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::register::spec::ExPendingInterruption` | `crates/hv-abi-verus/src/register/spec.rs` | Makes hv-abi's `register::PendingInterruption` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::register::spec::ExInterruptState` | `crates/hv-abi-verus/src/register/spec.rs` | Makes hv-abi's `register::InterruptState` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::register::spec::ExPendingException` | `crates/hv-abi-verus/src/register/spec.rs` | Makes hv-abi's `register::PendingException` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::event::spec::ExTranslateGvaInput` | `crates/hv-abi-verus/src/event/spec.rs` | Makes hv-abi's `event::TranslateGvaInput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::event::spec::ExTranslateFlags` | `crates/hv-abi-verus/src/event/spec.rs` | Makes hv-abi's `event::TranslateFlags` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::event::spec::ExTranslateGvaOutput` | `crates/hv-abi-verus/src/event/spec.rs` | Makes hv-abi's `event::TranslateGvaOutput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::event::spec::ExTranslateResult` | `crates/hv-abi-verus/src/event/spec.rs` | Makes hv-abi's `event::TranslateResult` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::event::spec::ExAssertInterruptInput` | `crates/hv-abi-verus/src/event/spec.rs` | Makes hv-abi's `event::AssertInterruptInput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::event::spec::ExInterruptType` | `crates/hv-abi-verus/src/event/spec.rs` | Makes hv-abi's `event::InterruptType` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::policy::spec::ExSupportedCpuidHeader` | `crates/hv-abi-verus/src/policy/spec.rs` | Makes hv-abi's `policy::SupportedCpuidHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::policy::spec::ExCpuidQuery` | `crates/hv-abi-verus/src/policy/spec.rs` | Makes hv-abi's `policy::CpuidQuery` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::policy::spec::ExCpuidResult` | `crates/hv-abi-verus/src/policy/spec.rs` | Makes hv-abi's `policy::CpuidResult` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::policy::spec::ExVpCpuidHeader` | `crates/hv-abi-verus/src/policy/spec.rs` | Makes hv-abi's `policy::VpCpuidHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::policy::spec::ExCpuidEntry` | `crates/hv-abi-verus/src/policy/spec.rs` | Makes hv-abi's `policy::CpuidEntry` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::policy::spec::ExMsrPolicyHeader` | `crates/hv-abi-verus/src/policy/spec.rs` | Makes hv-abi's `policy::MsrPolicyHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::policy::spec::ExMsrRange` | `crates/hv-abi-verus/src/policy/spec.rs` | Makes hv-abi's `policy::MsrRange` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::diag::spec::ExLogReadInput` | `crates/hv-abi-verus/src/diag/spec.rs` | Makes hv-abi's `diag::LogReadInput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::diag::spec::ExLogReadHeader` | `crates/hv-abi-verus/src/diag/spec.rs` | Makes hv-abi's `diag::LogReadHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::diag::spec::ExStatsInput` | `crates/hv-abi-verus/src/diag/spec.rs` | Makes hv-abi's `diag::StatsInput` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::diag::spec::ExStatsScope` | `crates/hv-abi-verus/src/diag/spec.rs` | Makes hv-abi's `diag::StatsScope` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::diag::spec::ExHvStats` | `crates/hv-abi-verus/src/diag/spec.rs` | Makes hv-abi's `diag::HvStats` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::diag::spec::ExPartitionStats` | `crates/hv-abi-verus/src/diag/spec.rs` | Makes hv-abi's `diag::PartitionStats` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::diag::spec::ExVpStats` | `crates/hv-abi-verus/src/diag/spec.rs` | Makes hv-abi's `diag::VpStats` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::discovery::spec::ExFeatures` | `crates/hv-abi-verus/src/discovery/spec.rs` | Makes hv-abi's `discovery::Features` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::discovery::spec::ExPrivileges` | `crates/hv-abi-verus/src/discovery/spec.rs` | Makes hv-abi's `discovery::Privileges` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExMessage` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::Message` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExMessageHeader` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::MessageHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExMessageType` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::MessageType` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExInterceptHeader` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::InterceptHeader` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExAccessType` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::AccessType` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExExecutionState` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::ExecutionState` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExIoPortIntercept` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::IoPortIntercept` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExMemoryIntercept` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::MemoryIntercept` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExMsrIntercept` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::MsrIntercept` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExHypercallIntercept` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::HypercallIntercept` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExInterruptionDeliverable` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::InterruptionDeliverable` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::message::spec::ExInvalidVpRegister` | `crates/hv-abi-verus/src/message/spec.rs` | Makes hv-abi's `message::InvalidVpRegister` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::run_page::spec::ExControlPage` | `crates/hv-abi-verus/src/run_page/spec.rs` | Makes hv-abi's `run_page::ControlPage` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
| `hv_abi_verus::run_page::spec::ExRegisterPage` | `crates/hv-abi-verus/src/run_page/spec.rs` | Makes hv-abi's `run_page::RegisterPage` usable in verified code, as plain data | Transparent: Verus takes the public fields from the type's definition |
