# Boot

Plan: §4.2, with details from the `uefi-loader`, `hv-early`, `vtd-iommu`, `acpi-root-view`, and
`linux-direct-boot` entries in §9.4.

hv boots from UEFI, takes over every CPU, and then starts the Azure Linux root directly through the Linux boot
protocol. No firmware code runs after the hand-off, and the root gets no UEFI runtime services.

## Components

| Component | Role in boot | Assurance |
|---|---|---|
| hvloader | UEFI application: loads hv, the root kernel, its initramfs, and its command line; allocates hv's memory; collects platform data; exits boot services; jumps to hv | Trusted |
| hv early boot | Validates BootInfo, parses ACPI, enables VT-d, builds its own page tables and IDT, starts the consoles and the APs, enables VMX | Verified, apart from the trusted base: entry assembly, the AP trampoline, instruction wrappers, console output |
| Root construction | Builds the root partition: identity EPT, ACPI view, Linux boot parameters | Verified |
| Root kernel | Azure Linux 4 (`kernel-hv`) with its dracut initramfs; mounts the root filesystem from disk | Root software |

## End-to-end sequence

```mermaid
sequenceDiagram
    autonumber
    participant FW as UEFI firmware
    participant L as hvloader
    participant B as hv on the BSP
    participant IO as VT-d units
    participant A as hv on each AP
    participant R as Root Linux
    FW->>L: start from the ESP
    Note over L: load hv, the kernel, the initramfs, and the command line<br/>allocate hv memory, with an AP trampoline page below 1 MiB<br/>collect the memory map, RSDP, SMBIOS, and GOP mode<br/>build the entry page tables
    L->>FW: ExitBootServices
    L->>B: jump to hv with BootInfo
    Note over B: own stack, GDT, TSS, and IDT<br/>consoles and log ring
    Note over B: validate BootInfo, parse ACPI (DMAR first)<br/>reserve RMRR and ACPI regions
    B->>IO: root identity domain on every DRHD (or take over firmware's VT-d)
    Note over B,IO: from here on, hv's memory is DMA-protected
    Note over B: own page tables
    B->>A: INIT-SIPI-SIPI through the trampoline
    Note over A: per-CPU setup, VMXON
    Note over B: VMXON, build the root partition
    B->>A: root partition ready
    Note over A: enter root vCPU i in the wait-for-SIPI state
    B->>R: enter root vCPU 0 at the Linux 64-bit entry point
    R->>A: INIT-SIPI-SIPI through the physical LAPIC
    A->>R: root vCPU i starts at the SIPI vector
    Note over R: dracut, systemd, root filesystem,<br/>hvdrv, configured children
```

Root vCPU *i* is permanently bound to physical CPU *i*.

## VT-d first

hv parses ACPI with DMAR first and marks every RMRR and ACPI region `Reserved` before it allocates anything. It then
enables VT-d on every DRHD with the root identity domain, which leaves out hv's frames. If firmware left VT-d
enabled for pre-boot DMA protection, hv takes it over. ATS, PRI, and PASID stay disabled, and invalidations use the
queued interface, with wait descriptors that drain reads and writes. Only then does hv treat its own memory as
DMA-protected and build the structures it depends on: page tables, VMCSs.

Why this order:
- Devices can keep doing DMA after ExitBootServices. Until VT-d is up, nothing stops them from writing to hv's
  memory, so the exposed window ends before hv builds anything it relies on.
- Reserving RMRRs and ACPI regions first means hv never allocates a frame that devices or firmware still use.
- Taking over firmware's VT-d configuration, instead of turning it off and on again, never opens a DMA window.
- With ATS, PRI, and PASID off, every DMA request is translated by hv's tables: devices can't present addresses
  they translated themselves.

## The BootInfo hand-off

BootInfo is the only interface between the trusted loader and hv. It's defined by the boot protocol in the shared
ABI crate, and carries:
- the UEFI memory map, the ACPI RSDP, SMBIOS, and the GOP framebuffer mode;
- where the loader put hv, the root kernel, the initramfs, and the command line;
- hv's reserved memory, including the AP trampoline page;
- the initial page tables (an identity map plus the hv image), which hv replaces during early boot.

hv validates BootInfo in verified code before it uses it. Validation turns the record into the facts that later
proofs start from: for example, that the memory map is consistent, and that the payloads and hv's memory lie in RAM
without overlapping. The loader is trusted, but validation still guards against loader bugs and inconsistent
firmware data.

## hv's first steps

hv starts on an identity-mapped stack in loader memory, with the firmware's GDT and IDT, which live in
boot-services memory. Before it validates BootInfo, it stops depending on them, so that every later step can
report a failure: it moves to a stack in its own image; loads its own GDT, TSS, and IDT, whose gates give #DF,
NMI, and #MC stacks of their own (they can arrive on a broken stack); and starts its consoles (serial and GOP) and
the log ring, with BootInfo's console settings once its magic and version match. These tables live in hv's image,
so until VT-d is up, they're exactly as exposed to DMA as hv's code.

Until hv runs partitions, every exception is fatal. hv logs the exception, its error code, where it happened, and
the registers, then stops as after a panic. A fault while it reports one stops it at once.

## Root construction

Before the first root VM entry, hv builds:
- an **identity EPT** (guest-physical = host-physical) over all RAM except hv-owned frames, with MMIO passed
  through except the IOMMU registers;
- a **root ACPI view**: root-owned copies of the RSDP, RSDT, and XSDT without DMAR, with fixed checksums and every
  referenced pointer validated;
- the **VT-d root identity domain**, already active since the VT-d step, which leaves out hv's frames;
- the **Linux boot parameters**: an e820 map built from the frame ownership table, the command line, the initrd,
  the ACPI RSDP address, and the framebuffer description for efifb.

The root's runtime contracts (LAPIC, NMIs, memory types, CPUID, intercepts) are on the [root partition](root-partition.md) page.

## AP start: the INIT/SIPI state machine

The root starts its own APs, as on bare metal, through the physical LAPIC. hv brings each AP's root vCPU up in the
wait-for-SIPI activity state and follows a verified state machine. INIT exits are unconditional in VMX non-root
mode, and SIPI exits happen in the wait-for-SIPI state:

```mermaid
stateDiagram-v2
    direction LR
    [*] --> WaitForSipi: hv enters root vCPU i (an AP)
    [*] --> Active: hv enters root vCPU 0 (the BSP) at the Linux entry point
    WaitForSipi --> Active: SIPI exit, real-mode start at the SIPI vector
    Active --> WaitForSipi: INIT exit, reset to the architectural INIT state
    WaitForSipi --> WaitForSipi: INIT exit, reset again
```

The same path handles CPU hotplug: Linux brings an offlined CPU back with another INIT-SIPI-SIPI.

**Fallback.** If the CPU lacks the wait-for-SIPI activity state (`IA32_VMX_MISC` bit 8), hv parks APs inside hv
instead. It then intercepts the root's interrupt command register (ICR) on both paths: xAPIC MMIO (trap and decode)
and the x2APIC MSR. hv acts on INIT and SIPI aimed at an AP itself, and other IPIs go out as the root wrote them.

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Parked: the AP waits inside hv
    Parked --> Active: intercepted SIPI for this CPU, enter the root vCPU at the vector
    Active --> Parked: intercepted INIT for this CPU, leave the root vCPU
```

## The Linux boot-protocol contract

hv implements the Linux x86 boot protocol for one kernel, `kernel-hv`, and a checklist pins every detail of it.
The setup is verified, and tests cover non-default load addresses, a large initrd, a fragmented e820 map, and SMP.

| Area | Contract |
|---|---|
| Placement | The kernel is relocatable; hv honors its alignment and its `init_size`, and keeps the command line and the initrd within the kernel's address limits |
| Boot parameters | e820 from the ownership table (hv's frames are never usable RAM; RMRR and ACPI regions are reserved), with `setup_data` for large maps; command line; initrd; ACPI RSDP address; framebuffer description |
| Entry state | The 64-bit entry point, with identity paging, a flat GDT, long-mode CR0/CR4/EFER, interrupts disabled, and RSI pointing at the boot parameters |
| Not provided | UEFI runtime services: the root has no efivars, and SMBIOS needs its own strategy |

## Design rationale

hv boots the root directly after ExitBootServices, rather than late-launching under the running firmware and
chain-loading GRUB (PLAN.md §2.2). hv owns the machine from the hand-off on: no firmware runs beside it, and there's
no running firmware to virtualize. The root starts from a small, verified hand-off instead of whatever firmware and
GRUB leave behind. The cost is the loss of UEFI runtime services in the root. hvloader replaces Azure Linux's shim
and GRUB path, and the root disk keeps its own ESP for recovery boots without hv.

## Open points

- The boot configuration format (`uefi-loader`).
- The SMBIOS strategy: pass the EFI configuration tables with runtime services disabled, or copy the SMBIOS entry
  point (`linux-direct-boot`).
- Whether nested VMX under QEMU/WHPX offers the wait-for-SIPI state; if not, tests there use the fallback
  (`nested-vmx-probe`).
- Exercising firmware VT-d takeover on the bare-metal test machine if QEMU can't (`vtd-iommu`).

Related: [root partition](root-partition.md), [memory](memory.md), [consoles and logging](consoles-and-logging.md).
