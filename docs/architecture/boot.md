# Boot

Plan: §4.2, with details from the `uefi-loader`, `hv-early`, `vtd-iommu`, `acpi-root-view`, and
`linux-direct-boot` entries in §9.4.

hv boots from UEFI, takes over every CPU, and then starts the Azure Linux root directly through the Linux boot
protocol. No firmware code runs after the hand-off, and the root gets no UEFI runtime services.

## Components

| Component | Role in boot | Assurance |
|---|---|---|
| hvloader | UEFI application: loads hv, the root kernel, its initramfs, and its command line; allocates hv's memory; collects platform data; exits boot services; jumps to hv | Trusted |
| hv early boot | Validates BootInfo, parses ACPI, enables VT-d, builds its own page tables and IDT, starts the consoles and the APs, enables VMX | Verified, apart from the trusted base: entry assembly, the AP trampoline, instruction wrappers, console output, and hv's wiring (descriptor tables, the IDT, the boot sequence) |
| Root construction | Builds the root partition: identity EPT, ACPI view, Linux boot parameters | Verified |
| Root kernel | Azure Linux 4 (`kernel-hv`) with its dracut initramfs; mounts the root filesystem from disk | Root software |

hvloader reads its boot configuration from `\EFI\hv\hv.toml` on the ESP: the payloads to load, the root's command
line, and hv's settings, which are the serial port, the log level, and the size of hv's reserved memory (by default
COM1, `info`, and 256 MiB). Unknown keys are errors, like malformed values, so a typo stops the boot instead of being
ignored.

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
    Note over B: validate BootInfo, parse ACPI (DMAR first)<br/>reserve RMRR and ACPI regions<br/>refuse to start if a lock bit is open
    B->>IO: root identity domain on every DRHD (or take over firmware's VT-d)
    Note over B,IO: from here on, hv's memory is DMA-protected
    Note over B: own page tables
    B->>A: INIT-SIPI-SIPI through the trampoline, to every thread
    Note over A: per-CPU setup, with machine checks enabled<br/>SMT siblings park in hv for good, unless SMT is enabled<br/>x2APIC mode and VMXON on the others
    Note over B: x2APIC mode, VMXON, build the root partition
    B->>A: root partition ready
    Note over A: park in hv as root vCPU i, until its SIPI
    B->>R: enter root vCPU 0 at the Linux 64-bit entry point
    R->>A: INIT-SIPI-SIPI through the x2APIC ICR, which hv intercepts
    A->>R: root vCPU i starts at the SIPI vector
    Note over R: dracut, systemd, root filesystem,<br/>hvdrv, configured children
```

Root vCPU *i* is permanently bound to physical CPU *i*. SMT is off by default: only one hardware thread per core
becomes a root vCPU, and enabling SMT is an explicit opt-in. hv still starts every sibling thread once, to enable
machine checks on it, because a broadcast machine check that finds CR4.MCE clear on any thread shuts the machine
down. It then parks the sibling in hv for good, as Linux does with `nosmt`.

## VT-d first

hv parses ACPI with DMAR first and marks every RMRR and ACPI region `Reserved` before it allocates anything. It
checks that firmware locked the chipset registers that could remap memory or move the IOMMU's registers, and it
refuses to start if a lock bit is open. It also refuses to start unless VT-d supports draining and needs no
write-buffer flushing (RWBF clear), as its hardware model assumes. It then enables VT-d on every DRHD with the root
identity domain, which leaves out hv's frames. If firmware left VT-d enabled for pre-boot DMA protection, hv takes
it over. ATS, PRI, and PASID stay disabled, and invalidations use the queued interface, with wait descriptors that
drain reads and writes. Only then does hv treat its own memory as DMA-protected and build the structures it depends
on: page tables, VMCSs.

Why this order:
- Devices can keep doing DMA after ExitBootServices. Until VT-d is up, nothing stops them from writing to hv's
  memory, so the exposed window ends before hv builds anything it relies on.
- An open lock bit would let the root reprogram the chipset around hv's protections, so hv doesn't start at all.
- Without draining, a DMA write translated before an unmap could still land after it, in the frame's next owner, so
  hv doesn't start on such VT-d hardware either.
- Reserving RMRRs and ACPI regions first means hv never allocates a frame that devices or firmware still use.
- Taking over firmware's VT-d configuration, instead of turning it off and on again, never opens a DMA window.
- With ATS, PRI, and PASID off, every DMA request is translated by hv's tables: devices can't present addresses
  they translated themselves.

## The BootInfo hand-off

BootInfo is the only interface between the trusted loader and hv. It's defined by the boot protocol in the shared
ABI crate, and carries:
- hv's console settings from the boot configuration: the serial port and the log level;
- the firmware's UEFI memory map, unchanged, which verified hv code parses; the ACPI RSDP, SMBIOS, and the GOP
  framebuffer mode;
- where the loader put hv, the root kernel, the initramfs, and the command line;
- hv's reserved memory, including the AP trampoline page;
- the initial page tables (an identity map plus the hv image), which hv replaces during early boot.

The loader enters hv on the bootstrap processor in 64-bit mode, at CPL 0 and with interrupts off. `RDI` holds the
record's physical address, and `RSP` points into a stack that the loader allocated. The initial page tables use
4-level paging: they identity-map physical memory up to 4 GiB, the end of RAM, or the end of the framebuffer,
whichever is highest, and map hv's image at its link addresses in the higher half. The firmware's GDT and IDT are
still loaded, and they live in boot-services memory, so hv installs its own before it reuses that memory.

hv validates BootInfo in verified code before it uses it. Validation turns the record into the facts that later
proofs start from: for example, that the memory map is consistent, and that the payloads and hv's memory lie in RAM
without overlapping. The loader is trusted, but validation still guards against loader bugs and inconsistent
firmware data.

## hv's load and link model

hv is a static executable, linked at fixed addresses in the top 2 GiB of the virtual address space, from
`0xffffffff80000000`. It has one page-aligned segment per permission: code (read and execute), read-only data, and
data (read and write). hvloader places the segments in one physically contiguous range anywhere in RAM, keeping
their offsets from each other, and maps them at their link addresses in the initial page tables, next to the
identity map. BootInfo tells hv where its image lies physically, so hv's early boot can build its own verified page
tables with the same virtual layout, and later drop the identity map.

A static executable needs no relocations, so the trusted loader applies none, and paging already decouples hv's
physical placement from its addresses. The linker layout itself is part of the [trusted base](../TRUSTED.md).

## hv's first steps

Before it validates BootInfo, hv stops depending on the loader's stack and the firmware's descriptor tables, so
that every later step can report a failure. It moves to a stack in its own image; loads its own GDT, TSS, and IDT,
whose gates give #DF, NMI, and #MC stacks of their own (they can arrive on a broken stack); and starts its consoles
(serial and GOP) and the log ring, with BootInfo's console settings once its magic and version match. These tables
live in hv's image, so until VT-d is up, they're exactly as exposed to DMA as hv's code.

Until hv runs partitions, every exception is fatal. hv logs the exception, its error code, where it happened, and
the registers, then stops as after a panic. A fault while it reports one stops it at once.

## Starting hv's CPUs

The bootstrap processor lists the CPUs from the MADT: itself first, then the other enabled processors that run root
vCPUs, then the SMT siblings. The first hardware thread of each core, by the SMT field of the x2APIC ID (CPUID leaf
0x0B), runs a root vCPU. The bootstrap processor takes its core's slot, so every other thread of that core is a
sibling. A CPU's index is its place in the list, so root vCPU *i* runs on CPU *i*. For now, hv runs on at most 64
CPUs.

hv then starts each AP in turn, following the SDM's MP initialization sequence: INIT, 10 ms, a start-up IPI,
200 µs, and a second start-up IPI. The start-up IPI points at the page below 1 MiB that hvloader reserved for the
trampoline. hv copies the trampoline there, with the bootstrap processor's CR0, CR3, CR4, and EFER, and the AP's
stack and entry point. The trampoline goes from real mode through protected mode into 64-bit mode, on the bootstrap
processor's page tables, which identity-map the page. It loads CR3 in 32-bit mode, so those tables must lie below
4 GiB.

The AP then:
- loads its own GDT, TSS, and IDT, with CR4.MCE already set;
- switches its local APIC to x2APIC mode;
- marks itself online.

An AP that isn't online within a second gets INIT again, which stops it before the next AP reuses the page. hv
logs it and goes on. Every AP, siblings included, then parks in hv, where NMI kicks reach it.

## Root construction

Before the first root VM entry, hv builds:
- an **identity EPT** (guest-physical = host-physical) over all RAM except hv-owned frames, with MMIO passed
  through except the IOMMU registers;
- a **root ACPI view**: root-owned copies of the RSDP, RSDT, and XSDT without DMAR, with fixed checksums and every
  referenced pointer validated;
- the **VT-d root identity domain**, already active since the VT-d step, which leaves out hv's frames;
- the **Linux boot parameters**: an e820 map built from the frame ownership table, the command line, the initrd,
  the ACPI RSDP address, and the framebuffer description for efifb;
- **x2APIC mode** on every LAPIC, so the root starts in x2APIC mode and hv needs to intercept only the x2APIC ICR.

The root's runtime contracts (LAPIC, NMIs, memory types, CPUID, intercepts) are on the [root partition](root-partition.md) page.

## AP start: the INIT/SIPI state machine

The root starts its own APs, as on bare metal, by writing INIT and SIPI to its interrupt command register (ICR).
That's the x2APIC ICR MSR, the only APIC register that hv intercepts; there's no xAPIC MMIO trapping. hv acts on
INIT and SIPI aimed at a root vCPU, drops them for threads that aren't root vCPUs (the parked SMT siblings, by
default), and sends every other IPI as the root wrote it. So the root can never start a CPU outside hv's control.

On every platform, INIT and SIPI for the root's CPUs are hv's own signals, not the hardware's, and hv never uses the
wait-for-SIPI activity state. Each AP waits parked inside hv until its root vCPU gets a SIPI, and hv delivers each
intercepted INIT and SIPI to its target CPU itself. Nested VMX has no wait-for-SIPI state, and it drops an INIT sent
to a CPU that runs a partition, so one verified state machine serves bare metal and nesting alike:

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Parked: hv parks root vCPU i (an AP)
    [*] --> Active: hv enters root vCPU 0 (the BSP) at the Linux entry point
    Parked --> Active: SIPI for this CPU, real-mode start at the vector
    Active --> Parked: INIT for this CPU, leave the root vCPU, reset it to the INIT state
    Parked --> Parked: INIT again
```

A SIPI for a CPU that isn't parked is ignored, as on hardware. The same path handles CPU hotplug: Linux brings an
offlined CPU back with another INIT-SIPI-SIPI. A native INIT, such as one that a device sends without interrupt
remapping, causes an INIT exit on bare metal, and hv drops it: the root's INITs reach hv only through the ICR.

## The Linux boot-protocol contract

hv implements the Linux x86 boot protocol for one kernel, `kernel-hv`, and a checklist pins every detail of it.
The setup is verified, and tests cover non-default load addresses, a large initrd, a fragmented e820 map, and SMP.

| Area | Contract |
|---|---|
| Placement | The kernel is relocatable; hv honors its alignment and its `init_size`, and keeps the command line and the initrd within the kernel's address limits |
| Boot parameters | e820 from the ownership table (hv's frames are never usable RAM; RMRR and ACPI regions are reserved), with `setup_data` for large maps; command line; initrd; ACPI RSDP address; framebuffer description |
| Entry state | The 64-bit entry point, with identity paging, a flat GDT, long-mode CR0/CR4/EFER, the LAPIC in x2APIC mode, interrupts disabled, and RSI pointing at the boot parameters |
| Not provided | UEFI runtime services: the root has no efivars, and SMBIOS needs its own strategy |

## Design rationale

hv boots the root directly after ExitBootServices, rather than late-launching under the running firmware and
chain-loading GRUB (PLAN.md §2.2). hv owns the machine from the hand-off on: no firmware runs beside it, and there's
no running firmware to virtualize. The root starts from a small, verified hand-off instead of whatever firmware and
GRUB leave behind. The cost is the loss of UEFI runtime services in the root. hvloader replaces Azure Linux's shim
and GRUB path, and the root disk keeps its own ESP for recovery boots without hv.

## Open points

- The SMBIOS strategy: pass the EFI configuration tables with runtime services disabled, or copy the SMBIOS entry
  point (`linux-direct-boot`).
- Which lock bits hv checks, the explicit dev-only override that QEMU needs if q35 leaves them open, and how the
  draining check treats QEMU's VT-d, which reports version 1.0 and drains only on request (`vtd-iommu`).
- How the root's view of the MADT hides the SMT siblings that hv parks (`acpi-root-view`, `smp-bringup`).
- The register state that INIT and SIPI give a root vCPU (`root-vmx`).
- Exercising firmware VT-d takeover on the bare-metal test machine if QEMU can't (`vtd-iommu`).

Related: [root partition](root-partition.md), [memory](memory.md), [consoles and logging](consoles-and-logging.md).
