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

hvloader reads its boot configuration from `\EFI\hv\hv.toml` on the ESP: the payloads to load, the root's command line,
and hv's settings. Those are the serial port, the log level, the size of hv's reserved memory, the capacity of its
deposit pool, the most partitions that it holds, the root's included, how long hv shows its panic screen before it
resets the platform, and whether every hardware thread runs a root vCPU (`smt`, [below](#end-to-end-sequence)): by
default COM1, `info`, 256 MiB, 1/64 of the root's RAM frames, 256 partitions (at most 16,384), 30 seconds, and one
thread per core. Each partition's slot costs boot-time memory and shootdown state, so hvloader reserves 120 KiB more of
hv's memory for each. Unknown keys are errors, like malformed values, so a typo stops the boot instead of being
ignored. Three more settings are for development platforms only and weaken hv's protections:
`unsafe_vtd_without_catch_all = true` lets hv start when no VT-d unit is the catch-all, as on QEMU, or when the DMAR
leaves out one of the processor's own units, such as the graphics' ([VT-d first](#vt-d-first));
`unsafe_unlocked_platform = true` lets it start when it can't tell that firmware closed the platform's lock bits, as on
QEMU's q35, which has none, when it left on a CPU feature that writes memory by itself, when it doesn't vouch for its
SMI handlers, or left the chipset's switch for SMIs open, as QEMU's does ([VT-d first](#vt-d-first)), or when an AMD
IOMMU's capability block doesn't lock, as QEMU's doesn't ([AMD-Vi first](#amd-vi-first)); and `unsafe_missing_microcode
= true` lets it start on a CPU that's known to lack a fix against a speculation vulnerability, as where an outer
hypervisor hides the CPU's fixes ([below](#starting-hvs-cpus)). They're off by default, and hv logs a warning on every
boot with each, whatever the log level.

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
    Note over L: claim the persistent log region, at the address that a UEFI variable keeps<br/>load hv, the kernel, the initramfs, and the command line<br/>allocate hv memory, with two AP start-up pages below 1 MiB<br/>collect the memory map, RSDP, SMBIOS, and GOP mode<br/>build the entry page tables
    L->>FW: ExitBootServices
    L->>B: jump to hv with BootInfo
    Note over B: own stack, GDT, TSS, and IDT<br/>consoles and log ring
    Note over B: validate BootInfo<br/>refuse to start if a CPU feature that writes memory by itself is on, or a lock bit is open<br/>find the ACPI tables, and refuse to start if the firmware doesn't vouch for its SMI handlers<br/>parse ACPI (DMAR first)<br/>refuse to start if the chipset's switch for SMIs isn't locked<br/>build the frame table with the RMRR and ACPI regions reserved<br/>x2APIC mode
    B->>A: INIT, to every other processor, out of the firmware's loop
    B->>IO: root identity domain on every DRHD (or take over firmware's VT-d)
    Note over B,IO: from here on, hv's memory is DMA-protected
    Note over B: the root's backend, by the CPU's vendor (VMX on Intel's, SVM on AMD's)<br/>the root's EPT, or its NPT under SVM<br/>the root kernel's boot setup, on the entry identity map
    Note over B: own page tables<br/>VMXON or SVM
    B->>A: SIPI, SIPI, through the trampoline, to every thread
    Note over A: per-CPU setup, with machine checks enabled<br/>stay offline if a feature that writes memory by itself is on<br/>x2APIC mode, VMXON or SVM<br/>SMT siblings park in hv for good, unless SMT is on
    Note over B: refuse to start if a processor stays outside hv, or lacks a fix against speculation that hv needs<br/>finish the root partition
    B->>A: root partition ready
    Note over A: park in hv as root vCPU i, until its SIPI
    B->>R: enter root vCPU 0 at the Linux 64-bit entry point
    R->>A: INIT-SIPI-SIPI through the x2APIC ICR, which hv intercepts
    A->>R: root vCPU i starts at the SIPI vector
    Note over R: dracut, systemd, root filesystem,<br/>hvdrv, configured children
```

Root vCPU *i* is permanently bound to physical CPU *i*. SMT is off by default: only one hardware thread per core
becomes a root vCPU. hv still starts every sibling thread once, to enable machine checks on it, because a broadcast
machine check that finds CR4.MCE clear on any thread shuts the machine down. It then parks the sibling in hv for good,
as Linux does with `nosmt`. With the explicit opt-in, `smt = true` in `hv.toml`, every thread becomes a root vCPU,
the siblings included, and the root's Linux core scheduling of the VP threads separates the partitions on a core's
threads, apart from the gaps that the [threat model](../threat-model.md#residual-risks-and-known-limitations) lists.
hv warns of it on every boot, whatever the log level. The opt-in takes effect only where CPUID's topology leaves agree
on the SMT level, by which hv and the root's kernel tell a core's threads apart: elsewhere, hv warns that SMT stays
off. It also takes a root image whose tools are built from hv's tree, since an `hvctl` from before the opt-in starts
VMMs without the cookies that core scheduling separates them by.

## VT-d first

hv first checks the platform's lock bits (owner decision, 2026-12-01). It knows the host bridges of the Intel Core
lines whose datasheets hv-boot's table follows (`locks::table`, a hardware model): the 11th generation's UP3, UP4,
and H35 lines, the 12th generation's S and H lines, and the 13th and 14th generations' S lines. On those, firmware
ends its work by setting MSR_BIOS_DONE's IA_UNTRUSTED on every thread, after which software outside SMM, the root
included, can only read the host bridge's registers that place memory, MCHBAR, PCIEXBAR, DMIBAR, and the IOMMU's
register windows. hv requires IA_UNTRUSTED on every thread; SMRR valid over a range that covers TSEG, the SMRAM that
the host bridge places between TSEGMB and BGSM, the same on every CPU, which keeps software outside SMM out of SMRAM;
and, as defense in depth, the lock bits of GGC, PAVPC, DPR, PAM0 (which locks every PAM register), TOM, TOUUD, BDSM,
BGSM, TSEGMB, and TOLUD. It reads them through the legacy PCI configuration ports and `rdmsr`, where an MSR that the
processor doesn't have counts as open; each AP compares its SMRR with the bootstrap processor's before it comes
online, and one whose SMRR differs stays offline. hv can't check that firmware moved each CPU's SMBASE, which only SMM
can read, and which is 30000H at reset, in the root's memory (SDM Vol. 3C §34.4): it takes a CPU's SMRR as the sign that
firmware set SMM up there. hv refuses to start if a lock is open, if SMRR doesn't cover TSEG
on every CPU, or if it doesn't know the host bridge, as on other Intel lines, servers, and AMD platforms, unless the
development-only `unsafe_unlocked_platform` says otherwise.

hv also checks, on each CPU before it enters VMX operation, that firmware left off four features with which Intel's
processors write memory by themselves, where a register of their own says (`locks::writers`, #3158). EPT doesn't confine
these writes: they go to physical addresses, or, with PEBS, go on after a VM exit, where no EPT applies.

| Feature | What it writes | It's on while |
|---|---|---|
| Processor Trace | Its packets, at physical addresses | TraceEn is set, bit 0 of IA32_RTIT_CTL (570H) |
| The hardware feedback interface | A table about the package's processors, at a physical address | Bit 0 of IA32_HW_FEEDBACK_CONFIG (17D1H) is set |
| PEBS | Samples from the performance counters, at a linear address | IA32_PEBS_ENABLE (3F1H) isn't 0 |
| Remote Action Requests | Its answer to another processor's request, such as for a TLB flush, at a physical address | Bit 31 of MSR_RAR_CONTROL (EDH) is set |

An INIT leaves these registers as firmware set them (SDM Vol. 3A §12.1). If firmware left one of the features on, the
processor would go on writing where firmware told it to, in memory that's hv's, the root's, or a child's by then. Only
PEBS stops at an INIT (Vol. 3B §20.4.9), which the bootstrap processor doesn't get. So hv reads the register of each
feature that the CPU's CPUID doesn't rule out, where one that the CPU doesn't have counts as off, and refuses to start
where a feature is on, with a message that names the CPU and the feature. An AP on which one is on stays offline.
`unsafe_unlocked_platform` turns this refusal into a warning, too.

EDK2 has a debugging option that turns Processor Trace on at boot, and leaves it on
([ProcTrace.c](https://github.com/tianocore/edk2/blob/master/UefiCpuPkg/Library/CpuCommonFeaturesLib/ProcTrace.c)). It's
off by default. We know of no firmware that leaves another one of the four on. No guest of hv's can turn one on
([root partition](root-partition.md#cpuid-policy)).

hv only reads the registers. To turn the feedback interface off by itself, it would have to know when the processor
has really stopped writing. Three features like these four have no check:

- **BTS**, the debug store's other user, needs none: hv clears IA32_DEBUGCTL, which turns it on, as it finds out each
  CPU's VMX capabilities.
- **Architectural PEBS**, a newer form, isn't turned on in 3F1H, but in each counter's own MSR. No processor of the
  lines above has it, and a line that does needs a check of its own first.
- **Event traces** go to the Trace Hub's registers, not to memory, at the address that firmware sets in
  MSR_TRACE_HUB_STH_ACPIBAR_BASE (80H). The SDM doesn't list that register for the lines above, only for the 7th and 8th
  generations and for Core Ultra 7 (Vol. 4, Tables 2-41 and 2-53).

Remote Action Requests came with the 4th generation Xeon Scalable processors, where hv starts only with the override. A
processor announces them in IA32_CORE_CAPABILITIES, but Intel's sources disagree on the bit: the white paper on them
(341431) has bit 1 set, and by the SDM (Vol. 4, Table 2-52), that bit reads as 0 on those very processors. So hv reads
EDH wherever CPUID lists IA32_CORE_CAPABILITIES, whatever that MSR says.

Next, hv finds the firmware's ACPI tables, and asks for the firmware's word on its SMI handlers (#3121). They run above
hv, with all of memory in reach, and the root calls them, through the SMI command port. One that takes an address from
the root, and doesn't check it, would read or write hv's memory for the root. Microsoft had the same problem with its
own hypervisor, and defined an ACPI table for it, the WSMT
([documentation](https://learn.microsoft.com/en-us/windows-hardware/design/device-experiences/oem-uefi-wsmt)). In it,
the firmware promises up to three things, each with a flag:

- **FIXED_COMM_BUFFERS:** a handler checks that its caller's buffers lie in fixed memory. The specification doesn't
  define that. hv takes it, as EDK2's check does, for what the firmware set aside before it started hvloader, which
  takes hv's memory from what was free then, so none of it is hv's.
- **COMM_BUFFER_NESTED_PTR_PROTECTION:** it checks the pointers in those buffers in the same way.
- **SYSTEM_RESOURCE_PROTECTION:** once an OS runs, no software can move RAM, the IOMMUs, PCI's configuration space, or
  the registers that ACPI's fixed tables name, and an address of any of these reaches it even if a device's BAR has
  it, too. Among those registers are PM1's, at whose ports hv polices the root's sleep requests (#3085).

The flags leave open the SMIs that hardware raises, and what a handler writes outside memory, such as an IOMMU's
registers or an MSR. hv assumes that no handler does that for the root ([threat model](../threat-model.md#assumptions)).

hv refuses to start unless the firmware promises all three (`hv_acpi::wsmt`). Where the firmware lists two WSMTs, as
some of HP's does, hv takes only what both promise. It can't check that the firmware keeps its word, but without it,
nothing says that the root can't reach hv's memory through a handler. `unsafe_unlocked_platform` turns this refusal
into a warning, too. QEMU needs that: the firmware that hv's scenarios run has no WSMT, and a recent OVMF lists one only
if it was built with SMM or QEMU's variable store, and without the third flag. hv makes no exception where it runs
under another hypervisor, whose virtual firmware may have no WSMT either.

Once hv has parsed the DMAR (below) and knows the platform's sleep registers, it checks that the root can't turn the
chipset's SMIs off and on (#3123). An SMI handler may answer a command of the root's in any CPU's registers, so hv makes
these commands while no CPU has a register that it goes on with ([the root
partition](root-partition.md#commands-to-the-firmwares-smi-handler)). A root that turned SMIs off before a command, and
on again later, would have the handler answer after that. The chipset's switch is GBL_SMI_EN, bit 0 of SMI_EN, 2Ch ports
above PM1a's control register, and the firmware locks it with SMI_LOCK. That bit is in the memory of a device that the
firmware hides from PCI. But by Intel's datasheets, a locked switch doesn't move: "When the SMI_LOCK bit is set, this
bit cannot be changed" (`locks::table`). So hv tries it (`locks::smi`): it writes the switch the other way round, and
reads it back.

- **If it stays,** the firmware locked it, and nothing has changed.
- **If it moves,** hv puts it back, and refuses to start, or only warns under `unsafe_unlocked_platform`. For that moment,
  the chipset's SMIs are off, or on where they were off.
- **If nothing answers at the port,** the switch would seem to stay, since every read gives all ones. But SMI_EN's
  BIOS_RLS "always reads a '0'". So hv looks there first, and where it reads 1, hv writes nothing, and refuses to start.
- **A change of SMI_EN by the firmware's handler is lost** if it comes between hv's read and its write, which writes the
  other bits back as hv read them.
- hv tries the switch only on the chipsets that hv-boot's table knows, beside its host bridges, and on QEMU's, which has
  the same switch and its lock, and whose firmware leaves it open. Elsewhere, as on AMD's, hv starts only with
  `unsafe_unlocked_platform`, and leaves the chipset alone.

hv parses ACPI with DMAR first and marks every RMRR and ACPI region `Reserved` before it allocates anything. It
refuses a second DMAR, whose units it would leave undriven (#3046), a DMAR without units, a unit outside PCI segment 0,
the only one that v0 drives, and register bases that are 0,
not 4-KByte-aligned, or shared by two units. The frame table refuses an IOMMU's registers, VT-d's or AMD-Vi's, and the
ECAM page of an IOMMU's function, where they lie over RAM, the root's or hv's own (its image, its boot pool, or the
persistent log region), which MMIO decoding there would shadow. hv also refuses to start unless every unit drains and
needs no write-buffer flushing (RWBF clear), as its hardware model assumes. A unit
of version 2 or later always drains, and an older one must drain on request (CAP.DRD and DWD), which hv then always
asks for: that is how QEMU's intel-iommu, which reports version 1.0, passes. hv also refuses units in caching mode
(CAP.CM, as virtual IOMMUs report it), which may cache non-present entries, units without queued invalidation or
4-level second-stage tables, and units whose maximum guest address width (CAP.MGAW) is under 30 bits, narrower than
the 1-GiB pages that its IOTLB model covers, or narrower than the frames that the identity domain maps, which devices
then couldn't all reach. It also refuses to start unless one unit is the catch-all, whose DMAR entry covers every
PCI device that no other unit lists (INCLUDE_PCI_ALL): a device that no unit covers would reach memory untranslated.
QEMU's DMAR lists its devices explicitly instead, so a development-only `hv.toml` override, off by default and
documented as unsafe, lets hv start there (owner decision, 2026-12-02).

The DMAR's word isn't enough for a device that has a VT-d unit of its own (#3122). On the processors that hv knows, the
graphics and the imaging unit each have one, and so has each of the 11th generation's Thunderbolt ports. The catch-all
never sees their DMA, whatever the DMAR says of it. If the DMAR left such a unit out, hv wouldn't turn it on, and its
device would reach all of memory. So hv looks up where the firmware placed these units, and the default one, which takes
the DMA of the devices without their own (`hv_boot::locks::units`, a hardware model):

- **The registers:** GFXVTBAR and VTDPVC0BAR, the graphics' and the default unit's, are in the window that the host
  bridge's MCHBAR places. So are four for the Thunderbolt ports, which hv knows from Intel's own firmware code, since no
  datasheet has them. IPUVTDBAR, in the imaging unit's configuration space, is that unit's. Each has a unit's base, and
  says whether the unit is on.
- **What hv finds stays as it is.** Software outside SMM can only read the registers that the datasheets have, those
  that turn the devices on included (DEVEN, and TCSS_DEVEN for the Thunderbolt ports). It can hide the Thunderbolt ports
  and bring them back, as some firmware's ACPI code has the OS do, but it can't turn on a port that firmware left off.
  hv assumes that none is hidden when it starts. For the ports' units, hv has the firmware's word, by the WSMT's flag
  SYSTEM_RESOURCE_PROTECTION, that no software moves an IOMMU.
- **The check:** the DMAR must list the default unit, the graphics' if 00:02.0 is there, and the imaging unit's if
  00:05.0 is there, and each of these must be on, at a base of its own. Otherwise hv refuses to start, or only warns
  under the same override.
- **Where IPUVTDBAR says that the unit is off,** hv can't tell whether firmware just left the register alone. So it
  takes the DMAR's word, with a warning, if one of the DMAR's units names 00:05.0 and isn't the unit of another device
  that's there, and refuses otherwise. Public reports show one laptop model whose DMAR names no unit for the imaging
  unit that it has.
- **The Thunderbolt ports,** 00:07.0 to 00:07.3 on the 11th generation: for each one that's there, its own unit must be
  on, and in the DMAR. The port's device ID tells hv which of the four registers is its unit's. Its function number
  doesn't: where the first port is off, firmware gives its number to another. hv refuses a port whose ID it doesn't
  know. Firmware can also put all of these ports in a second PCI segment, where hv doesn't look. So hv refuses to start
  where the configuration window has room for one (PCIEXBAR's LENGTH). On the 12th generation's H line, the ports have
  no unit of their own ([threat model](../threat-model.md#assumptions)).
- **Other host bridges:** hv compares nothing on one that it doesn't know, such as QEMU's, on which it starts only with
  `unsafe_unlocked_platform`.

The WSMT's flag SYSTEM_RESOURCE_PROTECTION doesn't replace this check. With it, the firmware promises that the IOMMUs
stay where they are, but not that the DMAR lists them all.

hv then enables VT-d on every DRHD with the root identity domain,
which maps every frame below the end of the memory that the platform describes, except hv's (confirmed by the owner,
2026-12-04). That end is the highest among the first 4 GiB, the memory map's RAM and hv's
regions (the frame table's span), and the RMRRs, or the address width that the domain translates if that's lower.
So the domain's tables grow with the memory installed, not with the address width, which on units without 1-GiB
pages could make them outgrow the boot pool. hv still refuses to start where they do, with units that have only
4-KiB pages and a very large memory ([bare metal](../bare-metal.md#what-hv-refuses-on-bare-metal)). A device's DMA
above that end, such as peer-to-peer DMA to another device's high BAR, faults, as under Linux's identity domain.
The unit records the fault, and hv logs it at the end of boot, and at run time whenever the root asks for stats or
reads hv's log ([hypercall dispatch](hypercall-dispatch.md)). If firmware left VT-d enabled for pre-boot DMA
protection, hv takes it over. Once translation is on, each unit also turns off the protected memory regions that
firmware may have left enabled (PMEN_REG), since hv's tables protect memory from then on. ATS, PRI, and PASID stay
disabled, and invalidations use the queued interface, with wait descriptors that drain reads and
writes. Only then does hv treat its own memory as DMA-protected and build the structures it depends on: the root's
identity EPT, its own page tables, VMCSs. It writes the root's boot blocks after VT-d is up too, although they're in
the root's RAM, which the root's devices can still reach: only the root relies on them, and the identity domain lets
its devices reach all of its RAM anyway. What VT-d's bring-up needs comes before it: the frame table, the copy of
the DMAR and the list of memory regions that it starts from, and hv's heap, which holds them. No later boot step
turns root RAM into hv's frames, because the identity domain leaves out only the frames that are hv's when VT-d
starts; at run time, a deposit hides each page from the domain itself.

Why this order:
- Devices can keep doing DMA after ExitBootServices. Until VT-d is up, nothing stops them from writing to hv's
  memory, so the exposed window ends before hv builds anything it relies on.
- An open lock bit would let the root remap memory around hv, or write SMM code, which runs above hv, so hv doesn't
  start at all. On the lines that hv knows, IA_UNTRUSTED also keeps the IOMMU's register windows, MCHBAR, and
  PCIEXBAR read-only outside SMM. Older families, where only a root policy over the host bridge's registers could
  keep them in place, are refused.
- An SMI handler that doesn't check the addresses that the root gives it would reach hv's memory for the root, so hv
  starts only where the firmware says that its handlers check them. And one that the root could call late would change
  hv's registers, so hv starts only where the root can't put SMIs off.
- Without draining, a DMA write translated before an unmap could still land after it, in the frame's next owner, so
  hv doesn't start on such VT-d hardware either.
- Without a catch-all unit, a device that no unit lists would bypass VT-d altogether, so hv doesn't start without
  one outside development. Nor does it where the DMAR leaves out a unit that the catch-all can't replace, such as the
  graphics'.
- Reserving RMRRs and ACPI regions first means hv never allocates a frame that devices or firmware still use.
- Taking over firmware's VT-d configuration, instead of turning it off and on again, never opens a DMA window.
- With ATS, PRI, and PASID off, hv's tables translate every DMA request that comes over PCI Express: devices
  can't present addresses they translated themselves. VT-d doesn't check what a device does over CXL.cache
  (§4.2.5), but no host bridge on hv's list has CXL. A device that sends a request with a PASID anyway reaches
  nothing: hv's root table is in legacy mode, which blocks every such request, wherever it goes (VT-d Table 30's
  RTA.2, `hv-hwspec`'s `vtd::proofs::lemma_pasid_blocked`).

Each unit goes through the same steps, once a write of PMEN_REG that firmware may have left pending has completed, since
a unit takes one command at a time (VT-d §6.9):

1. Mask its fault events, and drop the faults it recorded before. hv polls the fault-recording registers instead of
   taking the fault interrupt, which firmware may have aimed anywhere: at boot, once its units run, and at run time
   whenever the root asks for hv's counters or reads its log (owner decision, 2026-12-02). QEMU's unit records no
   new fault while one is pending.
2. Turn interrupt remapping off if firmware turned it on: hv remaps no interrupts in v0.
3. If firmware's invalidation queue runs, wait until the unit has fetched its descriptors, then turn it off. A unit
   may keep the queue on unless the last descriptor it fetched was a wait, as QEMU's does. hv then refuses to start,
   naming the unit and that descriptor's type, rather than add a wait of its own to firmware's queue (confirmed by
   the owner, 2026-12-03; revisited on the bare-metal test machine, which shows whether real firmware leaves such a
   queue).
4. Start hv's own queue.
5. Point the unit at hv's root table. Translation stays as firmware left it, so a unit that translates switches
   from firmware's tables to hv's without a window.
6. Invalidate the context-cache and the IOTLB globally, with both drain hints, and wait for completion.
7. Turn translation on, if it's off.
8. Turn the protected memory regions off, if the unit has any, and wait until they are.

Every unit uses the same tables: one root table, whose entries all reference one context table, whose entries all
send their requester to the identity domain (domain ID 1, 4-level second-stage tables, translation type 00b, which
blocks translated requests). For units that report that they don't snoop their table walks (ECAP.C = 0, as QEMU's
does), hv writes each changed table line back from the CPU caches, with CLFLUSH: hv doesn't start on a processor
without it.

## AMD-Vi first

On AMD platforms, AMD's IOMMU (AMD-Vi) takes VT-d's place, at the same point in boot and for the same reasons: hv
brings it up before it builds anything that it relies on. It comes in M8, once the root runs under SVM
([svm-backend.md](svm-backend.md#amd-vi)). hv-hwspec's `amdvi` models what hv relies on, from AMD's IOMMU
specification (publication 48882, revision 3.11), whose license allows citing it but not copying it; the sections and
tables cited below are its. hv's lock table knows no AMD host bridge, so hv starts on an AMD platform only with
`unsafe_unlocked_platform`. Until hv runs on an AMD machine, AMD-Vi runs on QEMU's AMD IOMMU, under TCG.

hv picks the IOMMUs' vendor from the ACPI tables, not from the processor: a DMAR picks VT-d, and an IVRS without a
DMAR picks AMD-Vi. hv refuses firmware that lists both (virt-arch, 2026-12-06), and, as before, firmware that lists
neither. hv-iommu proves AMD-Vi's isolation (A8), so the root runs over the IOMMUs, with their PCI functions hidden
from it ([below](#amd-vi-first)), whatever the processor and the backend. The order of CLFLUSH that hv relies on for
VT-d units that don't snoop ([above](#vt-d-first)) is Intel's, so on any other vendor's processor, hv assumes that the
units are emulated, as QEMU's are, and read its tables coherently, through the host's caches.

hv parses ACPI with the IVRS first, as it does with the DMAR. It marks `Reserved` every range that an IVMD block lists,
unity and exclusion ranges alike (§5.2.2.2), before it allocates anything. It reads blocks of types 50h and 51h as it
reads those of types 20h and 21h, IVMDs for every device and for one. AMD's specification doesn't define them, but AMD's
firmware code writes them after a type 40h IVHD (AGESA's `IvrsIvmdrBlock` and `IvrsIvmdrBlockSingle`, in coreboot 4.12),
and six known notebooks' tables have type 51h, as a copy of their type 21h block (#3047). hv refuses to start in these
cases:
- a second IVRS, whose IOMMUs hv would leave undriven, though a system has only one (§5.2), or a second MCFG, in whose
  ECAM ranges hv wouldn't hide the IOMMUs' functions (#3046);
- an IVRS without IOMMUs;
- a block of any other type (§5.2), since it could describe an IOMMU, which hv would leave undriven. The specification
  doesn't say what software does with a type that it doesn't define;
- an IOMMU outside PCI segment 0;
- an IOMMU that hv would leave undriven, and its devices' DMA untranslated, because only IVHDs that hv doesn't read
  describe it. The IVRS may describe an IOMMU in IVHDs of several types (§5.2), and hv reads those of one type: the
  highest at the first IVHD's DeviceID. Each other IVHD must describe an IOMMU that hv reads, with the same DeviceID,
  capability offset (§5.2.2.1), and register base, since one PCI function may hold several IOMMUs (§3.1);
- two IVHDs of the type that hv reads at one DeviceID, whether they describe one IOMMU twice, or two of one function;
- device entries whose ranges hv can't read one way (Tables 105 and 107): an END_OF_RANGE with no start before it, an
  end below its start, a start while another is open, or a start still open at the end of its IVHD;
- a register base that is 0, shared by two IOMMUs, or not 512-KByte aligned. The specification disagrees with
  itself here: the base's field definition requires its bits 18:14 clear (Capability Offset 04h), while the
  paragraph that introduces the register lets an IOMMU without performance counters take any 16-KByte-aligned base
  (§3.2). hv takes the strict reading. A base with those bits clear decodes the same under both, while under the
  looser one, a processor that follows the field definition could decode the window at the 512-KByte boundary below
  the IVHD's base, where hv's exclusion of the window would miss its start;
- an IOMMU that reports HTRangeIgnore (MMIO 01A0h), under which `amdvi`'s special address ranges don't apply;
- an IOMMU without INVALIDATE_IOMMU_ALL (IASup, MMIO 0030h), one whose capability header reports no Extended Feature
  Registers (EFRSup, Capability Offset 00h) among them: at takeover, firmware's entries may have cached translations
  under any DomainID, which only INVALIDATE_IOMMU_ALL covers in one command (step 5). QEMU's IOMMU supports it, and hv
  expects the Zen-family IOMMUs that its x2APIC requirement implies to, until a test machine shows otherwise;
- an IOMMU whose IVHD sets HATDis (IOMMU Attributes, Tables 98 and 102), which makes a device table entry that names
  a root illegal, or whose HATS is the reserved encoding 11b (MMIO 0030h): its other encodings give 4 to 6 levels,
  enough for the identity domain's 4;
- an IOMMU whose own PCSup (MMIO 0030h), read once its window decodes, gives another register window than its IVHD
  did (below);
- an IOMMU whose IVHD's capability offset isn't a doubleword from 40h to F4h, where the configuration ports reach
  the block's three registers, or holds no IOMMU capability block (CapID 0Fh and CapType 011b, Capability
  Offset 00h), or whose block is locked (Enable set) with another base than the IVHD's (Capability Offset 04h and 08h),
  or reads back otherwise once hv has written the IVHD's base with Enable, though under `unsafe_unlocked_platform`,
  Enable alone may read back clear ([below](#amd-vi-first));
- an MCFG that hv-acpi's parser refuses, or an IOMMU whose bus MCFG's segment-0 entry doesn't cover, or whose ECAM
  page there doesn't hold its function: the vendor and device ID, and the capability block's base address (Capability
  Offset 04h and 08h), must read the same through the ECAM page and through the ports ([the IOMMUs' PCI
  functions](#amd-vi-first)), which hv reads on the entry identity map, so the page must lie below its end;
- IOMMUs whose ECAM pages lie in segment-0 MCFG entries with different bases, since the root's tables alias every
  hidden function's page from one bus-0 frame, the only ECAM frame that hv-spec's platform has (`Platform::ecam`);
- an IOMMU whose function's capability list points into the configuration header or doesn't end within 48
  capabilities, or whose vIOMMU block's base registers lie past FFh, where the configuration ports don't reach them;
  or that reports the vIOMMU (vIommuSup, MMIO 0030h) without a vIOMMU block ([below](#amd-vi-first)); or whose
  firmware enabled a vIOMMU region at base 0;
- an IOMMU whose register window, function's ECAM page, or enabled vIOMMU region lies over RAM, the root's or hv's
  own, as the frame table refuses for VT-d's units too ([VT-d first](#vt-d-first)), or past the frames that the
  table describes (the first 4 GiB, and the memory map's RAM), where it can't make them hv's;
- an IOMMU that firmware left enabled ([open points](#open-points)).

The IOMMUs share one device table and the domain's tables (§2.2.1), and each has its own command buffer and event log,
all in hv's frames. Each IOMMU's register window, like VT-d's, stays out of the root's nested tables. A window is
512 KBytes where the IOMMU has performance counters (PCSup, MMIO 0030h), and 16 KBytes otherwise (§2.3). hv sizes
each from its IVHD, as it parses the IVRS: by the PCSup of the image of MMIO 0030h that types 11h and 40h carry, or
by type 10h's counter fields, which report no counters only when both are 0 (Table 94). Without IVinfo's EFRSup,
those fields are reserved, and hv takes no counters. Once the window decodes, hv reads PCSup itself, where the
capability header's EFRSup says that the register exists (Capability Offset 00h), and otherwise takes no counters
again; it refuses the IOMMU if the size differs, before the root runs. The counters' registers are the IOMMU's too:
the specification leaves their bank locks to trusted software (§3.4.22.1), which hv is and the root isn't, and a
counter that reaches zero can have the IOMMU write an event into hv's event log (§2.5.11). A 512-KByte window for
every IOMMU would take other devices' registers from the root.
- **One device table of 64K entries, 2 MBytes, the largest (MMIO 0000h).** A DeviceID beyond the table would have its
  requests blocked, and IVRS needn't list them all: hot-plugged devices, phantom functions, and bridges' aliases
  (virt-arch, 2026-12-05).
  - Every entry is valid, with valid translation fields (V and TV set). An entry with V clear lets DMA through
    untranslated (§2.2.2.1, Table 8), unlike VT-d's not-present context entry, which blocks it.
  - Each entry sends its device to the root identity domain: DomainID 1, Mode 4 with the domain's root, and IR and IW
    set.
  - I is clear, so pretranslated and translation requests are aborted (Table 64), and devices' own IOTLBs never
    hold a translation, which is why hv never needs INVALIDATE_IOTLB_PAGES (§2.4.4). IoCtl is 00b, so port I/O is
    aborted.
  - SysMgt is the value that IVRS's device entries give the DeviceID (their DTE setting, Table 106), or 00b where
    they give none. hv reads the entries of the IVHDs that it reads as Linux does: a range covers every DeviceID up
    to its END_OF_RANGE, an alias's entry also covers its alias, and values combine bit by bit where entries overlap
    (`amdvi::sysmgt`). None of its values lets a device reach memory except through the domain (Table 7), so only
    that bound is verified, and the tests and the `amdvi-ivrs` fuzz target check the coverage.
  - EX, SD, guest translation, the host's accessed and dirty updates, and PPR are off.
  - IV is clear: hv remaps no interrupts in v0, as on VT-d, so interrupts pass unmapped (Table 9), and the x2APIC
    stays locked ([svm-backend.md](svm-backend.md)). hv, like Linux without interrupt remapping, relies on the IOMMU
    taking the root's MSIs, writes to FEE0_0000h to FEEF_FFFFh, as interrupts. The specification leaves the window's
    handling to the implementation (§2.1.1, §2.2.9), and `amdvi` models both readings (`msi_as_memory`), under each
    of which the root's DMA stays isolated: what's at stake is the root's interrupts, its availability, not
    isolation. QEMU's AMD IOMMU takes them as interrupts.
- **The identity domain's I/O page tables, in AMD's format (§2.2.3).** They map what VT-d's identity domain maps:
  every frame below the end of the platform's memory except hv's, the IVMD ranges counting toward that end as the
  RMRRs do, and except the root's page of all ones ([below](#amd-vi-first)), which devices mustn't rewrite. They leave
  out FD_0000_0000h to FF_FFFF_FFFFh, even below that end on a machine with more than
  1012 GBytes: there, with HTRangeIgnore clear, the page tables decide access to the configuration, extended
  configuration, and IACK ranges (§2.1.2, Table 3). They map the IVMD ranges whatever their flags, even a range that
  firmware keeps from every device (§5.2.2.2, Tables 112 and 113). The domain is the root's passthrough, as Linux's
  iommu=pt is, and one domain for every DeviceID couldn't follow types 21h's and 22h's per-device rules anyway. So
  keeping a device from such a range is the root's call; hv still reserves every IVMD range from its own allocations
  and from the root's RAM.
  - They have four levels, which every IOMMU supports (HATS). Each directory entry names the level right below
    it, and the entries hold no reserved bits. They use 2-MByte and 1-GByte pages where those fit; those page sizes
    need no capability, so the tables stay small whatever the memory size.
  - Not-present entries are all zero. A walk that faults may still leave its entry cached (§2.1.3), and a zero
    entry grants nothing that way.
  - hwspec's `tables_well_formed` and `nonpresent_inert` state these properties for the driver's proofs.

An IOMMU that has the virtualized IOMMU (vIommuSup, MMIO 0030h) decodes two more MMIO regions, which firmware places
(§2.10.2): the Virtual Function MMIO region, a 4-KByte page for each of the 64K GuestIDs, 256 MBytes (§3.6), and the
Virtual Function Control MMIO region, 64 bytes for each, 4 MBytes (§3.5). hv never enables the vIOMMU (step 4), and
keeps the regions that firmware enabled from the root like the register windows, so that nothing rests on what
accesses to them do while it's off.
- **Where they lie:** their bases are in a vendor-specific capability block of the IOMMU's function (CapID 09h,
  CapType 01h), each with an Enable bit, which makes the IOMMU decode the region at its base and locks the base
  (§3.3). *hv's reading:* the Enable bits are bit 0 of the block's Offsets 08h and 10h, the bases' low halves, which
  §3.3's base fields name at offsets 110h and 118h, not the block's. While it checks the function, before the frame
  table and on the bootstrap processor alone, hv walks the function's capability list through the configuration
  ports, from the Capabilities Pointer through each capability's pointer, and reads each such block's base
  registers. `viommu::find`'s proof shows that it takes every such block on the list, or refuses the list.
- **What hv keeps:** each region that firmware enabled, whole, which the frame table makes hv's, so that neither the
  root's nested tables nor the identity domain map it. *hv's reading:* a region whose Enable is clear doesn't
  decode, since §3.3 says only what a set Enable does. Only a configuration write enables it, which hv never makes,
  and the root can't, since hv hides the function ([below](#amd-vi-first)): the verified port policy drops the
  root's configuration writes to it (`lemma_config_hidden`, which amdvi-boot checks at run time on the function's
  command register, #2138), and amdvi-boot checks that the root can't reach it through the ports or its ECAM page
  (#2123). hv keeps nothing for a disabled region, whatever base it holds.
- **What hv refuses:** an IOMMU that reports the vIOMMU without such a block (above), whose regions it couldn't find.
  hv's log records each block's regions, or that the function has none. QEMU's AMD IOMMU has no vIOMMU, so only host
  tests and a run on AMD hardware cover a block (#2073).

Once hv has checked every IOMMU, and refused none, before it writes any IOMMU's registers, each goes through the
same steps:
1. Keep its bypasses off. Its exclusion range: ExEn and Allow clear (MMIO 0020h), so that no range bypasses the
   tables. And, where EFR reports PerfOptSup (bit 45), its Performance Optimization: PerfOptEn clear (MMIO 016Ch,
   bit 13), with which privileged integrated devices, such as GPUs, would reach memory without the IOMMU (§3.4.9).
   hv clears PerfOptEn while the IOMMU is off, and refuses an IOMMU on which it still reads set. AMD recommends
   setting it unless software translates those devices through the host tables, as hv does, so firmware may have:
   clearing it costs those devices only their fast path, and an access of theirs that the identity domain doesn't
   map shows up as an IO page fault, not as a way around it. hv's log records what firmware left there, and in the
   control register, before hv writes either. The third bypass, memory address routing (MarcEn), stays off with the
   control register's other unused features (step 4).
2. Point it at hv's device table, its command buffer, and its event log (§3.4.1).
3. Set Coherent, so that its device-table reads snoop the CPU caches. SD clear does the same for its walks, and it
   reads its command buffer coherently too (§2.4). So AMD-Vi doesn't rely on CLFLUSH, which AMD's processors don't
   order with writes to other lines (APM Vol. 3): hv's table memory still flushes each changed line, as for VT-d, but
   what puts hv's stores before the register write that tells the IOMMU to look is AMD64's store order (APM Vol. 2
   §7.4.2).
4. Turn on the event log, the command buffer, and translation (IommuEn), with the event interrupt off. hv polls the
   event log, as it polls VT-d's fault records. The control register's other features stay off, device table
   segmentation, guest translation, PPR, MARC, the virtualized IOMMU, and interrupt remapping's among them, as `amdvi`
   assumes (§3.4.1), and so do the bits that the specification reserves outright (49 and 57), which software writes
   as 0 (§3). hv assumes,
   from that rule, that a later revision keeps 0 as the behavior that revision 3.11 describes. hv writes the
   read-only CRW (bits 21:18) back as read, and keeps SlfWBdis (bit 23), which the specification names without
   describing, as firmware left it, as Linux does. With
   guest translation off (GTEn), the IOMMU processes no PASID TLP prefix, so it aborts every request whose first TLP
   prefix is one, whatever its address (§2.2.7.7, §2.5.9, Tables 50 and 64): devices reach memory only through the
   domain's tables. The specification leaves undefined what the IOMMU does with a PASID TLP prefix behind another
   prefix (§2.2.7.7), so `amdvi` leaves such requests out, and AMD-Vi's DMA isolation assumes that no device sends one.
5. Invalidate everything with INVALIDATE_IOMMU_ALL (§2.4.8), which hv requires, then issue COMPLETION_WAIT and
   wait for its store (§2.4.1).

Only then does hv treat its own memory as DMA-protected, as once VT-d's units are up.

**At run time,** hv invalidates after every change to the device table or the domain's tables, including an entry
going from not present to present, which the IOMMU may hold as a fault.
- A table change gets INVALIDATE_IOMMU_PAGES for the domain.
- A changed device-table entry gets INVALIDATE_DEVTAB_ENTRY. That command leaves cached translations alone (§2.4.2),
  and `amdvi`'s cache model lets them keep the IR and IW that they were filled with. So an entry whose translation
  fields, permissions, or DomainID change also gets INVALIDATE_IOMMU_PAGES for its old domain.

hv sends each sequence to every IOMMU, since each caches the shared tables, and waits for each IOMMU's own
COMPLETION_WAIT, which also drains the DMA that relied on what was invalidated (§2.4.11.2). Until `amdvi` models their
order (§2.4.11.1), a COMPLETION_WAIT sits between an INVALIDATE_DEVTAB_ENTRY and a later INVALIDATE_IOMMU_PAGES. In
v0, the entries change only at boot, and the domain's tables only as deposits and withdrawals move pages between the
root and hv. A deposit that hides pages ends with one drain, the domain's INVALIDATE_IOMMU_PAGES on every IOMMU,
before it returns, as on VT-d. Unlike VT-d's units, which cache no absent translation, an AMD IOMMU may hold the walk
that faulted on a hidden page, so a call that reveals pages, a withdrawal or a deposit that undoes its hide, also ends
with one (`Iommu::REVEAL_DRAINS`). A failed request may not have invalidated, so hv stops, naming the IOMMU: after a
halt or a time-out. COMPLETION_WAITs store fresh data below 2^32; once it is used up, after 2^32 - 2 requests, every
COMPLETION_WAIT has finished, so hv zeroes the word with the next request, whose data starts at 1 again.

**The event log.** hv reads each IOMMU's event log when it reads VT-d's fault records: at the end of boot, and after
the root's LogRead and Stats calls, at most 64 reports a call. It takes the entries between its head and the tail
pointer, moves the head pointer past each (§2.5, §3.4.15), and logs each event as it logs VT-d's faults: the device,
the address, the request, and the reason, as hv-hwspec's `amdvi::event` reads them. It reads EventOverflow before the
tail, so it reports an overflow, and restarts the log (§2.5.1), only once it has read every entry.

**The IOMMUs' PCI functions.** Each IOMMU is also a PCI function, at the IVHD's DeviceID on segment 0. Its
configuration space holds its capability block, its command register, its MSI capability, and registers that the
specification leaves to the implementation. hv keeps all of it from the root, as it keeps the register windows, so
that the root can't reprogram an IOMMU that hv owns (virt-arch, 2026-12-05).
- **The root finds no function there.** Reads of the function's configuration space return all ones, through the
  configuration ports and ECAM alike. The ports drop its writes. An ECAM write faults, since the page that the root
  reads is read-only, and it's a root failure, as an access to the registers is. A correct root never writes there:
  the root's ACPI view has no IVRS, so the root has no driver for the function, and Linux's enumeration stops at a
  vendor ID of FFFFh. A read-only function would take the enumeration's writes, which size BARs and toggle
  decoding, and hv would have to emulate them.
- **The configuration ports:** hv intercepts 0CF8h and 0CFCh to 0CFFh, holds CONFIG_ADDRESS itself, and answers
  the CONFIG_DATA accesses that address an IOMMU's function ([root partition](root-partition.md#intercepts)).
- **ECAM:** the function's 4-KByte page, at MCFG's segment-0 base plus its bus, device, and function, is MMIO that hv
  keeps, like the register windows. So neither the root's NPT nor the identity domain maps it, and the root's NPT
  maps a read-only page of all ones at its address instead
  ([root partition](root-partition.md#what-the-root-sees)). MCFG only describes the window that the processor
  decodes (on AMD's, MMIO_CFG_BASE_ADDR, which the root can't write), so hv doesn't take it on trust: it refuses an
  IOMMU whose bus MCFG's segment-0 entry doesn't cover, since that bus may decode anyway, and, before it hides the
  page, it checks that the page holds the function: its vendor and device ID, and its capability block's base
  (Capability Offset 04h and 08h), which tells one IOMMU from another of the same kind once it's the IVHD's, read the
  same there and through the configuration ports. So hv compares them once the block holds it: right
  away where firmware locked the block, and after hv writes the base otherwise (below), since before then two IOMMUs
  of the same kind may read alike. Reading the processor's own decode instead would need AMD's per-family registers.
  The root's tables alias every hidden function's page from one bus-0 frame, so hv refuses IOMMUs whose pages lie in
  segment-0 entries with different bases (above).
- **The page of all ones** is the boot pool's last frame, which hv's heap never hands out (`frames::ones`), and the
  frame table labels it reserved, never hv's, its pool's, or the root's RAM, so T2 is unchanged: the root's memory map
  reserves it, the identity NPT and the identity domain leave it out, so that neither the root nor its devices can
  rewrite it, and the root's NPT maps it only at the hidden functions' ECAM pages, read-only. hv fills it with 0xFF,
  writes it back from the caches, and fences, before any table maps it, so that those UC pages read all ones on every
  CPU.
- **The capability block's lock:** before the root runs, hv reads the capability block through the configuration
  ports, at the IVHD's capability offset. Where firmware set Enable (Capability Offset 04h), the block is locked, and
  hv refuses an IOMMU whose base isn't the IVHD's. Where firmware left Enable clear, the base means nothing yet, since
  the window doesn't decode: hv writes the IVHD's base, its high half first and then its low half together with
  Enable, in one write, as §3.2 allows, and reads the block back, with Enable set. Enable makes the register window
  decode, and locks the block's RW registers until reset (§3.2): a claim that hv relies on, as defense in depth.
  Under `unsafe_unlocked_platform`, which lets a lock stay open, hv takes a block that reads back the IVHD's base with
  Enable clear, and warns that it stays unlocked. QEMU's AMD IOMMU needs that: its capability registers are
  read-only, with the IVHD's base and Enable clear, and its window decodes there anyway. On hardware, a window that
  doesn't decode reads all ones, whose HATS is the reserved 11b, so hv refuses the IOMMU anyway (above).
- **What stays open:** the host bridge's SMN registers and the data fabric's routing registers still reach the
  IOMMU's internals. AMD's Secure Processor reaches memory without it, and so does its integrated graphics, at least
  the memory that firmware sets aside for it (#2867). All of them belong to AMD's lock model
  ([open points](#open-points)). Until it lands, hiding the function is defense in depth, and hv starts on AMD
  platforms only with `unsafe_unlocked_platform`. hv also refuses to start where firmware enabled a vIOMMU region
  past the frames that the frame table describes (above both 4 GiB and the end of RAM), since the table can't make
  it hv's there, until a machine shows that the table must hold MMIO there: widening the frame table is the owner's
  decision, since VT-d's path shares it. hv's log gives each region's base, so a run on AMD hardware records where
  firmware puts them (#2073).

Where no IVRS lists an IOMMU, as on Intel's platforms, whose VT-d units aren't PCI functions, the configuration ports
stay native and ECAM stays identity-mapped.

## The BootInfo hand-off

BootInfo is the only interface between the trusted loader and hv. It's defined by the boot protocol in the shared
ABI crate, and carries:
- hv's console settings from the boot configuration: the serial port, the log level, and how long hv shows its panic
  screen before it resets the platform ([crash diagnostics](crash-diagnostics.md));
- the firmware's UEFI memory map, unchanged, which verified hv code parses; the ACPI RSDP, SMBIOS, and the GOP
  framebuffer mode;
- where the loader put hv, the root kernel, the initramfs, and the command line;
- hv's reserved memory, which the loader places below 4 GiB where it fits, for the hv-ctl device's ECAM range
  ([hv-ctl](hv-ctl.md)), and otherwise below 512 GiB when it can: hv's VT-d structures come from it, and a VT-d unit
  ignores address bits at or above its host address width, which is at least 39 bits on real hardware. Its size is
  the one that the boot configuration sets, plus 120 KiB for each partition up to the partition cap, which BootInfo
  carries too, plus 2 MiB and 16 KiB for the hv-ctl device's ranges;
- two more pages for hv, apart from the reserve and below 1 MiB, for starting the APs: the startup trampoline, which
  the SIPI vector names, and the PML4 that hv fills in for the APs to start on, which the trampoline loads into CR3 in
  32-bit mode, so it must lie below 4 GiB. Both end by 0x9F000, below the top 1 KiB of the 640 KiB of base memory,
  which Linux reads when it looks for an MP table, and which the root couldn't read in hv's pages;
- the persistent log region, 17 pages that keep hv's log across a warm reset, which the loader claims before anything
  else, at the address that its UEFI variable keeps, or none if it couldn't claim them
  ([crash diagnostics](crash-diagnostics.md));
- the initial page tables (an identity map plus the hv image), which hv replaces during early boot.

The loader enters hv on the bootstrap processor in 64-bit mode, at CPL 0 and with interrupts off. `RDI` holds the
record's physical address, and `RSP` points into a stack that the loader allocated. The initial page tables use
4-level paging. They map hv's image at its link addresses in the higher half, and identity-map physical memory up to
4 GiB, the end of the framebuffer, or the end of the firmware map's highest range below 128 TiB, whichever is highest.
The firmware's GDT and IDT are still loaded, and they live in boot-services memory, so hv installs its own before it
reuses that memory.

The identity map takes 2-MByte pages for each gigabyte that holds memory, the framebuffer, or any of the first 4 GiB,
and leaves their memory types to the MTRRs. Firmware may list MMIO far above the memory: an EPYC 9554's does just below
64 TiB, which would take 256 MiB of tables, all hv's for good (#2963). So past the memory, each gigabyte takes one
1-GByte page, where the processor has them. The MTRRs may give such a page several types, which leaves the processor's
behavior undefined, unless the page asks for the strictest type itself (SDM Vol. 3A §14.11.9; APM Vol. 2 §7.7.4). It
does: it's UC, through PAT entry 3, and hvloader takes no such pages where firmware changed that entry. hv reads only
devices' registers and configuration space there: the IOMMUs' and the HPET's. The framebuffer keeps the smaller pages,
since the MTRRs may make it write-combining.

hv validates BootInfo in verified code before it uses it. Validation turns the record into the facts that later
proofs start from: for example, that the memory map is consistent, and that the payloads and hv's memory lie in RAM
without overlapping. The loader is trusted, but validation still guards against loader bugs and inconsistent
firmware data.

The firmware needn't sort its memory map: OVMF lists the RAM above 4 GiB before the MMIO below it. Validation
accepts the descriptors in any order as long as no two overlap, and then sorts them into the list of regions that
hv's frame table starts from, each with the class of memory that it holds. Special-purpose memory (`EFI_MEMORY_SP`)
is soft-reserved, not RAM, so hv's memory can't lie there; but since Linux's drivers can add it to the root's RAM,
validation keeps the framebuffer out of it and the entry identity map over it, as it does for RAM.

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
whose gates give #DF, NMI, and #MC stacks of their own (they can arrive on a broken stack); and starts its serial
console and the log ring, with BootInfo's console settings once its magic and version match. Before the log, it
turns caching on: firmware may leave CR0.CD or CR0.NW set, and with CD, NW stops the caches' coherency, on which
the state that hv's CPUs share relies, so hv clears both, after a WBINVD, and logs that they read clear. The APs
take this CR0 over, and VM entries never load either bit, so no CPU and no guest runs with NW. These tables live in
hv's image, so until VT-d is up, they're exactly as exposed to DMA as hv's code. Then hv validates BootInfo; if the
record is invalid, hv logs why and stops. Only then does it start the GOP console, which clears the framebuffer at
once: validation has checked that the framebuffer holds no memory that may become RAM, so a bad record can't make
hv draw over its own memory.

Until hv runs partitions, every exception is fatal, but a #GP at one of the few instructions whose fault hv expects:
a WRMSR that hv issues for the root, which the processor may refuse. hv lists those instructions in a fixup table
and resumes after them, reporting the refusal. Otherwise hv logs the exception, its error code, where it happened,
and the registers, then stops as after a panic. A fault while it reports one stops it at once.

## Starting hv's CPUs

The bootstrap processor lists the CPUs from the MADT: itself first, then the other enabled processors that run root
vCPUs with SMT off, then the SMT siblings. With SMT off, the first hardware thread of each core, by the SMT field of
the x2APIC ID (CPUID leaf 0x0B), runs a root vCPU. The bootstrap processor takes its core's slot, so every other thread
of that core is a sibling. If CPUID doesn't give that field, or gives it too few bits for the threads that it counts in
a core, as some processors with SMT do, which threads share a core is unknown. So it is where one of the other topology
leaves, 0x1F and AMD's 0x8000_0026, isn't empty and doesn't give the same field, since the root's kernel goes by those
first, and would tell a core's threads apart differently. Then only the bootstrap processor runs a root vCPU, and SMT
stays off even where `hv.toml` turns it on (`topology::thread_bits_from_cpuid` and `smt_on`). With SMT on, every listed
CPU runs a root vCPU, and the list keeps the same order. A CPU's
index is its place in the list, so root vCPU *i* runs on CPU *i*. hv-smp proves that the list holds each CPU once, with
those that run root vCPUs with SMT off first (`topology::spec::listed`). So, as the threads of a core share their
x2APIC IDs' bits above the SMT field (SDM Vol. 3A §11.9; AMD's APM Vol. 3, §E.3.8), each CPU that runs a root vCPU with
SMT off is its core's first on the list (#2390). For now, hv runs on at most 64 CPUs, and refuses to start where the
firmware lists more processors ([below](#every-processor-runs-hv)). The bootstrap processor lists the
CPUs, and calibrates the TSC, before it moves onto its own page tables: until then, the entry page tables' identity map
reaches the ACPI tables and the HPET's registers.

Before the IOMMUs come up, hv sends every other processor an INIT, whether it's listed or not (hv-smp's verified
`startup::init_others`; SDM Vol. 3A §11.4.4.1). The firmware leaves the processors that it started in a loop, which
EDK2 keeps in reserved memory, and that's the root's. The threat model has no malicious DMA until the IOMMUs translate,
but from then on, a device could write there, and later the root, and a processor in the loop would run what they wrote,
outside hv. After the INIT, it waits for a start-up IPI. Linux sends its CPUs an INIT before a kexec for a like reason:
the new kernel may write over the loop in which the old one left them (its commit 45e34c8af58f). The bootstrap
processor sends the INIT in x2APIC mode, while the others' local APICs may still be in xAPIC mode. We know of nothing in
the SDM on a broadcast across the two. In one test on hardware, for QEMU, one to FFFFFFFFH arrived there
([its list](https://lists.gnu.org/archive/html/qemu-devel/2023-04/msg01226.html)). If the INIT didn't arrive, the APs
would take no start-up IPI, and hv would refuse to start.

The INIT has its price, which lasts until each AP's start, and for good on a processor that the MADT doesn't mark as
enabled:
- **An SMI takes longer.** A processor that waits for a start-up IPI takes no SMI: the SMI stays pending, and comes
  before the processor's first instruction (SDM Vol. 3C §34.2). EDK2's SMI handler waits up to two seconds for a
  processor that doesn't come (`SmmWaitForApArrival`, with the defaults of its two timeouts), unless the platform's code
  says which ones are blocked. So an SMI may hold hv for two seconds, and then each AP that starts. That's why an AP
  gets ten seconds to come online (below).
- **A broadcast machine check shuts the machine down.** The INIT clears CR4.MCE (SDM Vol. 3A Table 12-1), and hv sets it
  again only as an AP starts. Linux's commit accepts the same for its CPUs.

Later, on its own page tables, hv starts each AP in turn with the rest of the SDM's sequence: a start-up IPI, 200 µs,
and a second one. The start-up IPI points at the page below 1 MiB that hvloader reserved for the trampoline. hv copies
the trampoline there, with the bootstrap processor's CR0, CR4, and EFER, and the AP's stack and entry point. In the
second page, hv builds the PML4 that the APs start on. Through three tables from the boot pool, it maps the trampoline
at its own address, executable and read-only. Its upper half is that of hv's page tables: hv's image and the direct
map. The trampoline goes from real mode through protected mode into 64-bit mode on these startup tables, and loads their
PML4 into CR3 in 32-bit mode, which the page's place below 1 MiB allows.

The AP then:
- moves onto hv's page tables, with the protections that their entries assume, before it touches anything
  outside hv's image;
- loads its own GDT, TSS, and IDT, with CR4.MCE already set where CPUID reports machine-check exceptions;
- switches its local APIC to x2APIC mode;
- marks itself online.

An AP gets ten seconds to come online: milliseconds suffice on hardware, but an SMI may hold it (above), and an emulator
on a busy host can take more than a second. If one isn't online by then, hv starts no other, and refuses to start
(below). It couldn't use the trampoline's page again: the page holds one AP's stack and per-CPU data at a time, and the
late AP may not have read its own yet. If hv wrote the next AP's there, both could run on one stack, as one CPU. So every
CPU that runs a root vCPU comes online and enters its root vCPU's loop (`root::run`), and every other AP parks in hv,
where NMI kicks reach it.

Before any guest runs, hv also refuses to start where an online CPU is known to lack a fix against speculation
that hv needs there, such as IBPB, and names what each such CPU lacks (hv-vp's verified `SpecCtrl::refusal`;
[speculation mitigations](partitions-and-world-switch.md#speculation-mitigations)). hv loads no microcode, so on a real
machine, only newer firmware brings a fix. On a test setup whose outer hypervisor hides the fixes,
`unsafe_missing_microcode = true` in `hv.toml` lets hv start.

### Every processor runs hv

hv starts the root only once every processor that the firmware lists runs hv (#3107). On one that doesn't, the root
could run code of its own, with all of memory in reach, hv's included (T2). hv's INIT took it out of the firmware's
loop, but it waits for a start-up IPI (SIPI) now, and a device may send one. The SDM only reserves that delivery mode in
a device's message (110b, Vol. 3A §13.11.2), and Intel hardware has delivered it (Wojtczuk and Rutkowska, "Following the
White Rabbit: Software attacks against Intel VT-d technology", 2011, attack 1). AMD's IOMMU specification names start-up
among a device's interrupts (48882 §2.2.5). The root programs its devices, and hv remaps no interrupts in v0. The
processor would start in real mode below 1 MiB, in the root's memory.

So once hv has started the APs, it refuses to go on unless:
- every enabled processor in the MADT is online in hv, the SMT siblings that hv parks among them. It refuses more than
  64 as soon as it has read the MADT;
- each of them is in VMX operation or has SVM on, parked or not. In VMX operation, an INIT is blocked while hv runs,
  and causes a VM exit while a guest does, which hv drops, and there a SIPI is discarded (SDM Vol. 3C §26.8, §28.2).
  What's blocked waits for VMXOFF, which hv never executes on a CPU that's online. With SVM on, VM_CR.R_INIT turns an
  INIT into #SX, which stops hv (APM Vol. 2 §15.28). hv can't use a CPU on which that bit doesn't stick, unless a
  hypervisor runs hv, which may not model it ([SVM backend](svm-backend.md#open-points)). Outside both, a device could
  send the CPU an INIT, and then a SIPI. Where the bootstrap processor has neither, hv runs no root, so the others
  needn't have them, either;
- the MADT lists no processor that the platform can turn on while the root runs, one that is Online Capable but not
  Enabled (ACPI 6.5 §5.2.12.2). It would come up outside hv, waiting for a SIPI. None of the 662 machines in
  [linuxhw/ACPI](https://github.com/linuxhw/ACPI), a public collection, lists one, nor does QEMU for its hot-pluggable
  CPUs.

hv-smp's verified `startup::check` decides it, from what the bootstrap processor finds in the CPUs' data, and gives an
`AllInHv`. What the root's vCPUs share holds one (`root::share`), so there's no root without it. What each AP checks of
itself comes first ([above](#vt-d-first)): an AP whose SMRR differs is refused for that, as is one on which firmware
left on a feature that writes memory by itself.

That the MADT marks every processor that can run code, now or later, is the firmware's word
([threat model](../threat-model.md#assumptions)). If the firmware started one without marking it, hv's INIT leaves the
root one way to it, a device's SIPI. An SMI doesn't run there either, though its handler would start in the root's
memory, at 38000H, if firmware never moved that processor's SMBASE (SDM Vol. 3C §34.4). The INIT doesn't reach a
processor whose local APIC firmware turned off, as it has to with x2APIC IDs from 255 where it hands over in xAPIC mode
(Vol. 3A §13.12.8.1). That one stays in the firmware's loop, which the root can write (#3146).

## Root construction

Before the first root VM entry, hv builds:
- an **identity EPT** (guest-physical = host-physical) over all RAM except hv-owned frames, with MMIO passed
  through except the IOMMU registers;
- a **root ACPI view** ([below](#the-roots-acpi-view)): root-owned copies of the RSDP, RSDT, and XSDT without
  DMAR, and of the MADT without the parked SMT siblings, if SMT is off, with fixed checksums and every table address
  validated;
- the **VT-d root identity domain**, already active since the VT-d step, which leaves out hv's frames;
- the **partition table**, without children, for the partition identifiers that the boot configuration allows
  ([hypercall dispatch](hypercall-dispatch.md#construction-at-boot));
- the **Linux boot parameters**: an e820 map built from the frame ownership table, the command line, the initrd,
  the root RSDP's address, the framebuffer description for efifb, and hv's EFI system table, which leads the root
  to SMBIOS ([below](#the-linux-boot-protocol-contract));
- **x2APIC mode** on every LAPIC, so the root starts in x2APIC mode and hv needs to intercept only the x2APIC ICR.

The root's runtime contracts (LAPIC, NMIs, memory types, CPUID, intercepts) are on the [root partition](root-partition.md) page.

### The root's ACPI view

The root reads ACPI through copies that hv builds in a block of the root's memory below 4 GiB, where the RSDT's
32-bit entries reach them too. The root's boot parameters point at the root's RSDP, and the root follows the
addresses from there, as it would on bare metal:

```mermaid
flowchart LR
    subgraph view["Root memory, reserved in its e820 map"]
        RSDP["Root RSDP"]
        XSDT["Root XSDT"]
        RSDT["Root RSDT"]
        MADT["Root MADT:<br/>root vCPUs only"]
    end
    subgraph firmware["The firmware's ACPI regions"]
        FADT["FADT"]
        TABLES["Every other table"]
        DSDT["DSDT and FACS"]
        HIDDEN["DMAR and MADT:<br/>never listed"]
    end
    RSDP --> XSDT
    RSDP --> RSDT
    XSDT --> MADT
    RSDT --> MADT
    XSDT --> FADT
    RSDT --> FADT
    XSDT --> TABLES
    RSDT --> TABLES
    FADT --> DSDT
```

- **No DMAR or IVRS.** hv owns the IOMMUs, so the root's RSDT and XSDT list the firmware's tables in their order,
  without the DMAR and the IVRS, and with the root's MADT in place of the firmware's.
- **Only the root vCPUs in the MADT.** The MADT copy drops the local APIC and local x2APIC structures of every
  processor that isn't a root vCPU, such as the SMT siblings that hv starts once and then parks while SMT is off; with
  SMT on, they're root vCPUs and stay. Its list of root vCPUs, by x2APIC ID, is the one that the ICR intercept uses,
  with one exception in v0: it still lists a CPU with the root role that came online but doesn't run guests, because
  it isn't in the backend's operation or the bootstrap processor left it out of the shared capabilities
  (`RootBackend::runs_guests`). That CPU runs no root vCPU, so an INIT or SIPI to it starts nothing, and Linux gives
  up on it after its start-up timeout. A CPU with the root role that doesn't come online stops hv's boot instead
  ([above](#starting-hvs-cpus)). Every other structure stays as it is, so the root sees the physical APIC IDs.
- **Validated table addresses.** Every firmware table in the view, whether the root's RSDT and XSDT list it or
  the FADT points at it as the DSDT or the FACS, lies whole within one of the memory map's ACPI regions, with a
  valid checksum if it has one. Otherwise hv stops the boot: in v0 it refuses an invalid table rather than leave it
  out of the root's view (owner decision, 2026-12-02), until real firmware shows that it must be more lenient. So the
  root's tables never lead into hv's memory or into RAM. Other addresses, such as device registers and AML's
  operation regions, stay as the firmware wrote them, and the root's EPT keeps hv's memory out of their reach.
- **Reserved memory.** Without the DMAR and the IVRS, the root can't learn the RMRRs and the IVMDs, the memory that
  devices keep using for DMA. So its e820 map reserves every RMRR, and the range of every IVMD that reports any
  memory, of any type and with any flags, rounded out to whole pages: an IVMD's range may start and end anywhere
  (Table 112), and devices may use every page that it touches. It also reserves the pages of the view and the
  firmware's ACPI regions. An IVMD whose range runs into the address space's last page leaves hv running without a
  root.
- **The hv-ctl device.** Where hv takes the [hv-ctl device](hv-ctl.md#where-it-appears)'s frames at boot, the e820
  map reserves its ECAM range and leaves its register window out, and the view gains an MCFG entry and an SSDT for
  the device's segment, where a segment is free ([#2068](https://github.com/nanvix/hv/issues/2068)):
  the root's MCFG, a copy of the firmware's, or a fresh one if the firmware has none, with the device's allocation
  added, takes the place of the firmware's, and the RSDT and XSDT list it and the SSDT last.

The construction is verified against a byte-level specification of these rules, and host tests rebuild the view
from QEMU's tables and parse it back with hv's ACPI parsers.

## AP start: the INIT/SIPI state machine

The root starts its own APs, as on bare metal, by writing INIT and SIPI to its interrupt command register (ICR).
That's the x2APIC ICR MSR, the only APIC register that hv intercepts; there's no xAPIC MMIO trapping. INIT and SIPI
become hv's own signals to the root vCPUs they address, and never reach a thread that isn't a root vCPU, such as a
parked SMT sibling. hv re-sends every other IPI to the root vCPUs it addresses
([root partition](root-partition.md#the-lapic-contract)). So the root can never start a CPU outside hv's control.

On every platform, INIT and SIPI for the root's CPUs are hv's own signals, not the hardware's, and hv never uses the
wait-for-SIPI activity state. Nested VMX has no such state, and it drops an INIT sent to a CPU that runs a
partition, so one verified state machine per root vCPU serves bare metal and nesting alike. A root vCPU that waits
for a SIPI is never entered: its CPU stays parked in hv. The APs start that way, as if firmware had sent them INIT.

```mermaid
stateDiagram-v2
    direction LR
    [*] --> WaitForSipi: root vCPU i, an AP, its CPU parked in hv
    [*] --> Active: root vCPU 0, the BSP, at the Linux entry point
    WaitForSipi --> Active: SIPI with vector v, real mode at CS = v << 8, IP 0
    Active --> WaitForSipi: INIT, reset to the architectural INIT state
    WaitForSipi --> WaitForSipi: INIT again, reset again
```

A SIPI to an active root vCPU is ignored, as on hardware (Linux sends two), and so is the de-assert form of INIT.
An INIT aimed at the root's BSP, for example by an INIT to all CPUs but the sender, would restart it at the
firmware's reset vector, which hv can't run for the root, so hv resets the platform, as for a root triple fault.
CPU hotplug takes the same path: Linux brings an offlined CPU back with another INIT-SIPI-SIPI. A native INIT, such
as one that a device sends without interrupt remapping, causes an INIT exit on bare metal, and hv drops it: the
root's INITs reach hv only through the ICR.

```mermaid
sequenceDiagram
    participant S as hv on the sender's CPU
    participant T as hv on the target's CPU
    Note over S: the root's ICR write exits:<br/>INIT or SIPI for root vCPU t
    S->>T: latch the signal in t's INIT/SIPI latch, in order
    S->>T: post a root-signal mailbox request, NMI kick
    Note over S: resume the sender: the ack only means receipt
    Note over T: at the next safe point (after the NMI exit,<br/>before any root VM entry, or in the parked loop):<br/>apply the latched signals in order
    Note over T: INIT: leave the root vCPU, reset it, and park<br/>SIPI: enter the root vCPU at the vector
```

hv delivers the signals through the target CPU's mailbox ([root partition](root-partition.md#the-nmi-policy-mailboxes-and-kicks)):
the sender latches each signal in the target's per-CPU INIT/SIPI latch, which keeps their order, posts a mailbox
request, and kicks the target with an NMI. The target applies the latch at its next safe point, so applying it
equals applying the signals in the order they were sent. The sender never waits for that: the mailbox's
acknowledgment means that the target received the request. A verified protocol shows that the target takes every
latched signal once, in the order in which the latch got them.

A kick can land while the target is between its last look at the latch and the entry into its root vCPU, which
would then run with the signal latched and nothing to make it exit, as an AP that Linux took offline, halted with
interrupts off. So each CPU has a gate, which senders set after they latch, and hv's VM entry is restartable from
its check of the gate: hv's NMI handler moves an NMI that lands in that window back to the check, and a closed
gate sends the target back to its latch before it enters. A child's VP enters through the same window, so the gate
holds its entry back too, and its run ends. A verified model of this protocol shows that a CPU never runs a guest, its
root vCPU or a child's VP, while it holds a signal for the root's vCPU whose kick it acknowledged
(hv-vp's `signal::window`).

## The Linux boot-protocol contract

hv implements the Linux x86 boot protocol for one kernel, `kernel-hv`, and a
[checklist](../linux-boot-checklist.md) pins every detail of it.
The setup is verified, and tests cover non-default load addresses, a large initrd, a fragmented e820 map, and SMP.

hv takes a relocatable bzImage with boot protocol 2.12 or later and a 64-bit entry point, and starts it as a 64-bit
boot loader would. Besides the kernel and the initrd, everything that the kernel reads at its entry lies in two
blocks of the root's memory below 4 GiB:

```mermaid
flowchart LR
    subgraph boot["Boot block: RAM in the e820 map"]
        BP["Boot parameters"]
        PT["Identity page tables"]
        GDT["GDT"]
        CL["Command line"]
        EXT["e820 entries past 128,<br/>in a setup_data node"]
    end
    subgraph fw["Firmware block: reserved in the e820 map"]
        ACPI["The root's ACPI view"]
        ST["EFI system table,<br/>without runtime services"]
        CT["EFI configuration table"]
        MM["EFI memory map,<br/>the e820 map's mirror"]
    end
    SM["The firmware's<br/>SMBIOS entry points"]
    BP --> CL
    BP --> EXT
    BP --> ACPI
    BP --> ST
    BP --> MM
    ST --> CT
    CT --> ACPI
    CT --> SM
```

| Area | Contract |
|---|---|
| Placement | Each object goes at the lowest address its constraints allow, in this order: the kernel's window of `init_size` bytes, aligned to `kernel_alignment` and at or above `pref_address`, so the kernel runs where hv loaded it, below 4 GiB, or below 512 GiB with `XLF_CAN_BE_LOADED_ABOVE_4G`; a copy of the initrd, only if hvloader's is out of the kernel's reach; then the boot block and the firmware block. Nothing goes below 1 MiB, which the root keeps for its real-mode and paging trampolines, and nothing overlaps what hvloader loaded |
| Boot parameters | The kernel's own setup header with the loader's fields; e820 from the ownership table (hv's frames are never usable RAM; RMRRs, IVMD ranges, ACPI regions, and the firmware block are reserved), its first 128 entries in the boot parameters and the rest in a `setup_data` node; the command line; the initrd; the root RSDP's address; `screen_info` for the GOP framebuffer, as the EFI stub fills it in; `efi_info` |
| Command line | The one from `hv.toml`, then `efi=noruntime nmi_watchdog=0 mem_sleep_default=s2idle nohibernate x2apic_phys`, last so that they take precedence over the same parameters earlier on the line. The reasons: the root has no runtime services, hv's kicks are NMIs, hv lets the root enter no sleep state but S5, so suspend stays in s2idle and hibernation is off, and without interrupt remapping, device interrupts reach every CPU only in x2APIC physical destination mode ([root partition](root-partition.md#the-lapic-contract)). hv refuses a command line with a NUL byte; with a `--` token, quoted or not, after which Linux would hand hv's parameters to init; or with an unpaired double quote, after which Linux would read them as part of a quoted value. The consoles are `hv.toml`'s choice, and the root's serial console must be a port other than hv's: with hv on COM1, the default, it's COM2 (`console=ttyS1`) |
| SMBIOS | The root finds the firmware's SMBIOS entry points as on a UEFI boot, in an EFI configuration table: hv's own EFI system table, without runtime or boot services, lists them and the root's RSDP. An EFI memory map that mirrors the e820 map comes with it, since Linux's KASLR prefers that map to e820 |
| Entry state | The 64-bit entry point, 0x200 past the load address, in long mode on hv's identity page tables (the first 4 GiB and the kernel's window, with 2 MiB pages), with hv's flat GDT (`__BOOT_CS`, `__BOOT_DS`), interrupts disabled, the LAPIC in x2APIC mode, and RSI pointing at the boot parameters |
| Not provided | UEFI runtime services: the root has no efivars, and `efi=noruntime` keeps Linux from calling any |

### Booting the root kernel

hv sets the root kernel up at boot, and only if it runs a root: after the IOMMUs are up and hv has built the root's
identity tables, its EPT, or its NPT under SVM, and before it moves to its own page tables, while the entry identity
map still reaches the ACPI tables and the payloads that hvloader loaded. The setup doesn't depend on the backend.

1. It parses the root's bzImage, and narrows the memory map to the RAM that the root owns in the frame table, so
   hv's memory and the RMRRs become reserved.
2. It sizes the boot and firmware blocks for the longest e820 map that the reserved ranges can make. Each of them
   splits one entry into three at most: the RMRRs (at most one per 24 bytes of the DMAR), the IVMDs' ranges (at
   most one per 32 bytes of the IVRS), the ACPI view, and the EFI tables. The EFI memory map caps the map at 6,548
   entries.
3. It places the kernel, the initrd, and both blocks in the root's free RAM (the Placement row above), copies the
   kernel's protected-mode code there, and copies the initrd if the kernel can't reach hvloader's copy.
4. It builds the root's ACPI view in the firmware block, reserves the RMRRs, the IVMDs' ranges, the view's pages,
   and hv's EFI tables in the root's map, then writes the EFI tables and the boot block.
5. Once the root partition is ready, the bootstrap processor's root vCPU starts in the entry state above, through
   the control block of the root's backend, whose CR4 also holds the bits that the backend fixes: VMXE under VMX,
   and none under SVM ([root partition](root-partition.md#intercepts)).

The view lists every CPU that hv gives the root, because the APs start later: an AP that fails to come up gets no
root vCPU, and Linux gives up on it after its start-up timeout. If a step fails, hv logs why and runs no root.

## Design rationale

hv boots the root directly after ExitBootServices, rather than late-launching under the running firmware and
chain-loading GRUB (PLAN.md §2.2). hv owns the machine from the hand-off on: no firmware runs beside it, and there's
no running firmware to virtualize. The root starts from a small, verified hand-off instead of whatever firmware and
GRUB leave behind. The cost is the loss of UEFI runtime services in the root. hvloader replaces Azure Linux's shim
and GRUB path, and the root disk keeps its own ESP for recovery boots without hv.

The root gets SMBIOS through an EFI system table of hv's rather than a copy of the SMBIOS entry point in the legacy
BIOS area at 0xF0000. On EFI boots, Linux reads SMBIOS only from the configuration table. UEFI firmware needn't
keep that area as writable RAM, since the chipset's shadowing decides what it is. The configuration table also
carries the root's RSDP, for tools such as kexec that look for it there. The cost is a second memory map, which hv
keeps identical to the e820 map, and `efi=noruntime` on the command line, because the table has no runtime
services.

## Open points

- More host bridges for the lock-bit check (`vtd-iommu`): the other lines of the 11th to 14th generations, as their
  datasheets' register volumes are reviewed, and the older families, whose memory map has lock bits but no
  IA_UNTRUSTED, which would also need a root policy over the host bridge's registers (the owner's call).
- The register state that INIT and SIPI give a root vCPU (`root-vmx`).
- Exercising firmware VT-d takeover on the bare-metal test machine if QEMU can't, and the protected memory regions'
  turn-off, which QEMU's unit, having none, can't show (`vtd-iommu`).
- AMD-Vi before hv starts on AMD hardware without the override ([AMD-Vi first](#amd-vi-first); `vtd-iommu`, with
  the M8 lead):
  - **Firmware's IOMMU.** hv refuses an IOMMU that firmware left enabled, and names it, rather than take it over.
    The specification starts an IOMMU only after reset (§2.3.1), and doesn't say whether a running IOMMU switches to
    a new device table without a window. The AMD bare-metal run shows whether firmware leaves one on.
  - **AMD's lock model.** hv hides each IOMMU's PCI function and locks its capability block
    ([AMD-Vi first](#amd-vi-first)). The host bridge's SMN index and data registers (00:00.0's configuration offsets
    60h and 64h, and B8h and BCh) and the data fabric's routing registers still reach the IOMMU's internals, and could
    remap configuration or MMIO space. Linux needs SMN, for k10temp and amd_nb among others, so the root can't lose
    it. A policy over these registers needs AMD's per-family register references, as Intel's host-bridge table
    needed its datasheets, and until it exists, AMD platforms start only with `unsafe_unlocked_platform`. The
    chipset's A20 switch belongs to it too, if a processor needs that ([SVM backend](svm-backend.md#open-points)). So
    do two devices that get around the IOMMU (#2867):
    - AMD's Secure Processor. The commands in its mailbox name memory by physical address, and the IOMMU doesn't
      translate what it reads and writes for them. Hiding its PCI function and its registers from the root, as hv does
      with the IOMMUs', would close that, and cost the root Linux's `ccp` driver.
    - AMD's integrated graphics. Its own page tables hold physical addresses for the part of RAM that firmware sets
      aside for it, which the IOMMU doesn't translate. Only a test on hardware can show whether it reaches other
      memory that way too (#2073).
  - **HTRangeIgnore.** Since the identity domain leaves FD_0000_0000h to FF_FFFF_FFFFh unmapped, an IOMMU that sets
    it is only stricter: one flag in `amdvi` would let hv accept it rather than refuse it.

Related: [root partition](root-partition.md), [memory](memory.md), [consoles and logging](consoles-and-logging.md).
