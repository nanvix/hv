# Threat model

This document states what hv protects, against whom, under which assumptions, and how each defense maps to the
verification theorems (T1–T10, [architecture: verification](architecture/verification.md)). It covers hv v0: Intel
VT-x and VT-d, root-dispatched children, and Linux and Windows children. AMD's SVM backend (M8) has run the root and
children since its gate, hv's speculation mitigations for AMD, landed
([the SVM backend](architecture/svm-backend.md#open-points)), on AMD's and Hygon's processors, where every build of hv
picks it by the processor's vendor (#2143), and its defenses join this model as they land. It
follows PLAN.md §1, §2, §4.3, §6, and §10.
The owner reviews it, and every change to hv's trust boundaries updates it.

## System summary

hv is the only code in VMX root mode, or in SVM's host mode on AMD. The Azure Linux root partition owns every
device, runs one VMM process per child, and is trusted by the children. Children are untrusted and mutually
distrusting. See the [architecture overview](architecture/README.md#trust-boundaries) for the trust boundaries.

```mermaid
flowchart LR
    MC["Malicious child"]
    DEV["Malicious or buggy device"]
    HV["hv"]
    VMM["The child's VMM, in the root"]
    UARCH["Shared microarchitecture:<br/>predictors, buffers, caches, SMT"]
    IOMMU["VT-d or AMD-Vi"]
    MEM[("Memory")]
    MC -- "VM exits" --> HV
    MC -- "forwarded exits" --> VMM
    MC -- "side channels" --> UARCH
    DEV -- "DMA and interrupt messages" --> IOMMU
    IOMMU --> MEM
```

## Assets

1. **hv's integrity:** its code and data, page tables, EPT and VT-d tables, the frame ownership table, VMCSs (VMCBs
   on AMD), and saved VP state.
2. **Each child's confidentiality and integrity against other children:** its memory, register state, and
   interrupts.
3. **The root's integrity against children:** its memory, devices, and execution. Every child depends on the root.
4. **Availability against children:** no child can stop hv or the root from making progress.

## Adversaries

- **A malicious child**, the primary adversary. It controls its kernel and user space at every privilege level, on
  all its VPs at once: any instruction, its page tables, MSR, port, and MMIO accesses, hypercalls, exceptions, and
  triple faults, including races between its own VPs. It attacks hv through VM exits, its VMM through device
  emulation, and the root and other children through both.
- **Malicious or buggy device DMA.** Any device can issue arbitrary DMA reads and writes and interrupt messages.
  hv defends its own memory against them. Devices belong to the root, and child RAM is root memory in the root's
  VT-d domain, so DMA into child memory is not defended: the children trust the root's devices along with the root.
  That's deliberate in v0, and it lets the VMMs do zero-copy I/O.
- **Side channels.** A child may try to observe microarchitectural state that another partition or hv left
  behind: branch predictors, return stack buffers, CPU fill and store buffers, branch history.
- **SMT siblings.** A child may run on the sibling hyperthread of another partition's VP, or of hv while it
  handles another partition's exit, and observe what the two threads share: caches, buffers, TLBs, and branch
  predictors. SMT is off by default, so this applies only with the explicit opt-in (`smt` in `hv.toml`).

## The trusted root

- **Trusted by its children.** The root allocates their RAM and can read and write it, runs their VMMs, owns the
  devices behind their virtual devices, schedules their VPs, sets their CPUID and MSR policies, and reads and
  writes their register state. A compromised root compromises every child, by design, as with Xen's dom0 and the
  Hyper-V root.
- **Confined by hv.** The root can't reach hv's memory from the CPU or by DMA (T2, T3), its hypercalls are validated
  (T7, T9), and verified handlers process its intercepted instructions. Only `hvdrv`, in the root kernel, can call
  hv: a VMCALL from root user mode gets #UD. A faulty or malicious root can harm its children and the platform's
  availability, but not hv's integrity.
- **Its VMMs are the largest child-facing surface outside hv.** A child that compromises its VMM gains that VMM's
  privileges in the root. `/dev/hv` is root-only, and each open file manages only the partitions it created, so
  the VMM's handle reaches no other child.

## Assumptions

- The CPU, chipset, and IOMMU behave as Intel and AMD specify and as `hv-hwspec` models them. Firmware, SMM, and
  microcode are trustworthy. So whatever raises an SMI, its handler writes none of hv's memory by itself, turns on no
  feature of the processor that does, and leaves the IOMMUs as hv set them up. And the firmware moved each processor's
  SMM base into its own memory, so an SMI saves the processor's state there ([boot](architecture/boot.md#vt-d-first)).
  For SMM, good faith isn't enough: the root calls the firmware's SMI handlers, which run above hv with all of memory in
  reach, so a handler that takes an address from the root and doesn't check it reads or writes hv's memory for the root.
  hv assumes that no handler does for its caller what hv and the platform's locks keep the caller from. It reaches no
  memory for it but what the firmware set aside before hvloader started, none of which is hv's, and where its caller
  says, it writes neither an IOMMU's register nor an MSR. hv can't check that. The firmware can promise the part on
  memory, for the SMIs that software raises, in the ACPI table WSMT, and hv refuses to start where it doesn't (#3121).
  The rest is hv's assumption alone: Microsoft's guidance counts MMIO among what a handler may reach for its caller, and
  doesn't mention MSRs. An SMI can also come while hv or a guest runs, whoever raises it. hv assumes that a handler
  leaves each register that an SMI doesn't save, and that hv or a guest goes on with, as it finds it: CR2, DR0 to DR3,
  XCR0, the registers that XSAVE manages, and the MSRs that hv switches, such as IA32_SPEC_CTRL and IA32_DEBUGCTL. Both
  manuals ask that of a handler for what they list (APM Vol. 2 §10.3.5, SDM Vol. 3C §34.4.1).
- VT-d units on a processor that isn't Intel's are emulated, as QEMU's are, and read hv's tables coherently, through
  the host's caches: the order of CLFLUSH that hv relies on for units that don't snoop is Intel's
  ([boot](architecture/boot.md#amd-vi-first)). hv starts on such a processor only with the development-only
  `unsafe_unlocked_platform`.
- No device sends an AMD IOMMU a request with a PASID TLP prefix behind another TLP prefix. AMD's IOMMU specification
  leaves undefined what the IOMMU does with one (48882 §2.2.7.7), so `hv-hwspec`'s `amdvi` model leaves such requests
  out, and AMD-Vi's DMA isolation (T2, T3, and T4 on AMD's IOMMUs) assumes that no device sends one. A request whose
  first TLP prefix is a PASID TLP prefix is in the model: with guest translation off, as hv keeps it, the IOMMU aborts
  it, whatever its address ([boot](architecture/boot.md#amd-vi-first)). VT-d needs no such assumption: in legacy
  mode, as hv runs its units, a unit blocks every request that carries a PASID TLP prefix, whatever its address
  (VT-d Table 30's RTA.2), and `hv-hwspec`'s `vtd` model says so ([boot](architecture/boot.md#vt-d-first)).
- The microcode is current. hv loads none, and drops the root's loads, so every fix that only microcode brings has to
  come from the firmware. hv can't check for all of them: not for Intel's against Branch Privilege Injection
  (CVE-2024-45332), which weakens enhanced IBRS and IBPB on every Intel line that hv starts on, since Intel documents
  no bit that reports it (#2881). It checks for those that its own speculation mitigations need, such as IBPB and a VERW
  that clears the CPU's buffers, and for Intel's against Gather Data Sampling (CVE-2022-40982). It refuses to start on a
  CPU that's known to lack one (owner decision, 2026-12-22), unless `hv.toml` sets `unsafe_missing_microcode`, which is
  for test setups whose outer hypervisor hides the fixes. It starts, and only warns, where the CPU doesn't say, as for
  TSA on AMD's family 19h and for RFDS on some of Intel's CPUs, and below v0's floor for AMD's CPUs, where it runs the
  root but no children
  ([speculation mitigations](architecture/partitions-and-world-switch.md#speculation-mitigations)).
- On the host bridges that hv accepts, the locks that it checks at boot cover every chipset and firmware register
  that could remap memory or move the IOMMU's registers, as the host bridge's datasheet says: its lock bits, and
  MSR_BIOS_DONE's IA_UNTRUSTED, which keeps the registers that place memory or an IOMMU's registers read-only outside
  SMM. Others stay writable, such as power limits, performance counters, and the power controller's mailbox. None of
  those places memory by its description, but for the PAM registers, which a lock bit of their own covers. What the
  mailbox's commands do isn't public, and hv assumes that none of them does that, either. The datasheets' "OS"
  access column is read as all software outside SMM once IA_UNTRUSTED is set (owner decision, 2026-12-04). hv
  doesn't police the root's PCI configuration accesses beyond that.
- RAM wins over a device's registers. The root can move a device's BAR over RAM, hv's own included, and hv doesn't stop
  it: at such an address, the CPU and the IOMMUs still reach the RAM. Of low memory, the datasheets of the lines that hv
  accepts say so for every address: "The processor will route all addresses within this range to the DRAM", but for
  TSEG, the ISA hole, and the graphics' stolen memory (volume 2, §2.5). Above 4 GB, they say it only of the host
  bridge's own ranges: "In the case of overlapping ranges with memory, the memory decode will be given priority"
  (§2.3). The firmware promises the same, for RAM and for the IOMMUs' registers, with the WSMT's flag
  SYSTEM_RESOURCE_PROTECTION, which hv asks for at boot ([boot](architecture/boot.md#vt-d-first)).
- Where the root moves a BAR over an IOMMU's registers, hv fails closed. Intel's datasheets say that such an overlap
  "may produce indeterminate results" (§2.3), and we know of nothing that AMD says on it. The IOMMUs' are the only
  memory-mapped device registers that hv uses once the root runs. After each invalidation, hv waits for a new value that
  only the IOMMU writes, into hv's own memory. It stops if the value doesn't come, or if an AMD IOMMU's status says that
  it takes no more commands. So the root could stop hv that way, which is out of scope (below), but not make it go on
  with a stale translation. hv also reads the IOMMUs' fault registers and event logs, for its log. Whatever answers
  there, all that hv then writes to an IOMMU clears a fault or an overflow, moves a log's head, or restarts a log, with
  the control register as hv set it (#3149).
- The MADT that hv reads, the first where the firmware lists two, marks every processor that the firmware leaves able
  to run code as Enabled, and every one that the platform can turn on later as Online Capable. hv refuses to start
  unless each Enabled one runs hv, and where any is Online Capable alone
  ([boot](architecture/boot.md#every-processor-runs-hv)). Any other gets an INIT, which ends the firmware's loop, but a
  device's start-up message could still start it. One whose local APIC the firmware turned off takes no INIT, and stays
  in the loop, which the root can write: the SDM has firmware do that with x2APIC IDs from 255 where it hands over in
  xAPIC mode (Vol. 3A §13.12.8.1) (#3146).
- No device sends a start-up message while hv boots, before every processor runs hv: hv remaps no interrupts, so the
  message would start one outside hv. The root doesn't run yet, so only a device that something before hv set up could.
- No malicious DMA happens between the loader's start and the moment hv enables VT-d, unless firmware's pre-boot
  DMA protection covers that window and hv takes it over. If hv can't take firmware's VT-d over, as when firmware's
  invalidation queue won't stop, it refuses to start (owner decision, 2026-12-03).
- The processor has no other VT-d units than those that hv compares with the DMAR: the default one, the graphics', the
  imaging unit's, and those of the 11th generation's Thunderbolt ports ([boot](architecture/boot.md#vt-d-first)). The
  12th generation's H line has Thunderbolt ports, too, and hv assumes that the default unit translates their DMA. Its
  datasheet says so only in general (the default unit "covers all devices except iGFX": 655258, page 34), and leaves out
  the imaging unit's unit. But Intel's firmware headers call the setting for the ports' units deprecated from that
  generation on, and no DMAR of the 631 machines with such ports in public reports lists one. Where the imaging unit's
  register says that its unit is off, hv assumes that the DMAR names the right one (#3122). It also assumes that the
  firmware hides none of the 11th generation's ports when hv starts, since software can bring back a port that's
  hidden. The WSMT's flag SYSTEM_RESOURCE_PROTECTION keeps the IOMMUs where they are, but doesn't say that the DMAR
  lists them.
- The firmware's root table lists every table that names an IOMMU or a sleep register: the DMAR, the IVRS, and the
  FADT. hv reads the XSDT where the RSDP gives one, and the RSDT otherwise, as ACPI has an operating system do (6.5,
  §5.2.8), and doesn't look for a table that only the RSDT lists beside an XSDT. Where the root table lists no FADT, or
  two of one of these three, hv refuses to start (#3046).
- The PM1 control registers and the SMI command port are where the FADT has them, and nowhere else. The platform has no
  other way to sleep than PM1's registers and the S4BIOS request at that port. hv polices the root's sleep requests
  there (T3), and refuses to start where the FADT names a sleep register that it can't police, such as a
  hardware-reduced platform's sleep control register. But the chipset decides where these registers are (#3085).
  - **When hv starts,** the firmware has given them no second place, such as another range of ports for PM1's. hv
    doesn't check that.
  - **From then on,** no software moves them. The firmware promises that with the WSMT's flag
    SYSTEM_RESOURCE_PROTECTION
    ([specification](https://download.microsoft.com/download/1/8/A/18A21244-EB67-4538-BAA2-1A54E0E490B6/WSMT.docx)):
    it "shall not allow any software to make changes to the locations of: […] any registers reported through ACPI fixed
    tables (e.g. PMx Control registers, reset register, etc.)". hv reads that as covering the SMI command port and a
    second place, too.
  - **The specification's table of flags has a shorter sentence:** the firmware "will not allow reconfiguration of
    system resources via non-architectural mechanisms". hv goes by the long one, which says "any software" and names
    PM1's registers. By the short one, a vendor could take a write to the base of PM1's ports for an architectural one,
    since that's a PCI function's base register on Intel's chipsets. Intel's paper is closer to the long one: the
    platform "has locked some system resource to prevent it from being modified by malicious software"
    ([page 13](https://github.com/tianocore-docs/Docs/blob/79b6a17a608dc3a2f20c14c62923c50cdf89a769/White_Papers/A_Tour_Beyond_BIOS_Secure_SMM_Communication.pdf)).
    It doesn't say which.
  - **hv refuses to start without the promise** ([boot](architecture/boot.md#vt-d-first)), but can't check that the
    firmware keeps it. Under the development-only `unsafe_unlocked_platform`, which AMD's platforms still need, hv only
    warns where the promise is missing.
  - **If any of this fails,** the root could ask for S3 at ports where hv doesn't look, such as new ones to which it
    moved PM1's registers by writing the chipset's. Memory keeps its contents in S3, and when the platform wakes up, the
    firmware runs the root's code with no hv under it, so the root could read and write hv's memory (T2). Or it could
    move the SMI command port, and give the firmware's SMI handler a command where hv doesn't look, whose answer may
    then change hv's registers (T2, below).
- The firmware's SMI handler may take a command's parameters from the registers of any processor, and leave its answer
  there. So hv makes the root's accesses to the SMI command port itself, while every CPU that runs hv has its registers
  in memory ([the root partition](architecture/root-partition.md#commands-to-the-firmwares-smi-handler), #3123). hv
  assumes the rest (T2):
  - **It changes only the general-purpose registers but RSP, and the status flags.** The memory where a processor saves
    its registers for SMM has RSP, RIP, and IA32_EFER, too, and a handler could write them, but hv's CPUs find their
    registers again by RSP.
  - **No other SMI does that.** A handler takes its parameters from registers, or changes any of them or the flags,
    only for the SMI of an access that hv makes to the FADT's SMI command port. There's one exception: for an IN or an
    OUT at another port that the firmware traps, it may read RAX of the processor that executed it, and for an IN, it
    puts the value there. It uses no other register, and no other processor's.
  - **hv holds no CPU for the root's other SMIs (#3217).** It assumes that for them, the handler takes nothing from a
    processor's registers, and changes neither a register nor the flags, but for RAX at a trapped IN or OUT, as above.
    On the chipsets that hv accepts, we know of no firmware that does otherwise, and no document rules it out. There
    are two kinds:
    - **SMIs that no command caused,** such as one of the chipset's own timer (SMI_EN's SWSMI_TMR_EN), of a device's
      interrupt message, or, on Intel's processors, of a local APIC's LVT entry. The port still has the last command
      then. A handler that took it for a new one would run it again, and could change hv's registers. It can tell,
      since the chipset notes whether a write to the port raised an SMI (SMI_STS's APM_STS, Intel's 631120 §4.2.6). EDK
      II's dispatcher for Intel's 600 series goes by that, and so does coreboot. The root's SMI IPIs would be of this
      kind, too, but hv drops them.
    - **Commands that come another way,** such as by the graphics device's register for SMIs, which has a function
      number (SWSMI, Intel's 631122 §4.1.52), or by the chipset's for "passing commands from the OS to the SMI handler"
      (TCO_DAT_IN, 631120 §32.1.2). On AMD's processors, an LVT entry's SMI is one, too: the processor itself accesses
      the port, as the firmware set it up in an MSR that hv hides from the root (55898-B1 §2.1.14.1.3).
  - **An access raises at most one SMI, which comes soon, and everywhere.** It comes to every processor within 100 µs
    of the access, about as long as Linux's gsmi driver waits for one. The firmware may send a processor that's late
    another one, as EDK II does, but that one has no command, and changes neither a register nor the flags.
  - **The root can't put the SMI off.** With the chipset's switch for SMIs, it could turn them off, give a command, and
    turn them on again once hv's CPUs run on. The handler would then answer in hv's registers. So hv starts only where
    the firmware locked that switch (SMI_LOCK, which keeps GBL_SMI_EN as it is), and tries it at boot
    ([boot](architecture/boot.md#vt-d-first)). The port has a switch of its own, too (APMC_EN), which nothing locks. It
    opens no such way: the chipset notes a command only while that switch is on ("SMI# was generated by a write access to
    the APM control register and if the APMC_EN bit is set", Intel's 631120 §4.2.6). Nor does EOS, without which the
    chipset raises no further SMI: a handler sets it as it ends, and software can't clear it (§4.2.5).
  - **A processor that comes back from SMM still blocks NMIs** if it did before, so that a CPU stays in hv's NMI
    handler. Intel's manual says so (SDM Vol. 3C §34.8, §34.14.2), and so do AMD's for its processors (56214-B0 §2.1.12.1.7,
    and those of other families): "NMI masking is restored to the state it was in before entering SMM".
  - **A handler leaves the other registers that an SMI doesn't save as it finds them,** at every SMI. The first
    assumption above lists them, and says what the manuals ask. The MSRs that hv counts on are among them, such as
    IA32_SPEC_CTRL.
- The boot medium and hvloader are authentic: there's no Secure Boot signing or measured launch for hv yet.
- The trusted base in [TRUSTED.md](TRUSTED.md) is correct, as are Verus, Z3, rustc, and the linker.
- The root is configured as planned: no NMI watchdog at first, and s2idle as its only sleep state. How its VMMs start
  isn't assumed: while any core has two threads online, `hvdrv` runs a partition's VPs only under a core-scheduling
  cookie that no other partition has, which takes a kernel with `CONFIG_SCHED_CORE`, and `hvctl` gives each VMM one. A
  VMM started by hand, as [perf](perf.md)'s benchmarks start `hv-testvmm`, keeps its launcher's cookie, so such a run
  needs SMT off, or a cookie of its own.

## Out of scope

- Physical attacks (bus probing, cold boot, tampering) and fault injection, including rowhammer-style attacks.
- Compromised firmware, SMM, platform management engines, or microcode, and firmware that doesn't keep what its WSMT
  promises.
- Protecting children from the root and its devices; confidential partitions.
- Denial of service by the root.
- Side channels beyond the mitigations below, such as cache timing across cores.
- Device assignment to children, which needs per-child IOMMU domains and interrupt remapping; nested
  virtualization inside partitions; live migration.
- Supply-chain attacks on dependencies, and each guest's internal security.

## Mitigations

| Threat | Mitigation | Assurance |
|---|---|---|
| A child reaches another child's memory | No frame is shared with two children; child-to-child sharing is excluded, now and later | T1 |
| A child reaches the root's private memory | A child's EPT maps only frames it owns or shares with the root | T10 |
| A child, the root, or a device reaches hv's memory | No EPT, NPT, VT-d, or AMD-Vi mapping of hv frames; VT-d first at boot, on every unit that the DMAR lists, and hv refuses to start where it can't drive them all, such as a DMAR without units, a unit outside PCI segment 0, or unusable register bases ([boot](architecture/boot.md#vt-d-first)); a DMAR with a catch-all unit, and with each of the processor's own units whose device is there, such as the graphics', without which hv refuses to start on bare metal, so that no device bypasses VT-d ([assumptions](#assumptions)); AMD-Vi first at boot, on every IOMMU that the IVRS lists, and hv refuses to start where it can't drive them all, with every IOMMU's bypasses off: the exclusion range, MARC's memory address routing (in the control register's `CONTROL_OFF`), and PerfOptEn, with which privileged integrated devices would reach memory without the IOMMU ([boot](architecture/boot.md#amd-vi-first)); ATS, PRI, and PASID off; IOTLB drain on deposit; a root access to hv's frames or the IOMMU's registers resets the platform | T2, T3; `root-dma-isolation` |
| The root reaches hv's memory at a second physical address of the same frame, where firmware turned on memory encryption with several keys (Intel's TME-MK, AMD's SME-MK): the address's top bits choose the key, and every key reaches the same memory | hv's physical-address width leaves those bits out, so the root's identity tables map no address that has one set. On AMD's processors, hv runs no root with memory encryption on. The root can't turn the encryption on, or change it, while hv runs: its writes of `IA32_TME_ACTIVATE` raise #GP, and those of `SYSCFG` are dropped. A CPU whose key-ID bits aren't the bootstrap processor's runs no guests ([memory](architecture/memory.md#the-roots-ept)) | Verified discovery, from the MSR's fields as the manuals define them. Not run on a machine that has it on: the hypervisors under hv's tests hide it |
| The root points the CPU at hv's memory, or a child's, through an MSR that takes an address, such as Processor Trace's output, the debug store, or the hardware-feedback table | Default-deny MSR policy: an MSR outside the table that hv reviewed gets #GP, and the root's CPUID hides the features that need one | T3's share for the root's intercepts, which the root's MSR and port policies are proven to meet on every platform that hv starts on ([root partition](architecture/root-partition.md#intercepts)); verified exit handlers |
| Firmware left on a feature with which a CPU writes memory by itself, such as Processor Trace, so that the CPU goes on writing in what's hv's memory, the root's, or a child's by then | hv refuses to start where Processor Trace, the hardware feedback interface, PEBS, or Remote Action Requests are on, on any CPU, and turns BTS off itself ([boot](architecture/boot.md#vt-d-first)) | Verified check, of what trusted glue reads on each CPU. Not run on a machine where one is on. EDK2 has a debugging option that leaves Processor Trace on, off by default; we know of no firmware that leaves another one on |
| The root reprograms the chipset to remap memory or move the IOMMU | hv refuses to start unless firmware closed the host bridge's registers, which it checks on the Intel Core lines that its table of host bridges lists ([boot](architecture/boot.md#vt-d-first)): MSR_BIOS_DONE's IA_UNTRUSTED on every thread, which keeps the registers that place memory read-only outside SMM, and with them MCHBAR, PCIEXBAR, and the IOMMU's register windows; SMRR valid over a range that covers TSEG, the same on every CPU; and the lock bits that those lines still have. It refuses every other host bridge ([residual risks](#residual-risks-and-known-limitations)). On AMD platforms, which hv starts on only with `unsafe_unlocked_platform`, AMD-Vi's design (M8, in progress) hides each IOMMU's PCI function from the root, through the configuration ports and ECAM, and locks the function's capability block, so that the root can't move or reprogram an IOMMU through its configuration space ([boot](architecture/boot.md#amd-vi-first)) | Boot check; verified port policy |
| A stale translation is used after an unmap returns | EPT generations, acknowledged NMI kicks, INVEPT before re-entry, IOTLB drain; EPT tags reused only after every CPU has invalidated them, so a VPID's old translations under a reused EPT root are gone from every CPU first, and a VP that is created again in a slot invalidates the slot's VPID on each CPU before it runs there; each partition's cached translations carry its EPT root, so a VPID that two partitions' VPs share never mixes them | T4 |
| An interrupt reaches the wrong VP | Only a VP's own VMM, or its partition's vLAPIC, injects into it | T5 |
| Register state leaks across a world switch | Switch obligations from the allowlist; features masked until fully switched | T6, stated over what each child observes ([verification](architecture/verification.md#the-abstract-model)) |
| Malformed hypercall or exit inputs | Verified dispatcher and handlers; inputs copied in once | T7, T9; fuzzing; `isolation-negative` |
| Crafted state breaks VM entry | A typed VMCS shadow, checked against the modeled entry checks | T8 |
| A child crashes or stalls hv | Panic freedom; a child's dispatch ends at any physical interrupt, and after 64 exits in a row that hv handled itself | T9; `child-tests` |
| A child hangs a CPU in an exception loop, a delivery of #AC or #DB that raises the same exception again (CVE-2015-5307, CVE-2015-8104) | hv always intercepts #AC and #DB in children and reflects them, so every delivery exits to hv. After reflecting an exception whose exit interrupted another event's delivery, hv returns the CPU to the root instead of re-entering the child, so the loop can't keep the CPU in hv either | Verified exit handlers |
| A child triple-faults | Reported to its VMM; only that child stops | `child-tests` |
| hv's metadata outlives its use, such as a child's VP state or EPT tables in a page that hv reuses or the root withdraws | Every frame that returns to hv's pool is zeroed then, a withdrawal zeroes each page before the root gets it, deposited pages that hv never used included, and whatever takes a pool page initializes it (owner decision) | Tested: withdrawn pages read back as zero. The model leaves memory contents out |
| A machine check hits a child, or a CPU while it runs hv | hv logs the machine-check registers and stops through its fatal path: the persistent log, the panic screen, and a reset. For a child, so it does whatever the child writes to CR4.MCE, which hv keeps set while the child runs. One that comes while another is in progress on the CPU shuts the CPU down, as on bare metal ([crash diagnostics](architecture/crash-diagnostics.md#machine-checks)). The root keeps handling its own machine checks, as on bare metal (option A, owner decision, 2026-12-03) | Reviewed; scenarios for the report, one with a machine check from QEMU while a child runs (`child-machine-check`, and its SVM twin). Verus checks that hv enters a child only with CR4.MCE set (hv-virt's `Guest::child_owned`). On a real CPU: not yet ([bring-up](bare-metal.md#bring-up)) |
| A CPU hangs inside hv | A software watchdog: another CPU in hv sees how long the hung one has been in hv, and an NMI makes it report where it is before hv stops through its fatal path. The root's run loop and the children's both stamp and check | `watchdog-hang` checks the mechanism, with a test hook; not yet a hang in a partition's exit |
| A child uses VMX | VMX is hidden, and VMX instructions raise #UD | Verified exit handlers |
| Speculation across partitions, such as branch target injection (Spectre v2) | IBPB in both directions of every dispatch, root to child and child to root, since enhanced IBRS doesn't separate guests and the root is a guest of hv too; VERW where needed, an RSB fill, and the BHI mitigation on every partition change | Proved: that hv chooses the mitigations that each CPU's enumeration calls for, that each run of a guest asks for the ones that hv's glue gave its CPU, and, by hv-hwspec's models, what they do on AMD's processors where hv names no gap ([T6](theorem-coverage.md#t6-cpu-state-isolation)). By review and tests: that the glue gives each CPU the chosen ones, that hv's trusted code applies them, and what they do on Intel's |
| Cross-thread return predictions on AMD's Family 17h and Hygon's Family 18h processors (CVE-2022-27672): with SMT on, a thread that leaves C0 lets its sibling use the return predictions that it left | A child's HLT, MONITOR, and MWAIT always exit (hv-virt's verified `Intercepts::child_safe`): HLT to its VMM, which owns a child's halts, and MONITOR and MWAIT as #UD, as on a processor without them, since its CPUID hides them, so no child leaves C0 itself. The root's kernel fills its return predictions with safe targets before it idles | Verified intercepts; on real siblings, a physical check deferred to v2 (#2111) |
| A child locks up a CPU with a machine check, by changing a code page's size so that an instruction fetch hits two instruction-TLB entries (iTLB multihit, CVE-2018-12207) | On CPUs that don't enumerate PSCHANGE_MC_NO (`IA32_ARCH_CAPABILITIES` bit 6, or no such MSR), hv backs each large mapping of a child with 512 4 KiB EPT entries, each with the mapping's rights, so no child translation is larger than 4 KiB | Not proven: the models don't cover the erratum |
| SMT siblings | SMT off by default: partitions run on one hardware thread per core, and hv parks each sibling after starting it once, for machine checks. With the explicit opt-in (`smt` in `hv.toml`), every thread runs a root vCPU, and Linux's core scheduling in the root separates the partitions: `hvctl` starts each VMM under a core-scheduling cookie of its own, which its VP threads inherit; `hvdrv` runs a partition's VPs only under a cookie that no other partition has; and Linux picks a core's tasks together, giving its other threads only tasks with the same cookie, or idle, apart from the gaps under [residual risks](#residual-risks-and-known-limitations) | hv's default. With SMT on, the root's core scheduling (TRUSTED: `hvctl`, `hvdrv`); `children-smt-on` and `svm-children-smt-on` check each VMM's cookie and its inheritance, and that hvdrv runs no VP without one, on QEMU's sibling threads under nesting, not how the siblings run; on real siblings, a physical check deferred to v2 (#2111) |
| A root process calls hv directly | VMCALL from root user mode gets #UD; `/dev/hv` is root-only, and each open file manages only its own partitions. No root frame comes from user space: `hvdrv` names them, from memory that it pinned for the caller or from its own deposit allocator. `hvdrv` pins a range for a child only if the caller could make it writable itself, a range that the child may only read included, so a child never reaches memory that its VMM couldn't write (owner decision, 2026-12-03) | Verified exit handler; `hvdrv` |
| The root has the firmware read or write hv's memory for it: it calls an SMI handler, which runs above hv, with an address that the handler doesn't check (a confused deputy) | hv refuses to start unless the firmware lists the ACPI table WSMT, and each one that it lists sets all three flags: the handlers check that their callers' buffers lie in memory that the firmware set aside for them (FIXED_COMM_BUFFERS), and so do the pointers in these (COMM_BUFFER_NESTED_PTR_PROTECTION), and no software can move RAM, the IOMMUs, PCI's configuration space, or the registers that ACPI's fixed tables name (SYSTEM_RESOURCE_PROTECTION) ([boot](architecture/boot.md#vt-d-first)) | Boot check of the firmware's word, which hv-acpi's verified code reads. That the handlers keep it, and do nothing else for the root that hv keeps it from, are assumptions |
| The root has the firmware's SMI handler change hv's registers: a handler may leave its answer in those of a CPU that didn't call it, such as CPU 0's | hv makes each of the root's accesses to the SMI command port itself, while every CPU that runs hv waits in its NMI handler with its registers in memory ([root partition](architecture/root-partition.md#commands-to-the-firmwares-smi-handler)) | The verified port policy hands every such access to hv's glue. The glue is reviewed, and tested with an SMI handler of the tests' own. What else a handler may do to registers is an assumption |
| The root misuses MTRRs, microcode, sleep states, cache control, the APIC base, or `IA32_MISC_ENABLE` | Virtualized MTRRs; blocked microcode loads; every sleep request but S5 (soft-off) dropped, firmware's S4BIOS request at the SMI command port included, and no start where a sleep register isn't an I/O port that hv polices, or where the firmware lists no FADT, which names these registers, or two ([root partition](architecture/root-partition.md#intercepts)), or doesn't promise that no software moves them ([assumptions](#assumptions)); INVD, which would discard hv's dirty cache lines too, executed as WBINVD, and CR0.NW kept off the CPU, since with CD it would stop the caches' coherency, on which hv relies; refused APIC relocation; an x2APIC presented as locked, so the root can't leave x2APIC mode to bypass the ICR intercept; the `IA32_MISC_ENABLE` bits that hv depends on pinned, such as the one that would turn off execute-disable for hv too | Verified exit handlers. That the sleep registers are only where the FADT has them is an assumption |

## Residual risks and known limitations

- **Host bridges:** hv accepts only the Intel Core lines that its table of host bridges lists, a hardware model that
  the owner approved (2026-12-04): the 11th generation's UP3, UP4, and H35 lines, the 12th generation's S and H
  lines, and the 13th and 14th generations' S lines. Every other host bridge is refused, including older families,
  whose MCHBAR, PCIEXBAR, and IOMMU register windows have no lock: supporting them would need a root policy over the
  host bridge's registers, which v0 doesn't have (owner decision, 2026-12-04).
- **AMD platforms have no lock model yet,** so hv starts on them only with `unsafe_unlocked_platform`. AMD-Vi's design
  hides the IOMMUs' PCI functions from the root and locks their capability blocks, but the root has other ways to
  hv's memory:
  - The host bridge's SMN index and data registers and the data fabric's routing registers stay reachable by the
    root, which needs SMN, and they could reprogram an IOMMU's internals or remap configuration and MMIO space.
  - AMD's Secure Processor is a PCI device of the root's. The commands that the root sends it name memory by
    physical address, and the IOMMU doesn't translate what it reads and writes for them, so the root could reach
    hv's memory through it (#2867).
  - AMD's integrated graphics has page tables of its own, which the root's driver writes. For the part of RAM that
    firmware sets aside for it, they hold physical addresses, which the IOMMU doesn't translate. We found no
    document that says whether the hardware keeps the graphics to that part. If it doesn't, the root could reach
    hv's memory through it (#2867).
  - The SMU, the processor's power controller, writes its metrics to a buffer that the root's driver gives it by
    physical address. The IOMMU doesn't seem to translate that address, so the root could have the SMU write to hv's
    memory (#2867).
  - The root keeps the chipset's A20 switch. hv keeps A20 masking off with VM_CR.DIS_A20M, but on a processor that
    masks and doesn't take that bit, the root could reach the frames 1 MiB below its own, hv's among them
    ([SVM backend](architecture/svm-backend.md#open-points)).

  Until AMD's lock model covers them, hiding the functions is defense in depth
  ([boot](architecture/boot.md#open-points)).
- **No interrupt remapping yet.** A device can send arbitrary interrupt messages, including NMIs, INITs, and SMIs, to
  any CPU. hv treats an NMI that no mailbox explains as the root's, and it drops a native INIT, because the root's INIT
  and SIPI reach hv only through the ICR intercept. An SMI runs the firmware's handler, which hv assumes to leave hv's
  registers alone then ([above](#assumptions), #3217). So this threatens the root's availability, not hv's memory, as
  long as every processor runs hv, which hv checks: an INIT and then a start-up message from a device would start the
  root's code on one that doesn't ([boot](architecture/boot.md#every-processor-runs-hv)). On AMD's processors, it's
  VM_CR.R_INIT that keeps a running processor in hv: it turns the INIT into #SX, which stops hv. AMD's manual leaves
  open what a start-up message does to a running processor.
- **Merged root NMIs:** a root NMI that coincides with a kick is lost.
- **iTLB multihit in the root:** on CPUs affected by it, the root's identity EPT keeps its large pages, so the root
  could lock up a CPU the way a child no longer can. That's denial of service by the root, which is out of scope.
- **SGX:** hv hides SGX from the root and from children, and wherever the processor allows ENCLS exiting, no leaf of
  a guest's ENCLS runs: one that gets past ENCLS's own checks exits, and hv raises #UD (#2400, #3194). On a processor
  that doesn't, where firmware enabled SGX, a root that ignores its CPUID could still use it. A child could run ENCLS
  there, too, but hv maps no enclave memory for it. The trap's check on a processor that offers the control is
  physical, deferred to v2 (#2111): the nested setups that hv's tests use deliver no ENCLS exit to hv.
- **SMT and caches:** with SMT enabled, isolation between siblings depends on the root's core scheduling. When one of
  a core's threads picks its next task, Linux picks for the core's other threads too, tasks with the same cookie, or
  idle; each VMM has a cookie of its own, so a core's threads run one partition's VMM, or the root's other tasks, at a
  time, with two gaps that
  [Linux's core-scheduling guide](https://docs.kernel.org/admin-guide/hw-vuln/core-scheduling.html#limitations-of-core-scheduling)
  names. First, while a core's threads switch tasks, two cookies can briefly run together: the other threads switch
  only once they take the reschedule interrupt that the pick sends them, and under hv, a thread that runs a child's VP
  takes it only after an exit to hv and a return to the root. Second, core scheduling doesn't cover kernel contexts:
  an interrupt, softirq, or system call that the root's kernel handles on one thread, and hv's handling of any exit
  there, the root's or a child's, may run beside a child's VP on the sibling, which may be that child's other VP,
  since a VMM's VPs share its cookie. On a processor that cross-thread data sampling (MDS, TAA, MMIO stale data) or
  L1TF affects, a child may then observe data that those contexts move, such as another child's I/O, or, within the
  first gap, another partition's. hv's speculation mitigations act on each thread alone, but for IBRS (the next point),
  and the models that its proofs use cover one thread. Nor does a core's move from one cookie to another clear its
  caches, beyond the L1 data cache that hv flushes before a child's entry where L1TF affects the processor and it
  doesn't report that VM entries can skip the flush: as across hv's partition switches on one thread, a partition may
  see by cache timing what the one before it on the core left there. Cache timing across cores isn't mitigated either.
- **SMT and hv's branches:** with SMT enabled, while hv handles an exit on one thread, a child on the core's other
  thread may train the branch predictors that the two share. hv relies on the IBRS that it runs with (Intel's enhanced
  IBRS, and AMD's IBRS or Automatic IBRS) to keep that training from steering its own indirect branches, so it doesn't
  set STIBP (#2724). A processor without them lacks a fix that hv needs ([speculation
  mitigations](architecture/partitions-and-world-switch.md#speculation-mitigations)). No proof covers this. It rests on
  the vendors' documents:
  - **Intel:** with IBRS set, "the predicted targets of indirect branches cannot be controlled by another logical
    processor", near returns included (its guidance on IBRS, ID 758390), so "it is not necessary to enable STIBP when
    IBRS is enabled" (its guidance on STIBP, ID 758387).
  - **AMD:** "IBRS being set provides protection from being influenced by a sibling thread's indirect branch
    predictions" (its paper "Indirect Branch Control Extension", revision 7.10.18), and "STIBP mode is automatically
    enabled when SPEC_CTRL[IBRS] is set, regardless of value of SPEC_CTRL[STIBP]" (APM Vol. 2 §3.2.9). By both, siblings
    don't influence returns. The exceptions are CVE-2022-27672, in the table above, and Branch Type Confusion, below.

  hv reads more into AMD's documents in two places. Where a processor has Automatic IBRS but lists no IBRS, hv takes the
  "IBRS protection" that it gives code at CPL 0 (APM §3.1.7) to include this. And on a processor that Branch Type
  Confusion affects, AMD's paper on that asks for the STIBP bit itself beside the IBPB on entry (revision 3.0, §6.1.2):
  while the bit is 0, the two threads share the branch target buffer's entries (§6.1.1), so the sibling may train them
  again after the IBPB. hv leaves the bit 0 there too, and takes the STIBP mode that IBRS enables to do the same.
  Whether real siblings behave so is a physical check, deferred to v2 (#2111).
- **SMT and Branch Type Confusion:** on an AMD processor that Branch Type Confusion affects, such as Zen 2, branch
  training may redirect the few steps that hv runs between a child's exit and the IBPB after it, as hv warns there
  ([speculation mitigations](architecture/partitions-and-world-switch.md#speculation-mitigations)). None of them is a
  return or an indirect branch, so the processor cuts each redirect short at decode. Before that, a single load may
  execute at the wrong target, and leak what the registers hold, which right after an exit is mostly the child's own
  (§3 of the same paper). With SMT enabled, more is open:
  - Two dependent loads may execute there, which AMD rules out with SMT disabled: it has seen them "under a highly
    specific set of internal timing conditions". They may leak limited information about hv's memory, such as whether a
    location holds one of two known values, but not arbitrary memory, which takes an operation between the two loads
    (§3). On Zen 2, `LS_CFG`'s bit 34 would keep the two from executing (§7.4). AMD calls it defense in depth, for each
    environment to weigh. hv doesn't set it, and the root can't.
  - A child on the core's other thread may do the training too, where the two threads share their predictions. hv's IBRS
    rules that out at all times, since every Zen 2 runs a guest with the OR of hv's `IA32_SPEC_CTRL` and its own
    (GuestSpecCtrl, APM Vol. 2 §15.37.1). But many Zen 2 processors list no IBRS, such as most desktop ones (family 17h,
    model 71h), and hv doesn't set STIBP there either. That child's training may then redirect any of hv's branches,
    returns and indirect branches included, whose speculation isn't cut short at decode. So hv refuses to start there,
    unless `unsafe_missing_microcode` lets it.

  AMD's papers don't say whether a sibling's training of branch types reaches hv on processors that SRSO affects and
  Branch Type Confusion doesn't, such as Zen 3 and Zen 4.
- **The root's performance counters and RAPL:** they keep counting while a child, or hv, runs on the root's CPU, so
  the root can observe a child's activity, and hv's. That's accepted, since the root is trusted by its children.
  Children reach neither: CPUID hides the PMU, RDPMC raises #GP, and their accesses to the PMU's and RAPL's MSRs exit to
  their VMM, which mustn't forward them to the real registers, where they would show other partitions' activity.
- **An IA32_SPEC_CTRL that CPUID doesn't list:** some nested hosts, such as WHPX on AMD, let the register work
  without listing it. hv decides from CPUID, so it leaves the register alone there, and keeps every partition from it,
  as CPUID implies: the root's accesses raise #GP, and a child's exit, and hv raises #GP for them where the child's MSR
  policy holds the register, as it does by default. A VMM whose policy leaves the register out gets them, and mustn't
  forward them to the real register. No partition's value stays in it for another, but neither hv nor its guests get
  its protections there. hv warns at boot where it finds the register working but unlisted. Real CPUs list it wherever
  they have it.
- **VMM compromise:** a VMM that its child compromises keeps its process's privileges in the root, though its
  `/dev/hv` handle reaches only its own partition.
- **Unproven mitigations:** new CPU vulnerabilities need new mitigations, chosen per CPU model.
- **Test settings:** local QEMU/WHPX runs may weaken mitigations, for example with WHPX's `ssd=off`, with the dev-only
  override of the host-bridge check, which QEMU's q35 machine needs since it has no such locks, with the dev-only
  override that lets hv start without a catch-all VT-d unit, which QEMU's DMAR lacks, or without one of the processor's
  own units, or with `unsafe_missing_microcode`, which hv needs where an outer hypervisor hides the CPU's fixes against
  speculation, as on most hosted runners. There, a child may read hv's memory, or another partition's, through the CPU's
  side channels.
- **Boot authenticity:** whoever controls the boot medium controls hv.
- **Resource channels:** every partition shares hv's deposit pool, its partition identifiers, its frame table, and
  the frames that VPs' run pages may take, so the root's calls on one child's behalf can change the outcomes of its
  calls on another's. They carry only the root's decisions, never register state, and T6 leaves them out, as it does
  timing ([verification](architecture/verification.md#what-the-proofs-dont-cover)).
- **A dispatch's duration:** `world::dispatch` writes the MSRs that it switches, and XCR0, only where the root's
  value and the child's differ, so how long a child's round trip to its VMM takes depends on whether the root's and
  the child's STAR, SFMASK, KERNEL_GS_BASE, TSC_AUX, IA32_XSS, and XCR0 are equal, which a child can time. None of
  them holds the root's kernel addresses; LSTAR and CSTAR, which do, are always written (hv-vp's
  `switch::msrs::always_written`, #2407).
- **Machine checks stop the machine:** under option A, a recoverable machine check that hits a child, or a CPU while
  it runs hv, still takes the whole machine down. Forwarding recoverable errors to the root is to be revisited on
  the bare-metal test machine.
- **The watchdog's reach:** it needs another CPU that enters hv while the hang lasts, so a machine whose CPUs are
  all stuck in hv, or that has one CPU, isn't covered. On bare metal, where the root's CPUs enter hv only for the
  operations that hv intercepts, a hang may be caught late.
