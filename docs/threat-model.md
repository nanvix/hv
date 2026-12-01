# Threat model

This document states what hv protects, against whom, under which assumptions, and how each defense maps to the
verification theorems (T1–T9, [architecture: verification](architecture/verification.md)). It covers hv v0: Intel
VT-x and VT-d, root-dispatched children, and Linux and Windows children. It follows PLAN.md §1, §2, §4.3, §6, and §10.
The owner reviews it, and every change to hv's trust boundaries updates it.

## System summary

hv is the only code in VMX root mode. The Azure Linux root partition owns every device, runs one VMM process per
child, and is trusted by the children. Children are untrusted and mutually distrusting. See the
[architecture overview](architecture/README.md#trust-boundaries) for the trust boundaries.

```mermaid
flowchart LR
    MC["Malicious child"]
    DEV["Malicious or buggy device"]
    HV["hv"]
    VMM["The child's VMM, in the root"]
    UARCH["Shared microarchitecture:<br/>predictors, buffers, caches, SMT"]
    IOMMU["VT-d"]
    MEM[("Memory")]
    MC -- "VM exits" --> HV
    MC -- "forwarded exits" --> VMM
    MC -- "side channels" --> UARCH
    DEV -- "DMA and interrupt messages" --> IOMMU
    IOMMU --> MEM
```

## Assets

1. **hv's integrity:** its code and data, page tables, EPT and VT-d tables, the frame ownership table, VMCSs, and
   saved VP state.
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
- **Side channels.** A child may try to observe microarchitectural state that another partition or hv left
  behind: branch predictors, return stack buffers, CPU fill and store buffers, branch history.
- **SMT siblings.** A child may run on the sibling hyperthread of another partition's VP, or of hv while it
  handles another partition's exit.

## The trusted root

- **Trusted by its children.** The root allocates their RAM and can read and write it, runs their VMMs, owns the
  devices behind their virtual devices, schedules their VPs, sets their CPUID and MSR policies, and reads and
  writes their register state. A compromised root compromises every child, by design, as with Xen's dom0 and the
  Hyper-V root.
- **Confined by hv.** The root can't reach hv's memory from the CPU or by DMA (T2, T3), its hypercalls are validated
  (T7, T9), and verified handlers process its intercepted instructions. A faulty or malicious root can harm its
  children and the platform's availability, but not hv's integrity.
- **Its VMMs are the largest child-facing surface outside hv.** A child that compromises its VMM gains that VMM's
  privileges in the root.

## Assumptions

- The CPU, chipset, and IOMMU behave as Intel specifies and as `hv-hwspec` models them. Firmware, SMM, and
  microcode are trustworthy.
- Firmware locks the platform registers that could remap memory or relocate the IOMMU's registers. hv doesn't
  police the root's PCI configuration accesses.
- No malicious DMA happens between the loader's start and the moment hv enables VT-d, unless firmware's pre-boot
  DMA protection covers that window and hv takes it over.
- The boot medium and hvloader are authentic: there's no Secure Boot signing or measured launch for hv yet.
- The trusted base in [TRUSTED.md](TRUSTED.md) is correct, as are Verus, Z3, rustc, and the linker.
- The root is configured as planned: no NMI watchdog at first, s2idle as its only sleep state, and core scheduling
  of VP threads where SMT isolation matters.

## Out of scope

- Physical attacks (bus probing, cold boot, tampering) and fault injection, including rowhammer-style attacks.
- Compromised firmware, SMM, platform management engines, or microcode.
- Protecting children from the root and its devices; confidential partitions.
- Denial of service by the root.
- Side channels beyond the mitigations below, such as cache timing across cores.
- Device assignment to children, which needs per-child IOMMU domains and interrupt remapping; nested
  virtualization inside partitions; live migration.
- Supply-chain attacks on dependencies, and each guest's internal security.

## Mitigations

| Threat | Mitigation | Assurance |
|---|---|---|
| A child reaches another child's memory | A child's EPT maps only frames shared with that child; a frame is shared with at most one child | T1 |
| A child reaches the root's private memory | The same EPT rule | Global invariant; see the open questions |
| A child, the root, or a device reaches hv's memory | No EPT or VT-d mapping of hv frames; VT-d first at boot; ATS, PRI, and PASID off; IOTLB drain on deposit | T2, T3; `root-dma-isolation` |
| A stale translation outlives an unmap | EPT generations, acknowledged NMI kicks, INVEPT before re-entry, IOTLB drain | T4 |
| An interrupt reaches the wrong VP | Only a VP's own VMM, or its partition's vLAPIC, injects into it | T5 |
| Register state leaks across a world switch | Switch obligations from the allowlist; features masked until fully switched | T6 |
| Malformed hypercall or exit inputs | Verified dispatcher and handlers; inputs copied in once | T7, T9; fuzzing; `isolation-negative` |
| Crafted state breaks VM entry | A typed VMCS shadow, checked against the modeled entry checks | T8 |
| A child crashes or stalls hv | Panic freedom; any physical interrupt ends a child's dispatch | T9; `child-tests` |
| A child triple-faults | Reported to its VMM; only that child stops | `child-tests` |
| A child uses VMX | VMX is hidden, and VMX instructions raise #UD | Verified exit handlers |
| Speculation across partitions | IBPB, VERW where needed, RSB fill, and the BHI mitigation on every partition change | Tested, not proven |
| SMT siblings | Linux core scheduling of VP threads | Root configuration |
| The root misuses MTRRs, microcode, sleep states, or the APIC base | Virtualized MTRRs; blocked microcode loads; refused S3 and S4; refused relocation | Verified exit handlers |

## Residual risks and known limitations

- **No interrupt remapping yet.** A device can send arbitrary interrupt messages, including NMIs and INITs, to any
  CPU. hv treats an NMI that no mailbox explains as the root's, and an INIT reaches the INIT/SIPI state machine, so
  this threatens the root's availability, not hv's memory.
- **Merged root NMIs:** a root NMI that coincides with a kick is lost.
- **SMT and caches:** SMT isolation depends on the root's configuration, and cache timing across cores isn't
  mitigated.
- **VMM privileges:** who may open `/dev/hv`, and whether a VMM can reach other partitions, is still open.
- **Unproven mitigations:** new CPU vulnerabilities need new mitigations, chosen per CPU model.
- **Test settings:** local QEMU/WHPX runs may weaken mitigations, for example with WHPX's `ssd=off`.
- **Boot authenticity:** whoever controls the boot medium controls hv.

## Open questions

These are listed for the owner's review, each with a recommendation.

1. **Children and the root's devices.** Should hv keep child RAM out of the root's VT-d domain? *Recommendation:*
   not in v0, since children trust the root; revisit with device assignment and isolated children.
2. **Platform register locks.** Should hv check at boot that firmware locked the memory-map and IOMMU-base
   registers, and refuse to start if not? *Recommendation:* yes, plus a later review of root PCI configuration
   writes.
3. **Child confinement.** T1 speaks about pairs of children. *Recommendation:* add a theorem that a child reaches
   only the frames shared with it, which also covers the root's private memory.
4. **SMT.** Rely on core scheduling, or require SMT off for strong isolation? *Recommendation:* core scheduling by
   default, with SMT off documented as the strong option.
5. **Hypercalls from root user mode.** *Recommendation:* hv refuses VMCALL from root CPL 3, so that only the root
   kernel, through `hvdrv`, can call hv.
