# Glossary

Terms used across the [architecture pages](README.md). Add a term here when a page starts relying on it.

| Term | Meaning |
|---|---|
| ABI v0 | The first frozen version of hv's hypercall interface, specified in [abi.md](../abi.md) |
| AMD-Vi | AMD's IOMMU (DMA remapping), which takes VT-d's place on AMD platforms ([boot](boot.md#amd-vi-first)) |
| AP, BSP | Application processor; bootstrap processor (the CPU that runs firmware and the loader) |
| ASID | SVM's tag for a guest's cached translations, as VPID is VMX's; hv takes a fresh one rather than flush by ASID ([SVM events and paging](svm-events-and-paging.md)) |
| BootInfo | The record that the loader hands to hv: memory map, ACPI and SMBIOS pointers, framebuffer mode, payloads |
| Child partition | A partition that the root creates and manages; untrusted, and isolated from other children |
| Deposit, withdraw | The root gives pages to hv for metadata; the root takes unused ones back, zeroed |
| DispatchVp | The hypercall that runs a child VP on the calling CPU until hv returns to the root: at an exit for the VMM, at a physical interrupt, or at one of hv's [bounds](partitions-and-world-switch.md#ending-a-dispatch) |
| DMAR, DRHD, RMRR | The ACPI table that describes VT-d; one IOMMU unit; a firmware region that devices may DMA to |
| EMS, SAC | Windows' Emergency Management Services, a headless console on a serial port; its Special Administration Console, a command line there ([Windows children](windows-child.md)) |
| Enterable state | A VP's registers and activity that the platform's CPUs can enter with hv's controls, fixed at boot; `DispatchVp` enters a VP only in one ([what a dispatch accepts](partitions-and-world-switch.md)) |
| Entry gate | A per-CPU flag that holds a VM entry back when hv has work for the CPU first, such as a kick whose NMI arrived while the CPU was in hv |
| EOI broadcast | The EOI message that a local APIC sends the I/O APICs when software ends a level-triggered interrupt |
| EPT | Extended page tables: per-partition translation from guest-physical to host-physical addresses |
| EPT generation | A partition's generation number, renewed when its mappings or rights are removed; each CPU compares it with the generation it last flushed, to flush lazily |
| EPTRTA | A partition's EPT root, which tags every guest-physical and combined translation that a CPU caches for it (EP4TA in older editions of Intel's SDM) |
| Exit message | What hv writes into the run page when an exit needs the VMM, in the TLFS intercept-message layout |
| Frame ownership table | hv's record of the owner of every physical frame; the core verified invariant |
| GPA, HPA, GVA | Guest-physical, host-physical, and guest-virtual addresses |
| Ghost TLB | The verification model of the translations that CPUs and IOMMUs may have cached |
| hv-ctl device | A virtual PCI device that hv presents to the root, to notify it with MSI-X (stage B) |
| hv wiring | The hv binary's unverified Rust glue, such as its descriptor tables, IDT, and boot sequence; part of the trusted base |
| HvPool | Pages the root deposited for hv's metadata, each free or holding one partition's metadata |
| Identity EPT, identity domain | The root's EPT and VT-d domain: GPA = HPA, leaving out hv's frames |
| Intercept, VM exit | A configured event that transfers control from a partition to hv |
| Interrupt window, NMI window | A VM exit that the processor takes as soon as the guest can take an interrupt, or an NMI, so that hv or the VMM can inject the event that waited for it |
| IOTLB | The IOMMU's translation cache |
| IVRS, IVHD, IVMD | The ACPI table that describes AMD-Vi; one IOMMU's block in it; a block of memory that devices use, which firmware asks the OS to map one to one, to keep from devices, or to exclude from translation, and which hv reserves whatever its flags ([boot](boot.md#amd-vi-first)) |
| Kick | An NMI that makes a CPU process its mailbox now |
| Mailbox | A per-CPU, generation-numbered slot for cross-CPU requests, acknowledged by the target |
| NPT | Nested page tables: SVM's per-partition translation from guest-physical to host-physical addresses, as EPT is VMX's |
| Partition | The unit of isolation: an address space, its VPs, and their policies |
| Partition cap | The most partitions that hv hosts at once, the root's included; `hv.toml` sets it, and hv's discovery reports it, which is 1 where children can't run on the platform |
| Persistent log region | RAM that keeps hv's log across a warm reboot, at an address that hvloader keeps stable ([crash diagnostics](crash-diagnostics.md)) |
| Quarantine | Keeping a pool frame that an unmap unlinked from the EPT out of reuse until the invalidation that follows the unmap is done |
| Rep call | A hypercall over a list of elements; hv bounds its time, and the root re-executes it to continue |
| Root partition | Azure Linux 4: owns all devices, runs the VMMs, and is trusted by the children |
| Run page | A per-VP page shared by hv, `hvdrv`, and the VMM: exit messages and run controls such as `immediate_exit` |
| Shootdown | Invalidating a partition's cached translations on the CPUs that may hold them: a new EPT generation, kicks to the CPUs that run the partition, and their acknowledgments; the others flush before they run it again |
| Stage A, stage B | A child's interrupts emulated by the VMM's user-mode APIC, or by hv's verified vLAPIC, OpenVMM's default where hv offers it |
| SVM | AMD's virtualization extension (AMD-V), which hv's SVM backend drives (M8; [SVM backend](svm-backend.md)) |
| TLFS | The Hyper-V Top-Level Functional Specification, whose calling convention, exit messages, and register names hv's ABI follows |
| Trusted base | Code and models that verification assumes rather than proves; listed in [TRUSTED.md](../TRUSTED.md) |
| VMCB | SVM's control block: one per VP, plus a host VMCB per CPU, as the VMCS is VMX's |
| VMCS | The VMX control structure: one per VP, plus one root VMCS per CPU |
| VMM | The virtual machine monitor in the root: OpenVMM with the `virt_hv` backend, one process per child |
| VMX root, non-root | The CPU mode hv runs in; the mode partitions run in |
| vLAPIC | hv's verified virtual local APIC for a child VP, in stage B ([vLAPIC](vlapic.md)) |
| VP | Virtual processor |
| VPID | A tag that VMX attaches to cached linear and combined translations: the root has one, and each child's VP one of its own |
| VT-d | Intel's IOMMU (DMA remapping) |
| Watchdog | hv's software check that no CPU stays in hv too long: another CPU in hv sends a hung one an NMI that makes it report where it is, then stops hv ([crash diagnostics](crash-diagnostics.md#the-watchdog)) |
| WHP, WHPX | The Windows Hypervisor Platform, the API through which a Windows host's VMMs run VMs on Hyper-V; QEMU's accelerator over it |
| World switch | Switching a CPU from one partition's context to another's |
| xAPIC, x2APIC | LAPIC access modes: memory-mapped registers; MSRs |
