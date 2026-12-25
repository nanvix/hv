# hv architecture

These pages describe hv's architecture: its components and their responsibilities, the interfaces and protocols
between them, the invariants they maintain, and the trust boundaries. They follow the approved plan,
[PLAN.md](../PLAN.md) (§1, §2, §4, §6–§8), and must stay consistent with it. Terms are defined in the
[glossary](glossary.md).

These pages and the [threat model](../threat-model.md) describe the approved design, which lands on `main` in steps:
[theorem coverage](../theorem-coverage.md) tracks what's on `main`, and [composition](../composition.md) what's
proved of how its pieces fit together. Where a page claims a protection that `main` doesn't enforce yet, such as a
refusal at boot, it marks it as planned.

## Scope

hv is an x86-64 type-1 hypervisor, written in Rust and verified with Verus. It boots through UEFI on bare metal
and under QEMU, starts a privileged Azure Linux 4 **root partition** that owns every physical device, and isolates
the **child partitions** that the root creates: Linux first, then Windows Server 2025.

hv itself is a small isolation kernel: CPU virtualization, memory ownership, second-level translation (EPT), the
IOMMU (VT-d), and world switches between partitions. It has no scheduler, and no device drivers beyond its
consoles, the IOMMU, and the APIC. Linux in the root provides the drivers and the scheduling, and one VMM process
per child provides the device emulation.

Not in scope for now: nested virtualization inside partitions, live migration, device assignment to children,
confidential partitions, and a Windows root. Intel VT-x and VT-d come first. AMD's SVM backend (M8) is under way
beside them, on the same virtualization interface, and so is AMD-Vi, beside VT-d in the IOMMU component.

## Reading order

For a review of the architecture and its threat model, read in this order; each step builds on the ones before it.

1. This page, then the [threat model](../threat-model.md): what hv protects, from whom, and what it trusts.
2. [Boot](boot.md) and [the root partition](root-partition.md): how hv takes over the machine and runs Linux on it.
3. [Memory](memory.md), [partitions and the world switch](partitions-and-world-switch.md),
   [exits and interrupts](exits-and-interrupts.md), [the vLAPIC](vlapic.md) and [the hv-ctl device](hv-ctl.md), and
   [the virtualization interface](virtualization-interface.md): how children run. Then
   [the SVM backend](svm-backend.md): how the same interface runs on AMD.
4. [The hypercall interface](hypercall-interface.md), [hypercall dispatch](hypercall-dispatch.md),
   [root-side software](root-software.md), and [OpenVMM on hv](openvmm.md): how the root drives hv. Then
   [Hyper-V enlightenments](enlightenments.md): how a child that expects Hyper-V gets its interface, from the VMM
   first and from verified fast paths in hv later. Then [Windows children](windows-child.md): what a Windows Server
   2025 child needs, and how its image is made.
5. [Consoles and logging](consoles-and-logging.md), and [crash diagnostics](crash-diagnostics.md): what hv reports,
   and how it fails.
6. [Verification](verification.md), then [theorem coverage](../theorem-coverage.md) and
   [composition](../composition.md): what's proven, how far the proofs reach hv's code, and what stays argued. Last,
   [build and test](build-and-test.md).

## System overview

```mermaid
flowchart TB
    subgraph ROOT["Root partition: Azure Linux 4 (trusted, owns hardware)"]
        drivers["Native drivers for all physical devices"]
        hvctl["hvctl / libhv"]
        vmm["OpenVMM + virt_hv (one process per child)"]
        hvdrv["hvdrv (/dev/hv)"]
    end
    subgraph CHILDREN["Child partitions (mutually distrusting)"]
        lin["Linux children"]
        win["Windows Server 2025 children"]
    end
    HV["hv (VMX root, Rust + Verus)<br/>frame ownership, EPT, VT-d, world switch, hypercalls"]
    HW["x86-64 hardware: VT-x, VT-d, APIC, devices"]
    hvctl --> vmm --> hvdrv
    hvdrv -- "VMCALL hypercalls" --> HV
    vmm -. "device emulation via forwarded intercepts" .-> CHILDREN
    ROOT --> HV
    CHILDREN --> HV
    HV --> HW
    drivers -- "passthrough, VT-d identity domain" --> HW
```

- The root runs on every CPU in VMX non-root mode, on an identity EPT (guest-physical = host-physical) that leaves
  out hv's memory. It drives the hardware directly, and VT-d keeps its devices away from hv's memory.
- A child runs only when a VMM thread in the root dispatches one of its virtual processors (VPs) on the thread's
  current CPU (root-dispatched, KVM-style). Linux schedules those threads, so hv needs no scheduler.
- A child's I/O exits are forwarded to its VMM, which emulates the devices on top of the root's drivers.

**Who owns what**
- **hv:** VMX root mode; each CPU's VMX state; the EPT and VT-d tables; the frame ownership table; hv's own memory.
- **The root:** all physical devices and their interrupts. It allocates child RAM, runs the VMMs, and is trusted
  by the children.
- **Children:** mutually distrusting. They see only virtual devices.

## Component map

**hv** runs in VMX root mode on Intel's processors; an SVM backend for AMD is in progress (M8). Its components are
verified, except those marked trusted (see [verification](verification.md)).

| Component | Responsibility | Crates |
|---|---|---|
| Loader (trusted) | UEFI phase: loads hv and the root kernel, collects platform data, exits boot services | `hvloader`, `hvloader-core` |
| Entry and wiring | Entry (trusted assembly), per-CPU setup, and the glue that composes the components below; its unverified glue is trusted ("hv wiring") | `hv` |
| Boot | BootInfo validation; the boot-time allocator; the checks of the platform's lock bits, of the CPU features that write memory by themselves, and of the x2APIC; Linux boot-protocol setup for the root | `hv-boot` |
| ACPI | Table parsing: the DMAR first, and AMD-Vi's IVRS; the root's ACPI view without either | `hv-acpi` |
| Memory | Frame ownership table; hv's allocators | `hv-mm` |
| Paging | The page-table engine that hv's paging formats share; hv's page tables; the EPT and NPT formats, shared with VT-d where they match | `hv-paging` |
| EPT manager | The root's identity EPT and the children's EPTs, on the paging engine | `hv-ept` |
| Shootdown | EPT generations, the lazy flush at dispatch, and the shootdowns that unmaps run (T4) | `hv-shootdown` |
| IOMMU | VT-d: the units that the DMAR lists, checked and taken over from firmware; root identity domain, queued invalidation, fault reporting. AMD-Vi (M8, in progress): the IOMMUs that the IVRS lists, with every device in the root identity domain, and the command buffer's invalidations | `hv-iommu` |
| Virtualization interface | Arch-neutral control blocks, exits, nested paging, event injection | `hv-virt` |
| VMX backend | VMX enable, typed VMCS shadow, VM entry and exit | `hv-vmx` |
| SVM backend (M8, in progress) | SVM's capabilities, discovered, and SVM enabled on every CPU; the VMCB's layout, the permission maps, the intercept vectors, each CPU's ASIDs, and the mitigations around guest runs; next, hv-virt's control blocks run with VMRUN, as `hv-vmx` | `hv-svm` |
| VPs and world switch | VP state, run ownership, state switching, mitigations | `hv-vp` |
| Guest access | Guest page-table walker; guest-memory access; the MOV decoder for the accesses that hv emulates | `hv-guest` |
| vLAPIC (stage B) | hv-resident virtual LAPIC ([vLAPIC](vlapic.md)) | `hv-vlapic` |
| Partitions | Partition lifecycle and per-partition policies; the root's policies; the [hv-ctl device](hv-ctl.md)'s model | `hv-partition` |
| Hypercalls | Dispatcher, privilege checks, input and output copies | `hv-hypercall` |
| SMP | Locks, per-CPU mailboxes, IPIs (NMI kicks, AP start-up); the CPUs that hv runs on, and which of them run root vCPUs; TSC calibration | `hv-smp` |
| Consoles | Serial output (trusted, output-only); the text console on the framebuffer, of which only `gop::pixels`, the store, is trusted; the log ring | `hv-console` |
| Instruction wrappers (trusted) | Specified wrappers for VMX, MSR, port I/O, CR, and XSAVE instructions | `hv-intrinsics` |
| Shared ABI | Hypercall ABI and boot protocol in plain Rust, shared with the loader and the root; its view for verified crates (type specifications and checked constants) | `hv-abi`, `hv-abi-verus` |
| Specifications | Trusted hardware models; the abstract model, theorems, and ABI semantics | `hv-hwspec`, `hv-spec` |

**Root-partition software** is trusted by the children but not verified (see [root-side software](root-software.md)):

| Component | Responsibility |
|---|---|
| Azure Linux 4 with `kernel-hv` | The root OS: drivers for all devices, scheduling; the stock kernel rebuilt with Rust enabled |
| `hvdrv` | Kernel module: `/dev/hv`, memory pinning, deposits, the VP run loop |
| `libhv`, `hvctl` | A safe Rust API over `/dev/hv`; the management CLI, with one supervised VMM per partition |
| OpenVMM with `virt_hv` | One VMM process per child: device models, firmware, instruction emulation, and in stage A, the user-mode APIC |
| `hv-testvmm` | A tiny VMM that runs flat test payloads during bring-up |

**Children:** minimal direct-boot Linux kernels for fast tests; Azure Linux 4 guests booting through UEFI and
VMBus; later, Windows Server 2025 (M7).

## Trust boundaries

```mermaid
flowchart LR
    subgraph CH["Children: untrusted, mutually distrusting"]
        CA["Child A"]
        CB["Child B"]
    end
    subgraph HVZ["hv: trusted by everyone"]
        HV["Verified core + trusted base"]
    end
    subgraph RT["Root: trusted by its children, confined by hv"]
        VMM["VMM processes"]
        RK["Root kernel + hvdrv"]
        DEV["Physical devices"]
    end
    MEM[("Physical memory")]
    CA -- "B1 VM exits" --> HV
    CB -- "B1 VM exits" --> HV
    CA -. "B3 no direct path" .- CB
    HV -- "B2 forwarded exits" --> VMM
    RK -- "B4 hypercalls, intercepts" --> HV
    DEV -- "B5 DMA through VT-d" --> MEM
    HV -- "EPT and VT-d tables" --> MEM
```

| | Boundary | Crossed by | Enforced by | Theorems |
|---|---|---|---|---|
| B1 | Child → hv | VM exits | VMX controls, the child's EPT, verified exit handlers, CPUID/MSR policy | T1, T2, T5, T6, T8, T9, T10 |
| B2 | Child → its VMM | Forwarded exits: port I/O, MMIO, MSRs, Hyper-V calls, and in stage A, HLT | The VMM (trusted, not verified); one process per child | — |
| B3 | Child ↔ child | Nothing: child-to-child sharing is excluded | Separate EPTs built from the ownership table; state switched on every partition change | T1, T5, T6, T10 |
| B4 | Root → hv | Hypercalls, intercepted instructions | Identity EPT without hv frames, the intercept policy, the verified dispatcher | T2, T3, T7, T9 |
| B5 | Devices → memory | DMA | The VT-d root identity domain, which leaves out hv frames | T2, T3, T4 |
| B6 | Verified ↔ trusted code | Calls into the trusted base | A specification for every trusted item, reviewed in [TRUSTED.md](../TRUSTED.md) and [approved](verification.md#growing-the-trusted-base) before it merges | — |

The root is trusted *by its children*: it can read and write their memory and it controls their devices. hv
doesn't trust the root for its own integrity, though: whatever the root does, it can't reach hv's memory or
corrupt hv's state (T2, T3, T7, T9). The [threat model](../threat-model.md) develops this.

## Pages

| Page | Covers | Plan |
|---|---|---|
| [README.md](README.md) | Overview, component map, trust boundaries, page index | §1, §2, §4.1, §5 |
| [glossary.md](glossary.md) | Terms used across these pages | — |
| [boot.md](boot.md) | Firmware to a running root; VT-d first; BootInfo; INIT/SIPI; the Linux boot contract | §4.2 |
| [root-partition.md](root-partition.md) | Trust, identity EPT, LAPIC, NMI, memory types, CPUID, intercepts | §4.3 |
| [partitions-and-world-switch.md](partitions-and-world-switch.md) | Dispatch model, run loop, how a dispatch ends, run ownership, state switching, VMCS migration | §4.4 |
| [memory.md](memory.md) | Frame ownership, child RAM, unmap and TLB shootdown, deposits, metadata pools | §4.5 |
| [exits-and-interrupts.md](exits-and-interrupts.md) | Exit routing, MMIO emulation, interrupt stages A and B, run cancellation | §4.6 |
| [vlapic.md](vlapic.md) | hv's verified vLAPIC (stage B): moving from stage A, the contract with the VMM, state, inputs and outputs, halts and wakes, the timer, IPIs and kicks, INIT/SIPI, the assists, the theorems (T5 to T8), the SDM choices | §4.6 |
| [hv-ctl.md](hv-ctl.md) | The hv-ctl device, hv's virtual PCI function for notifications to the root: where it appears, its configuration space and MSI-X registers, how the root's accesses are emulated, delivery, and what's verified | §4.6 |
| [virtualization-interface.md](virtualization-interface.md) | The arch-neutral interface that the VMX and SVM backends implement: capabilities, control blocks and processors, exits and routing, events, nested paging, invalidation, INIT/SIPI signals | §5, §9.4 |
| [svm-backend.md](svm-backend.md) | The SVM backend (M8) without optional assists: its choices, components, the interface on SVM, `hv-svm`'s layers, hardware models, scenarios, AMD-Vi, and the items that wait for other lines | §7.6, §9.4 |
| [svm-control-blocks.md](svm-control-blocks.md) | The SVM backend's capabilities, control blocks (the VMCB behind the interface's view), entry under GIF, and exits | §9.4 |
| [svm-events-and-paging.md](svm-events-and-paging.md) | The SVM backend's instruction lengths without next-RIP, events without vNMI, NPT beside EPT, ASIDs, and the partition table over the nested format | §9.4 |
| [consoles-and-logging.md](consoles-and-logging.md) | Console ownership, log ring, framebuffer hand-over | §4.7 |
| [crash-diagnostics.md](crash-diagnostics.md) | The persistent log, the panic screen, the watchdog, machine checks, exit counters | §4.3, §4.7 |
| [hypercall-interface.md](hypercall-interface.md) | Discovery, calling convention, call classes, privileges, the ABI crate | §4.8 |
| [hypercall-dispatch.md](hypercall-dispatch.md) | hv's side of a hypercall: the VMCALL hookup, the dispatcher, the partition table and its ports, the lock | §4.8, §5 |
| [root-software.md](root-software.md) | `kernel-hv`, `hvdrv`, `libhv`, `hvctl`, OpenVMM, images | §4.9 |
| [openvmm.md](openvmm.md) | OpenVMM's `virt_hv` backend: the fork, setting up a child, guest memory, VP state, the run loop, kicks, interrupt stages | §4.6, §4.9 |
| [enlightenments.md](enlightenments.md) | Hyper-V enlightenments: forwarding them to OpenVMM's `hv1` emulator first, overlay pages, hypercall namespaces, then verified fast paths that each partition opts into | §9.4 |
| [windows-child.md](windows-child.md) | Windows Server 2025 children (M7): their devices, what Windows needs against what hv and the fork give, the gaps, making the image, where they run, and the order of the work | §8.3, §9.4 |
| [verification.md](verification.md) | Verification layers, theorems, verified vs. trusted, concurrency proofs | §6 |
| [build-and-test.md](build-and-test.md) | Windows host, Docker, QEMU/WHPX nesting, scenarios, CI | §7, §8 |

Related documents: [threat model](../threat-model.md), [ABI](../abi.md), [trusted base](../TRUSTED.md),
[testing](../testing.md), [bare metal](../bare-metal.md), [verification commands](../verification.md),
[theorem coverage](../theorem-coverage.md), [hvdrv](../hvdrv.md) with its `/dev/hv` interface, [hvctl](../hvctl.md),
and the [Linux boot-protocol checklist](../linux-boot-checklist.md).

## Maintaining these docs

**What belongs here:** components and responsibilities; interfaces, named at the level of hypercalls, shared
records, and protocols; invariants, with the theorems they serve; protocols, as sequence and state diagrams;
trust boundaries; and brief rationale (why this design over the alternatives in PLAN.md §2.2).

**What belongs elsewhere:** plans, status, and decisions go in [PLAN.md](../PLAN.md); ABI encodings in
[abi.md](../abi.md); `/dev/hv`'s operations in [hvdrv.md](../hvdrv.md); verification commands in
[verification.md](../verification.md); trusted items in [TRUSTED.md](../TRUSTED.md); tests in
[testing.md](../testing.md); procedures in [bare-metal.md](../bare-metal.md); implementation details (functions,
types, files, data layouts) in the code and its rustdoc.

**Rules:**
- Update the page in the same PR that changes the architecture. If the page hasn't landed yet, put the text in
  the PR body under "Architecture docs".
- One page per architectural area. Split a page that grows past about 250 lines, and add the new page to the index.
- Diagrams are Mermaid (`flowchart`, `sequenceDiagram`, `stateDiagram-v2`); check that they render on GitHub.
- Name components, hypercalls, and protocols; never functions, types, or files. Crate names appear only where
  they denote components, as in the component map.
- Each page names its plan sections at the top and ends with its open points (each with the todo that settles
  it) and related pages.
- If a page and the plan disagree, the plan wins until it's updated; report the conflict.
