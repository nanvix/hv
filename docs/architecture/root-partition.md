# The root partition

Plan: §4.3, with details from the `smp-bringup` and `root-vmx` entries in §9.4.

The root partition is Azure Linux 4. It runs on every CPU in VMX non-root mode and drives the hardware natively.
This page describes the contracts it runs under; how hv builds it is on the [boot](boot.md) page.

## Trust

- The root is in its children's trusted base, as in Hyper-V and Xen's dom0. It allocates their memory, runs their
  VMMs, and owns the devices behind their virtual devices.
- The root is **confined** by hv. It can never reach hv's memory, from the CPU (EPT) or by device DMA (VT-d), and
  every hypercall it makes is checked against the ABI (T2, T3, T7, T9).
- A root failure is a platform failure. When the root triple-faults, hv panics and resets the platform.

## What the root sees

```mermaid
flowchart LR
    R["Root vCPU i, always on CPU i"]
    EPT["Identity EPT"]
    RAM["All RAM except hv's frames"]
    MMIO["Device MMIO, except the IOMMU registers"]
    LAPIC["Physical LAPIC, direct"]
    HV["hv exit handlers"]
    DEV["Root's devices"]
    DOM["VT-d root identity domain"]
    R -- "memory accesses" --> EPT
    EPT --> RAM
    EPT --> MMIO
    R -- "APIC accesses" --> LAPIC
    R -- "intercepted instructions, MSRs, ports" --> HV
    DEV -- "DMA" --> DOM
    DOM --> RAM
```

**Identity EPT.** Guest-physical equals host-physical over all RAM except hv-owned frames (`Hv` and `HvPool` in the
[frame ownership table](memory.md)). MMIO is passed through, except the IOMMU registers. Child RAM is root memory,
so it stays mapped in the root while a child uses it. The identity EPT changes rarely, only for deposits,
withdrawals, and MTRR updates; those changes are batched and invalidated on every CPU.

## The LAPIC contract

The root uses the physical LAPIC directly. External-interrupt exiting is off while the root runs, so interrupts
reach its IDT natively.
- Allowed: xAPIC → x2APIC transitions and the architectural disable and enable sequences.
- `IA32_APIC_BASE` writes are checked, and relocation is refused. Physical APIC IDs and the MADT are exposed as-is.
- The root owns the physical LAPIC timer, the LVTs, and the TPR.
- Children never touch the physical LAPIC: their APIC is virtual, with a TPR shadow or CR8 exiting. So the root's
  LAPIC state survives child execution.

## The NMI policy: mailboxes and kicks

hv's cross-CPU requests use **generation-numbered mailboxes with acks and retries**. The **kick** is an NMI, sent
only to CPUs that must act *now*:
- for a child unmap, the CPUs currently running that child;
- for root-EPT changes (deposits, MTRR updates), all CPUs. These changes are rare and batched.

Everything else is invalidated lazily: each CPU compares EPT generations at dispatch.

```mermaid
sequenceDiagram
    participant S as Requesting CPU, in hv
    participant M as Target's mailbox
    participant T as Target CPU
    S->>M: post the request with generation g
    S->>T: NMI kick
    Note over T: NMI exit if a partition is running,<br/>otherwise hv's NMI handler
    T->>M: take every pending request up to g
    Note over T: act on them, for example INVEPT
    T->>M: ack g
    Note over T: resume the interrupted context
    loop until the ack reaches g
        S->>M: check the ack
        opt timeout
            S->>T: kick again, since NMIs can merge
        end
    end
```

NMIs carry no vector and can merge, so a target always drains every pending request, and senders retry. An NMI
that no mailbox explains belongs to the root and is re-injected into it as a virtual NMI. The root runs with
`nmi_watchdog=0` at first. A root NMI that merges with a kick is lost; that's a documented limitation.

## Memory types and MTRR virtualization

- hv builds a normalized **host physical-type map** from the fixed, variable, and default MTRRs plus firmware
  resources. RAM is WB and MMIO is UC, unless the MTRRs say otherwise.
- The identity EPT carries these types with IPAT = 0, so the root's PAT still applies. For example, EPT UC
  combined with PAT WC gives WC, so write-combining framebuffers work.
- The root's MTRR reads and writes are virtualized. A change takes effect in a rendezvous of all CPUs:

```mermaid
sequenceDiagram
    participant R as Root vCPU writing an MTRR
    participant H as hv on that CPU
    participant O as hv on every other CPU
    R->>H: MTRR write exit
    H->>O: rendezvous request (mailbox and NMI kick)
    Note over H,O: every CPU waits in hv
    Note over H: update the virtual MTRRs and the identity EPT's memory types
    H->>O: release
    Note over H,O: each CPU runs INVEPT before it resumes the root
    H->>R: resume after the write
```

## CPUID policy

- Native, minus VMX and any feature hv can't support.
- The hypervisor bit is hidden by default, so the root behaves as on bare metal.
- hv's discovery leaves at `0x4000_0000` and up are always present; that's how `hvdrv` finds hv.
- Root vCPU *i* always runs on CPU *i*, so on hybrid CPUs each root vCPU sees its own core's CPUID.

## Intercepts

Intercepts are minimal: the root runs on (almost) bare hardware.

| Intercept | Why | Effect |
|---|---|---|
| VMX instructions | No nested virtualization in partitions | Inject #UD |
| VMX and feature-control MSRs | VMX belongs to hv | Hidden |
| CPUID | The CPUID policy | As above |
| CR accesses | Bits that hv owns, such as CR4.VMXE | Shadowed |
| XSETBV | XSAVE features must be supported and switched | Checked |
| MTRR reads and writes | Memory types live in the EPT | Virtualized and folded into EPT memory types |
| `IA32_APIC_BASE` writes | The LAPIC contract | Mode changes allowed, relocation refused |
| Microcode loads | A microcode update would change the CPU underneath hv; hv-managed early microcode comes later | Blocked |
| ACPI sleep requests for S3 and S4 | hv doesn't support suspend and resume | Refused; the root uses s2idle |
| INVD | It would discard dirty cache lines, including hv's | Never executed natively |
| GETSEC | TXT/SMX state affects VMX | Handled per policy |
| COM1 ports, in QEMU | hv owns COM1 ([consoles](consoles-and-logging.md)) | Reads return 0xFF, writes are dropped |
| INIT and SIPI | AP start | The [INIT/SIPI state machine](boot.md#ap-start-the-initsipi-state-machine) |
| NMIs | The NMI policy | Mailbox work, or re-injection into the root |
| Triple fault | A root failure | hv panics and resets the platform |

## Design rationale

- **A Linux root from day one** (PLAN.md §2.2), rather than a hybrid with devices inside hv, static partitioning,
  or a monolithic hypervisor: Linux brings drivers for all the hardware, so hv stays small enough to verify. The
  cost is the root in the children's trusted base, as with Xen's dom0.
- **Identity mapping:** devices and drivers work unchanged, because DMA addresses are physical addresses, and hv
  can use the root's hypercall arguments directly, because GPA = HPA.
- **A direct LAPIC:** the root keeps native interrupt, timer, and IPI performance, and hv emulates no APIC for it.
- **Minimal intercepts** keep exit overhead low and the verified exit surface small.

## Open points

- What hv does when the root touches the hidden IOMMU registers (`root-vmx`).
- Whether the virtual MTRRs are per vCPU or partition-wide; Linux programs the same values on every CPU
  (`root-vmx`).
- The GETSEC policy, and the `IA32_FEATURE_CONTROL` and TXT cases (`vmx-enable`, `root-vmx`).
- How an unexplained NMI that arrives while a child runs reaches the root (`world-switch`).
- hv-managed early microcode (not scheduled).

Related: [boot](boot.md), [memory](memory.md), [partitions and the world switch](partitions-and-world-switch.md).
