# Hyper-V enlightenments

Plan: §9.4 `hyperv-enlightenments` (M7), with `openvmm-virt-hv` and `vlapic-hv`.

A child that believes it runs on Hyper-V uses the hypervisor's synthetic interface, HV#1 (the TLFS):
- CPUID's hypervisor leaves, from 4000_0000h;
- synthetic MSRs, from 4000_0000h;
- hypercalls through VMCALL;
- pages that the hypervisor fills at addresses the guest chooses: the hypercall page, the reference TSC page, the
  SynIC's message and event-flag pages, and the VP assist page.

hv takes the interface on in two steps (owner decision, 2026-12-03):
1. **Forwarding.** hv implements none of the interface's semantics: it only forwards the exits to the child's VMM,
   where OpenVMM's Hyper-V emulator (`hv1`) provides the interface, as OpenVMM does on hosts whose hypervisor offers
   none. The VMM doesn't recommend the paravirtual remote TLB flush or IPI, so guests flush their TLBs and send IPIs
   as they do on hardware.
2. **Verified fast paths.** hv takes over the hot paths in verified code, the flush and IPI hypercalls among them,
   for each partition whose VMM opts in at setup, and keeps forwarding the rest.

## Step 1: forwarding

**hv** already forwards everything the emulator needs:
- A child's VMCALL exits to its VMM with a `HYPERCALL_INTERCEPT` message: the registers of the TLFS calling
  convention, and XMM0 to XMM5. It does so at any CPL, and hv never interprets a child's VMCALL.
- Synthetic MSRs can't join a child's MSR policy, since hv can't handle them, so every access exits with
  `MSR_INTERCEPT`.
- CPUID's hypervisor range is the VMM's. hv answers it from the VP's CPUID table without an exit, and the VMM sets
  the hypervisor-present bit.

**OpenVMM's hv backend** is gaining the interface, through the emulator, for a partition that OpenVMM runs with its
`--hv` option (in review in the fork, after APIC part 2):
- the hypervisor leaves, with the hypervisor bit set;
- the hypercall page, with the hypercalls that VMBus uses, `HvPostMessage` and `HvSignalEvent`;
- the synthetic MSRs of the VP index, the reference counter, the TSC and APIC frequencies, the SynIC and its
  timers, and the invariant-TSC control.

Its hypervisor leaves don't recommend the hypercalls for remote TLB flushes or for IPIs (owner decision, 2026-12-03).
A guest then shoots down its TLBs with IPIs, and sends IPIs through its APIC's ICR, as on hardware, so the only
hypercalls that the VMM serves in this step are VMBus's. Without `--hv`, children run unenlightened: they get no
hypervisor leaves, and the VMM raises #GP for their synthetic MSR accesses and #UD for their VMCALLs. Until this
work lands, the backend runs every child unenlightened, but stops the VP on a hypercall exit: it answers the MSRs
that Linux reads at boot, and raises #GP for every other MSR exit, synthetic MSRs included.

**OpenVMM's emulator** provides the whole interface wherever the host lacks it: in OpenVMM's emulated mode on
Windows, in its macOS backend, and in OpenHCL's paravisor for confidential VMs. It covers:
- the guest OS ID, the hypercall page, the VP index, the reference counter and TSC page, and the TSC and APIC
  frequencies;
- the VP assist page, with lazy EOI;
- the SynIC (message and event-flag pages, SINTs, EOM) and synthetic timers;
- the hypercalls that VMBus and device interrupts use.

Its timers run on the VMM's clock: the VMM scans them before each dispatch, and wakes the VP when one fires. Its
SINTs go through the VMM's APIC.

## The forwarding path

```mermaid
sequenceDiagram
    participant C as Child VP
    participant H as hv
    participant D as hvdrv
    participant V as VMM (OpenVMM's hv backend)
    participant E as hv1 (emulator and dispatcher)
    C->>H: VMCALL, from the hypercall page that hv1 wrote
    H->>H: a child's VMCALL: write HYPERCALL_INTERCEPT in the run page
    H-->>D: DispatchVp returns: exit
    D-->>V: the dispatch returns to the VP's thread
    V->>E: the message's registers, CPL, and instruction length
    alt CPL above 0, or the hypercall page disabled
        E-->>V: invalid opcode
        V->>H: SetVpRegisters, through hvdrv: pending event 0, an invalid-opcode fault, with RIP unchanged
    else
        E->>E: run the call, with its input and output pages in guest memory
        E-->>V: the status, and any fast outputs
        V->>V: register page: RAX, fast outputs in RDX, R8, and XMM0 to XMM5, RIP past the VMCALL
    end
    V->>D: dispatch again
    D->>H: DispatchVp
    H->>H: take the register page's dirty fields
    H->>C: re-enter
```

These completion rules are in the [ABI](../abi.md#exit-messages). A rep call that the VMM stops early keeps RIP on
the VMCALL, with its new start index in the control word (RCX, or EDX:EAX in the 32-bit form), as hv's own calls do.

**Synthetic MSRs** take the same path, with `MSR_INTERCEPT`. `hv1` answers them, or the VMM's APIC does for the APIC
MSRs. For an access that succeeds, the VMM returns an RDMSR's value in RAX and RDX, and moves RIP past the
instruction. For an MSR that isn't implemented, or an access that the MSR refuses, the VMM injects #GP with
`SetVpRegisters` (pending event 0) and leaves RIP on the instruction, as OpenVMM's hv backend already does.

**Interrupts** flow the other way. When a synthetic timer fires or a VMBus message arrives, `hv1` writes the message
into the guest's message page and requests the SINT's vector from the VMM's APIC. If the VP is running, the VMM
kicks it out first (run cancellation). The vector is injected at the next dispatch. In stage A, where the VMM
emulates the APIC, it goes through the run page's injection field. In stage B, where hv's vLAPIC takes the APIC, it
goes through `AssertInterrupt` ([exits and interrupts](exits-and-interrupts.md)).

## Overlay pages

The hypercall, reference TSC, SynIC, and VP assist pages are written **in place**. The emulator locks the guest's own
RAM page at the address that the guest chose, and writes it through the VMM's mapping of child RAM, as devices
write guest memory. That is how OpenVMM's emulator works on every host without the interface, and it doesn't
preserve the page's previous contents. So this needs no new hypercall, and the frames stay child RAM: frame ownership
and T1/T10 don't change.

Two later options keep that property:
- **Read-only pages.** A guest that expects the hypercall and TSC pages to be read-only can have them protected with
  `ProtectGpaPages`. A write then exits with `GPA_INTERCEPT`, and the VMM drops or reflects it.
- **True overlays.** Hyper-V hides the RAM under an overlay and restores it afterwards. The VMM could do the same,
  with `UnmapGpaPages` for the RAM page and `MapGpaPages` for a page of its own, and the reverse later. The swap
  isn't atomic: a VP that touches the page in between exits with `UNMAPPED_GPA`, and the VMM retries it. Each swap
  also costs a TLB shootdown. The overlay page would be ordinary root RAM that the child maps, so T1/T10 would
  still hold. No guest that hv targets needs this, and OpenVMM's emulator doesn't do it either.

Both options work on single 4 KiB pages. hv never splits a 2 MiB mapping, which hvdrv makes where the VMM's memory is
contiguous: a protect or unmap of one page inside it fails. So for a page inside a large mapping, the VMM first
unmaps the whole 2 MiB and maps it again in 4 KiB pages.

## Hypercall namespaces

hv's dispatch rule decides what a VMCALL is, by its caller. hv treats the root kernel's VMCALL as an hv call, and
always forwards a child's VMCALL exit to the child's VMM, which treats it as a TLFS hypercall. So hv's call codes
may share numbers with TLFS hypercalls without confusion, and the [ABI](../abi.md#calling-convention) says so. The
root's hypervisor leaves name "Nanvix hv", not Hyper-V, so the root kernel never turns on its Hyper-V support and
never issues a TLFS hypercall. When hv takes over some of a child's hypercalls, it decodes them by TLFS code, apart
from the root's calls.

## What stays in hv in step 1

- **Exits:** taking the exits, writing their messages, and taking their completion through the register page.
- **CPUID:** answering the hypervisor leaves from the VMM's table, without an exit.
- **Time:** keeping the partition's TSC offset and reporting the TSC frequency. The VMM derives reference time and
  the TSC page from them, and publishes a new page whenever the offset changes.
- **Interrupts:** injection, windows, and kicks in stage A; the vLAPIC and `AssertInterrupt` in stage B.

**Isolation.** Forwarding gives the VMM nothing it didn't have, since it already controls the child's registers and
RAM. hv keeps no Hyper-V state, so T6 and T7 don't grow.

## Step 2: verified fast paths (sketch)

Each fast path is opted into per partition, during setup, and everything else keeps forwarding (owner decision,
2026-12-03). The opt-in is an addition to ABI v0:
- **Synthetic MSRs.** The ABI's list of the MSRs that hv can handle grows with the synthetic MSRs of each fast path
  that hv implements, but a new child's default MSR policy keeps holding only the architectural ones. So hv never
  handles a synthetic MSR for a VMM that didn't opt in, and hv and the emulator never split the interface's state. A
  VMM that opts in adds them to its child's policy with `SetMsrPolicy`.
- **Hypercalls.** A new hypercall policy names the TLFS hypercalls that hv handles for the child. It's empty by
  default, and hv forwards every other hypercall, as in step 1.
- **State.** The state that a fast path moves into hv joins `GetVpState` and `SetVpState` as new state types, as in
  OpenVMM's backend for the Microsoft hypervisor (`virt_mshv`), so the VMM still saves and restores a VP whole.

Both policies are fixed at finalization. Each fast path must match the forwarded behavior, and the VMM recommends a
fast path's hypercalls to a guest only for a partition where hv handles them.

| Fast path | What hv needs | Depends on |
|---|---|---|
| VP index, and the TSC and APIC frequencies | Read-only values that it already keeps | — |
| Reference counter and reference TSC page | Reference time from the guest's TSC, and one page write per offset change | — |
| APIC EOI, ICR, and TPR MSRs, and the VP assist page's lazy EOI | The vLAPIC | `vlapic-hv` |
| Remote TLB flush hypercalls | Invalidating the targets' translations before the call returns | — |
| IPI hypercalls | IPIs through the vLAPIC | `vlapic-hv` |
| Synthetic timers and the SynIC | Its own timers, SINTs through the vLAPIC, and message-page writes | `vlapic-hv` |

**Verification.** A fast path that writes guest pages writes only the child's own frames, found through its EPT and
the frame table (T1). Its registers stay per VP (T6). Its hypercalls get a child-side model next to the root's (T7).

## Design rationale

- **Forward first,** as the plan says. OpenVMM's emulator already implements the interface for hosts without one,
  and the fast paths then have a reference to match.
- **Complete a child's hypercall through the register page.** It already holds every register that the TLFS
  returns, so no new hypercall is needed.
- **Write overlay pages in place.** OpenVMM's emulator works that way on every host without the interface, so hv
  needs no new memory primitive.
- **Choose the namespace by caller,** so codes that hv and the TLFS share can't be confused.
- **No paravirtual flush or IPI in step 1** (owner decision, 2026-12-03). A flush must invalidate the target VPs'
  cached translations on their CPUs, and the ABI has no call for that alone. A new call would be new ABI for a slow
  path that step 2's fast path replaces, so until then guests use IPIs, as on hardware. If a guest needs the
  hypercalls before hv takes them, the VMM can still emulate a flush conservatively. It stops each target VP with a
  kick, and sets one of its registers, such as its unchanged CR3. hv then invalidates the VP's translations at its
  next dispatch, as it does after any call that sets a VP's registers
  ([world switch](partitions-and-world-switch.md#vmcs-migration)). Each target costs an exit and a call, and the
  flush is total.
- **Opt in per partition, at setup** (owner decision, 2026-12-03). Inferring the opt-in from the VMM's hypervisor
  leaves would tie hv to how the VMM encodes them, and a single on-or-off switch would rule out adding fast paths one
  at a time.

## Open points

- The opt-in's encodings: how the VMM sets the hypercall policy, how discovery announces each fast path, and the new
  state types (`hyperv-enlightenments`, step 2).
- The stage B contract between hv and `virt_hv` ([vLAPIC](vlapic.md#open-points)), which the APIC, IPI, and SynIC
  fast paths build on (`vlapic-hv`).

Related: [exits and interrupts](exits-and-interrupts.md), [OpenVMM](openvmm.md),
[hypercall interface](hypercall-interface.md), [vLAPIC](vlapic.md), [memory](memory.md),
[OpenVMM integration](../openvmm-integration.md) §9, and the [ABI](../abi.md).
