# Hyper-V enlightenments

Plan: §9.4 `hyperv-enlightenments` (M7), with `openvmm-virt-hv` and `vlapic-hv`.

A child that believes it runs on Hyper-V uses the hypervisor's synthetic interface, HV#1 (the TLFS):
- CPUID's hypervisor leaves, from 4000_0000h;
- synthetic MSRs, from 4000_0000h;
- hypercalls through VMCALL, or VMMCALL on AMD's and Hygon's processors, which this page's VMCALL also means;
- pages that the hypervisor fills at addresses the guest chooses: the hypercall page, the reference TSC page, the
  SynIC's message and event-flag pages, and the VP assist page.

hv takes the interface on in two steps (owner decision, 2026-12-03):
1. **Forwarding.** hv implements none of the interface's semantics: it only forwards the exits to the child's VMM,
   where OpenVMM's Hyper-V emulator (`hv1`) provides the interface, as OpenVMM does on hosts whose hypervisor offers
   none. The VMM doesn't recommend the paravirtual remote TLB flush or IPI, so guests flush their TLBs and send IPIs
   as they do on hardware.
2. **Verified fast paths.** hv takes over the hot paths in verified code, the flush and IPI hypercalls among them,
   for each partition whose VMM opts in at setup, and keeps forwarding the rest. The VMM then recommends a fast
   path's hypercalls, as it does the remote flush's where hv has fast path 1.

## Step 1: forwarding

**hv** already forwards everything the emulator needs:
- A child's VMCALL exits to its VMM with a `HYPERCALL_INTERCEPT` message: the registers of the TLFS calling
  convention, and XMM0 to XMM5. It does so at any CPL, and hv doesn't interpret the VMCALL, unless the VMM opts the
  child into the hypercall page ([step 2](#the-opt-in)), with which hv raises #UD itself for the VMCALLs that the
  TLFS refuses.
- A new child's MSR policy holds no synthetic MSR, so every access to one exits with `MSR_INTERCEPT`, unless the VMM
  adds a fast path's MSRs to the policy ([step 2](#step-2-verified-fast-paths)).
- CPUID's hypervisor range is the VMM's. hv answers it from the VP's CPUID table without an exit, and the VMM sets
  the hypervisor-present bit.

**OpenVMM's hv backend** provides the interface through the emulator, for a partition that OpenVMM runs with its
`--hv` option. On the fork's `hv/main`, it offers:
- the hypervisor leaves, with the hypervisor bit set;
- the synthetic MSRs of the hypercall page, the VP index, the reference counter, the TSC and APIC timer
  frequencies, and the invariant-TSC control;
- the SynIC, with direct-mode synthetic timers;
- the hypercalls that VMBus uses, `HvPostMessage` and `HvSignalEvent`;
- the reference TSC page.

Periodic synthetic timers fire at the guest's own period, unless the VMM sets a floor (`stimer_floor_ms`), which
doesn't stop a UEFI child's ticks from nesting on a slow host (#2108). hv pins a commit of `hv/main` that has these
layers, and the root's `openvmm-hv` package builds it.

In this step, its hypervisor leaves don't recommend the hypercalls for remote TLB flushes or for IPIs (owner decision,
2026-12-03). A guest then shoots down its TLBs with IPIs, and sends IPIs through its APIC's ICR, as on hardware, so
the only hypercalls that the VMM serves are VMBus's. Step 2 recommends the remote flush's where hv serves them
([the opt-in](#the-opt-in)). Without `--hv`, children run unenlightened: they get no hypervisor leaves, and the VMM
raises #GP for their synthetic MSR accesses and #UD for their VMCALLs. The hypercall page's state isn't saved or
restored yet.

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

**Synthetic MSRs** take the same path, with `MSR_INTERCEPT`. `hv1` answers them, but for the APIC timer's frequency,
which the VMM's APIC gives in either stage. For an access that succeeds, the VMM returns an RDMSR's value in RAX and
RDX, and moves RIP past the instruction. For an MSR that isn't implemented, or an access that the MSR refuses, the VMM
injects #GP with `SetVpRegisters` (pending event 0) and leaves RIP on the instruction, as OpenVMM's hv backend already
does.

**Interrupts** flow the other way. When a synthetic timer fires or a VMBus message arrives, `hv1` writes the message
into the guest's message page and requests the SINT's vector from the VP's APIC. If the VP is running, the VMM
kicks it out first (run cancellation). The vector is injected at the next dispatch. In stage A, where the VMM
emulates the APIC, it goes through the run page's injection field. In stage B, where hv's vLAPIC takes the APIC, it
goes through `AssertInterrupt` ([exits and interrupts](exits-and-interrupts.md)).

## Overlay pages

The hypercall, reference TSC, SynIC, and VP assist pages are written **in place**. The emulator locks the guest's own
RAM page at the address that the guest chose, and writes it through the VMM's mapping of child RAM, as devices
write guest memory. That is how OpenVMM's emulator works on every host without the interface, and it doesn't
preserve the page's previous contents. So this needs no new hypercall, and the frames stay child RAM: frame ownership
and T1/T10 don't change.

Where hv keeps a page itself, in step 2, it writes the page only into a frame that the child maps with write access,
so it writes only bytes that the child could write itself (an orchestrator decision, 2026-12-06). A write to the
page's MSR that would enable or move it onto a page that the child maps read-only, or not at all, raises #GP, and
`SetVpRegisters` fails with `INVALID_REGISTER_VALUE`. The emulator doesn't check the child's rights, but a guest's
pages are RAM that it maps writable, so the two paths agree for it.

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

hv's dispatch rule decides what a VMCALL is, by its caller. hv treats the root kernel's VMCALL as an hv call, and a
child's as a TLFS hypercall: it forwards the exit to the child's VMM, unless it keeps the child's hypercall page and
the TLFS refuses the call, which then gets #UD from hv ([the opt-in](#the-opt-in)). So hv's call codes
may share numbers with TLFS hypercalls without confusion, and the [ABI](../abi.md#calling-convention) says so. The
root's hypervisor leaves name "Nanvix hv", not Hyper-V, so the root kernel never turns on its Hyper-V support and
never issues a TLFS hypercall. When hv takes over some of a child's hypercalls, it decodes them by TLFS code, apart
from the root's calls.

## What stays in hv in step 1

- **Exits:** taking the exits, writing their messages, and taking their completion through the register page.
- **CPUID:** answering the hypervisor leaves from the VMM's table, without an exit.
- **Time:** keeping the partition's TSC offset and reporting the TSC frequency. The VMM derives reference time from
  them: the guest's TSC, the root's plus the offset, in 100 ns units, which the reference TSC page has the guest
  compute too, so the page stays as it is when the offset changes.
- **Interrupts:** injection, windows, and kicks in stage A; the vLAPIC and `AssertInterrupt` in stage B.

**Isolation.** Forwarding gives the VMM nothing it didn't have, since it already controls the child's registers and
RAM. hv keeps no Hyper-V state, so T6 and T7 don't grow.

## Step 2: verified fast paths

Step 2 is designed, and its first slice, the hypercall page and the remote flush, is specified in hv-abi and hv-spec.
So are the next, the VP index and reference time, and the MTRRs. hv implements the hypercall page, fast path 0, the
remote flush, fast path 1, the VP index, fast path 3, reference time, fast path 4, and the MTRRs, fast path 5, and
not yet the others ([ABI](../abi.md#enlightenment-fast-paths)). OpenVMM opts an HV#1 child into each of fast paths 0,
1, 3, and 4 that discovery reports ([OpenVMM](openvmm.md#the-hyper-v-interface)), fast path 1 only with fast path 0,
which it needs, and every child, with the HV#1 interface or without, into fast path 5 where discovery reports it.
The owner decided on 2026-12-22 to build two more: fast path 6, the APIC's synthetic MSRs and the VP assist page
([below](#the-apics-synthetic-msrs-and-the-vp-assist-page)), and fast path 7, the SynIC and the synthetic timers
([below](#the-synic-and-the-synthetic-timers)). Both are designed, and hv has neither yet.

Each fast path is opted into per partition, during setup, and everything else keeps forwarding (owner decision,
2026-12-03). The opt-in is an addition to ABI v0 ([ABI](../abi.md#enlightenment-fast-paths)):
- **Fast paths' MSRs.** The ABI's list of the MSRs that hv can handle grows with the MSRs of each fast path that hv
  implements, but a new child's default MSR policy keeps holding only v0's, none of which is a fast path's. So hv
  never handles a fast path's MSR for a VMM that didn't opt in, and hv and the emulator never split the interface's
  state. A VMM that opts in adds them to its child's policy with `SetMsrPolicy`.
- **Hypercalls.** A new hypercall policy names the TLFS hypercalls that hv handles for the child. It's empty by
  default, and hv forwards every other hypercall, as in step 1.
- **State.** The state that a fast path moves into hv joins `GetVpState` and `SetVpState` as new state types, as in
  OpenVMM's backend for the Microsoft hypervisor (`virt_mshv`), so the VMM still saves and restores a VP whole.

Both policies are fixed at finalization. Each fast path must match the forwarded behavior, and the VMM recommends a
fast path's hypercalls to a guest only for a partition where hv handles them.

### The opt-in

```mermaid
sequenceDiagram
    participant V as VMM
    participant H as hv
    participant C as Child VP
    V->>H: discovery: the fast paths that hv has
    V->>H: SetMsrPolicy: the default MSRs, the hypercall page's, and the chosen fast paths'
    V->>H: SetHypercallPolicy: the chosen fast paths' TLFS hypercalls
    V->>H: FinalizePartition: both policies fixed
    Note over V: its hypervisor leaves recommend the chosen hypercalls
    C->>H: WRMSR to the hypercall MSR, which enables the page
    H->>H: write the page's code in place
    C->>H: VMCALL that the TLFS allows, with a call code in the policy
    H->>H: run the call, and complete it in the VP's registers
    H->>C: re-enter, with no exit to the VMM
    C->>H: any other VMCALL that the TLFS allows
    H-->>V: HYPERCALL_INTERCEPT, as in step 1
```

- **Fast paths are units.** The ABI defines each fast path: the TLFS hypercalls and MSRs that it takes over, and
  what it needs: another fast path, or the vLAPIC. Discovery reports the fast paths that hv has, so a VMM
  opts into those alone, and a newer VMM still runs on an older hv. A policy holds all of a fast path's calls or
  MSRs, or none of them, so hv and the emulator never share a fast path's state, and hv refuses a fast path that it
  doesn't have, or whose needs the partition doesn't meet.
- **The hypercall page comes first.** With it, hv handles the guest OS ID and hypercall MSRs for the partition, and
  writes the page's code in place when the guest enables it, as the emulator does in step 1. hv then applies the
  TLFS's rules to every VMCALL of the child: outside protected mode, above CPL 0, or while the page is disabled, a
  VMCALL raises #UD, and the VMM sees only the calls that the TLFS allows. Every fast path with hypercalls needs it,
  since hv can't apply those rules without the page's state, and a guest gets the same #UD whoever would serve the
  call. OpenVMM opts an HV#1 child into the page when discovery reports bit 0; the page alone opts it into no
  hypercalls, and the remote flush, with bit 1, into the flush's four. For a forwarded call it checks the emulator's
  enable bit only if the emulator owns the page.
- **What hv handles.** hv runs a child's VMCALL itself when the TLFS allows it and its call code is in the
  partition's hypercall policy. It takes the call in either TLFS form, 64-bit or 32-bit, checks its control word and
  inputs as OpenVMM's hypercall dispatcher does, so the two paths agree, and completes it as the VMM would: the
  status and any outputs in the VP's registers, and RIP past the VMCALL, as the processor completes an instruction,
  with RFLAGS.RF clear and, under RFLAGS.TF, a single-step trap pending. Every other allowed VMCALL still exits to
  the VMM, as in step 1. A processor set names VPs by their VP index in hv, which the VMM reports as their TLFS VP
  index too.
- **State, and saving it.** The state that a fast path moves into hv stays readable and writable while its VP is
  idle, so the VMM still saves and restores a child whole: new `GetVpState` and `SetVpState` types hold the state
  that isn't a register, such as the synthetic timers' state in the TLFS layout; the values that the TLFS names as
  registers, such as the SINTs or the hypercall MSR, take `GetVpRegisters` and `SetVpRegisters` under those names,
  the partition-wide ones through any of the partition's VPs, as in the TLFS. That's how `virt_mshv` reaches the
  same state in the Microsoft hypervisor. For the fast paths that it takes, OpenVMM installs the MSR policy during
  setup, then saves or restores hv's partition-wide registers through the stopped BSP: the guest OS ID and
  hypercall MSRs together with the hypercall page, and the reference TSC page's MSR with reference time. The flush,
  IPI, and VP index fast paths keep no state.

### Remote TLB flushes

A flush hypercall names an address space, or all of them, and a set of VPs: when the call returns, none of those VPs
may use a translation of it that it cached before the call. The TLFS lets a hypervisor flush more than a call asks,
and hv does: it drops a target's translations under its VPID whole
([world switch](partitions-and-world-switch.md#vmcs-migration)), whatever the address space, the list of ranges, or
the global bit. hv already invalidates a VP's VPID on a CPU before a dispatch unless the VP last ran on that CPU and
its translations haven't gone stale since, so a flush only has to make its targets' translations stale:

```mermaid
sequenceDiagram
    autonumber
    participant C as The caller's CPU
    participant R as CPUs running targets
    participant I as Other CPUs
    Note over C: mark each target's translations stale
    C->>R: kick
    Note over R: leave the child
    R-->>C: ack
    Note over C: if the caller is a target, invalidate its translations
    Note over C: complete the call, and re-enter the caller
    Note over R,I: a marked target's next entry, on any CPU, invalidates first
```

- A dispatch publishes which CPU runs a VP before it checks the VP's mark, and a flush marks before it looks for the
  targets' CPUs, as in the unmap protocol ([memory](memory.md#unmap-and-tlb-shootdown)). So either the flush kicks a
  target's CPU, or the target sees the mark and invalidates before it enters.
- The marks are bits in the partition's entry of the VP directory, one per VP index, beside the VPs' slots; a new
  partition starts with none. A dispatch that runs the VP reads and clears its mark in one atomic step, then
  invalidates if it was set, both before the entry, so a mark that a later flush sets stays for the next one. A stage
  B VP whose dispatch returns halted, without an entry, keeps its mark. hv-vp has the marks, the dispatch's check, and
  the kick (`Directory::flush`).
- The wait is bounded: the kick brings the target's CPU back to hv, which finds the mark before it plans another entry
  and ends the dispatch as `interrupted`, so that the target's VMM thread dispatches it again. A CPU that waits keeps
  acknowledging other CPUs' kicks, as in an unmap.
  The flush waits only until each kicked target has left the run that it was in, or a take cleared its mark: the
  target may enter again at once, since its mark makes it invalidate first. The kick is the one that the IPIs use
  ([vLAPIC](vlapic.md#ipis-and-kicks)), and the flush kicks and waits for one target at a time, as an unmap does for
  one CPU at a time. `Directory::flush` returns why each wait ended, as its last reads saw it; that each end is
  hv-spec's `flushed` for its target is argued, not proved
  ([composition](../composition.md#transitions-and-the-abstraction)).
- Two VPs that flush each other both wait in hv, and neither leaves its run. So a flush sets the caller's flushing
  bit, beside the marks, before it marks, and stops waiting for a target whose bit is set, as hv-spec's `flushed`
  passes over a target whose own flush is in progress. A flush ends by clearing the caller's bit, then taking its
  mark, so a flush that saw the bit set had marked the target before that take, and the target invalidates before it
  resumes.
- hv decodes a call as hv-spec's `abi::child::call` has it (`child::call::flush`): its code and control word first,
  then where its input is, then its flags and targets, failing as [the ABI](../abi.md#enlightenment-fast-paths) lists. An
  `Ex` form's sparse VP set is checked whole, its format and its bank count against the variable header, and then
  read bank by bank; its banks from 4 up name VP indexes from 256 up, where no VP can be, so the decoder keeps only
  the first four.
- The run serves a VMCALL whose code the partition's hypercall policy lists (`child::fast`), as hv-spec's
  `Exit::FastCall` has it: it reads the input page, decodes the call, marks and kicks its targets, with every VP for
  `HV_FLUSH_ALL_PROCESSORS`, ends the flush, returns from the call past the VMCALL, and invalidates the caller's own
  translations if its mark was set, all before the VP runs again. hv's `Host` reads the XMM registers by an XSAVEC
  of SSE's component, and the input page through the child's nested tables under `shootdown::withheld`, as the
  spurious-fault check walks them, only where they map it readable, write-back, to the root's RAM.
- SetHypercallPolicy keeps the flush's four codes, all or none, in the partition table (`Child::flush`), and the VP
  directory publishes them to the VPs' dispatches (`Vps::set_hypercall_policy`), which read them without the
  table's lock: the policy changes only in setup, before any VP runs. Discovery reports fast path 1.
- OpenVMM opts an HV#1 child into it, with the hypercall page, where discovery reports both: its hypercall policy
  holds the four codes, and leaf 4000_0004h recommends the flush hypercalls (EAX bit 2), without which Linux flushes
  with IPIs, and the `Ex` forms' VP sets (bit 11), without which it does so for VPs from 64 up. Elsewhere it
  recommends neither. `child-linux-hv1` checks that the kernel takes the hypercalls.
- It needs no vLAPIC, so this fast path comes first, with the hypercall page.

### IPIs

The synthetic cluster IPI hypercalls send a fixed interrupt, with a vector from 16 to 255, to a set of VPs in one
call, instead of one ICR write per destination. hv takes them only for a partition whose APICs it keeps (stage B):
each target's vLAPIC accepts the interrupt as from an x2APIC ICR write in physical destination mode, and hv kicks or
wakes the target as for the vLAPIC's own IPIs ([vLAPIC](vlapic.md)). The set names only the partition's own VPs, so
T5 holds as for ICR writes. In stage A, the APIC is the VMM's, so hv has nothing to deliver into.

### The VP index and reference time

Two fast paths take the synthetic MSRs that a guest reads for its identity and its clock. They have no hypercalls, so
they need no hypercall page ([ABI](../abi.md#enlightenment-fast-paths)):
- **The VP index (fast path 3):** `VP_INDEX` reads the index of the VP that runs, and `TSC_FREQUENCY` the frequency
  that hv calibrated at boot and reports in its discovery leaves. Neither keeps state, and a write raises #GP.
- **Reference time (fast path 4):** the reference counter, `TIME_REF_COUNT`, and the reference TSC page. Reference
  time follows the guest's TSC, the host's plus the partition's offset, in 100 ns units, as OpenVMM's emulator
  computes it in step 1 (decided 2026-12-06), so the two paths agree. The page publishes the scale from TSC ticks to
  those units, with an offset of 0, so a guest that reads the page computes the counter's value from its own TSC,
  without an exit. hv keeps the page's MSR for the partition, and writes the page in place when the guest enables it
  or moves it, as it writes the hypercall page: only into a frame that the child maps writable, under the lock that
  serializes the partition's mapping calls.

```mermaid
sequenceDiagram
    participant C as Child VP
    participant H as hv
    C->>H: WRMSR to REFERENCE_TSC, which enables the page at a guest page
    H->>H: under the lock, find the frame that the child maps there writable
    H->>H: write sequence 0, then the scale, an offset of 0, and zeros, then the next sequence
    H->>C: re-enter, with no exit to the VMM
    Note over C: reference time from the page and its TSC: (TSC x scale) >> 64, plus 0
    C->>H: RDMSR of TIME_REF_COUNT
    H->>H: the host's TSC, plus the offset, scaled
    H->>C: re-enter, with the same reference time
```

- **What hv writes into the pages is proved.** Verified code builds each page and stores it word by word through one
  trusted 8-byte store, whose contract logs each store in ghost evidence that the writer passes in and returns. Review
  checks the rest: each writer makes its stores through one such evidence only, and nothing else writes the page
  meanwhile, since the model has no history of the root's memory. hv-spec names the stores: for the hypercall page,
  the code with the CPU's hypercall instruction, then INT3s to the page's end; for the reference TSC page, the invalid
  sequence first, then the scale, an offset of 0 and zeros, and the new sequence last. hv-spec also proves the page
  that those stores leave, whatever the frame held before. The model's state doesn't hold the pages, since the guest
  may overwrite them.
- **The offset moves the guest's TSC, not the page.** When the VMM changes the TSC offset, the guest's TSC jumps, and
  reference time with it, on the page and in the counter alike, so hv never rewrites the page while it stays
  enabled. hv-spec proves that the counter agrees with the page's formula, and that the counter is monotone in the
  guest's TSC: it never goes backward while the offset stays the same, except when the guest's TSC wraps at 2^64,
  and only as far as the guest's TSC itself doesn't go backward. The model takes the host's TSC as an input at each
  read, so it needs no assumption about the hardware's TSC.
- **A fast enough TSC.** The scale fits in 64 bits only for a TSC faster than 10 MHz, so hv has fast path 4 only on
  such a platform. Processors with hardware virtualization run their TSCs far faster, but hv checks rather than
  assumes it, and fails closed: elsewhere, discovery doesn't report the fast path, and the VMM keeps reference time.
- **One clock and one VP index with the VMM.** OpenVMM's emulator keeps the synthetic timers, whose due times are
  reference times, and computes reference time from the same TSC, offset, and frequency by the same formula, so a
  timer that a guest arms from hv's page or counter falls due on the VMM's clock. The VMM creates each of hv's VPs
  at its own VP index, which is what hv answers for `VP_INDEX`, and what the VMM's SynIC and VMBus name the VP by.
- **Saving it.** The page's MSR is the partition's state, which a register saves and restores, and a restore that
  enables the page writes it again. Neither the VP index nor reference time is state: the VMM knows its VPs' indexes,
  and derives reference time from the TSC offset. So OpenVMM saves the MSR through the stopped BSP, and restores
  reference time by restoring each VP's TSC, which sets the offset.

### The MTRRs

A UEFI child's firmware reads `IA32_MTRRCAP`, `SYSCFG`, `IA32_MTRR_DEF_TYPE`, and the variable MTRRs in sweeps of 21
reads, two to a tick in #2372's count. In DXE, most of its timer ticks have at least one such read before the next,
though a tick can have none ([performance](../perf.md#results)). Without fast path 5, each read exits to the VMM,
which answers 17 of a sweep's 21 from hv's registers through `GetVpRegisters`, and `IA32_MTRRCAP` and `SYSCFG`
itself. Under nested virtualization a tick can then outlast its period, and the next one nests in the firmware's
handler (#2108). Fast path 5 takes these MSRs into hv ([ABI](../abi.md#the-mtrrs)):
- **No new state.** hv keeps each VP's MTRRs already, as registers of their TLFS names, with the write rule of
  hv-spec's `registers::mtrr_valid`, which `SetVpRegisters` applies. hv answers a guest's RDMSR from those registers,
  in verified code, and takes its WRMSR by the same rule, so the guest's view and the VMM's are one set of registers,
  and OpenVMM keeps saving and restoring them as it does.
- **The same answers as the VMM's.** `IA32_MTRRCAP` reads 508h, and `SYSCFG` 0 where the processors have it, as
  OpenVMM's backend answers them; every other access raises #GP, as it does there. A guest sees only the speed.
- **No effect on memory types.** hv's nested tables never take a child's MTRRs into account: a child's pages stay
  write-back, with its PAT, or with IPAT where the processor doesn't self-snoop
  ([memory](memory.md)), since an uncached alias of the root's write-back RAM wouldn't stay coherent. The processor
  ignores a guest's MTRRs under EPT and NPT too, so the registers are the guest's view alone.
- **Every child.** The MTRRs aren't the HV#1 interface's: any child's firmware or kernel reads them. So OpenVMM opts
  every child into fast path 5 where discovery reports it, with the interface or without, and its MSR policy's
  default leaves out every fast path's MSRs, so that an hv without fast path 5 still takes the policy
  ([OpenVMM](openvmm.md#the-hyper-v-interface)).
- **What it saves.** On the AMD development host, nested under WHPX, the firmware's exits to the VMM fall by about
  84%, and it hands off to Linux in about half the time. Its ticks still nest, since its handler turns interrupts
  back on before it returns (#2108), and on the KVM lane's Intel runners, where each read still costs an exit that
  hv completes, the child still fails in DXE ([performance](../perf.md#results)).

### The APIC's synthetic MSRs and the VP assist page

This is fast path 6, for a stage B partition (#2405). The owner decided on 2026-12-22 to build it, once the current
proof work on T6 and T7 is done. Its ABI additions are provisional: he ratifies them once the Linux and Azure Linux
children pass with it on Intel and AMD. The text below takes each [design question](#design-questions)'s
recommendation. So did he, but for question 8, where he took (c). The text doesn't show that yet, nor the corrections
that the design's review asked for, which the first PR brings (#2405).

A guest that CPUID lets use the TLFS's APIC MSRs (leaf 4000_0003h EAX bit 4), and recommends them to (leaf
4000_0004h EAX bit 3), reaches its APIC through synthetic MSRs, and skips most of its EOIs through the VP assist page:
- **`EOI` (4000_0070h), `ICR` (4000_0071h), and `TPR` (4000_0072h)** stand for the APIC's registers of those names,
  in xAPIC mode and in x2APIC mode. Linux uses all three in xAPIC mode, where each replaces an access to the APIC
  page, and only `EOI` in x2APIC mode.
- **`APIC_FREQUENCY` (4000_0023h)** reads the APIC timer's frequency.
- **`VP_ASSIST_PAGE` (4000_0073h)** enables a guest page per VP. Its first DWORD, `apic_assist`, carries **lazy
  EOI**: before an entry, the hypervisor sets its bit 0 where the guest's next EOI is unambiguous. The guest's EOI
  clears the bit with an atomic exchange and skips its MSR write if the bit was set. At the next exit, the hypervisor
  sends the EOI that the guest skipped. Linux writes the MSR on every VP, whatever CPUID offers, and uses lazy EOI
  wherever it has the page and CPUID recommends the APIC MSRs.

In stage B, nothing serves these MSRs today. The vLAPIC is hv's, so the VMM's APIC can't answer them, and the VMM
recommends none of them ([vLAPIC](vlapic.md#the-contract-with-the-vmm)). So every EOI of a stage B child exits
to hv, which serves it in the run. Lazy EOI removes that exit for edge-triggered interrupts, which are most of them:
the timer's, the IPIs, and MSIs. That is the fast path's gain, and a last PR measures it, as
[performance](../perf.md#results) records fast path 5's.

#### What hv-abi gets

| Bit | Fast path | TLFS hypercalls | MSRs | Needs |
|---|---|---|---|---|
| 6 | APIC MSRs and VP assist page | None | `4000_0070h` to `4000_0073h`: `HV_X64_MSR_EOI`, `HV_X64_MSR_ICR`, `HV_X64_MSR_TPR`, and `HV_X64_MSR_VP_ASSIST_PAGE` | hv's APIC (stage B) |

- **The next bit.** `FAST_PATHS` holds bits 0 to 5, and the list only grows at its end, so this fast path takes bit
  6. If the SynIC's fast path (#2406) defines its bit first, this one takes the next.
- **No hypercall page.** The fast path has no hypercalls, like fast paths 3, 4, and 5.
- **Stage B only.** The MSRs act on hv's vLAPIC, so `SetMsrPolicy` refuses them in a partition without stage B, as
  it refuses fast path 2's.
- **The MSR policy's word.** `HANDLEABLE_MSRS` grows from 53 MSRs to 57. hv-vp keeps a partition's MSR policy as a
  `u64` with one bit per handleable MSR, so 7 bits stay free. The SynIC's fast path (#2406) adds about 29 MSRs, so
  it widens the word whichever of the two lands first.
- **State.** `HvRegisterVpAssistPage` (0009_0013h) holds each VP's `VP_ASSIST_PAGE`, and is zero when the VP is
  created. `GetVpRegisters` and `SetVpRegisters` reach it while the VP is idle, for a child whose MSR policy holds
  fast path 6's MSRs. Elsewhere they fail with `UNKNOWN_REGISTER_NAME`, as for the hypercall page's registers. A
  set applies the guest's WRMSR checks and fails with `INVALID_REGISTER_VALUE` where the WRMSR would raise #GP.
- **No other state.** hv arms lazy EOI at an entry and settles it at the next exit, within one dispatch. So an idle VP
  never has lazy EOI armed, and the register saves the fast path whole.
- **Discovery.** Leaf 4000_0006h reports bit 6 last, once hv serves the whole fast path.

#### What hv answers

hv answers as the TLFS describes the MSRs, and as OpenVMM's APIC (`virt_support_apic`) serves them on OpenVMM's other
backends, except where a design question says otherwise:
- **While the vLAPIC is disabled** (IA32_APIC_BASE's EN flag clear), `EOI` and `ICR` raise #GP, as in OpenVMM.
  `TPR` doesn't: OpenVMM serves it through CR8, and hv's vLAPIC serves CR8 in either state, so `TPR` does too.
- **`EOI`.** A read raises #GP. A write is the vLAPIC's EOI, as a write to its EOI register. It ignores the value
  ([question 5](#design-questions)), and broadcasts the EOI of a level-triggered vector, which ends the run with
  `X64_APIC_EOI`, as [stage B](vlapic.md#the-contract-with-the-vmm) does.
- **`ICR`.** A read gives the 64-bit ICR: the x2APIC ICR, or in xAPIC mode, the high DWORD over the low. A write
  masks the reserved bits ([question 2](#design-questions)) and sends the IPI as an ICR write in the vLAPIC's mode:
  the x2APIC ICR, or the xAPIC ICR's high DWORD, then its low. The IPI takes the vLAPIC's own path, so it reaches only
  the partition's VPs (T5).
- **`TPR`.** A read gives the vLAPIC's TPR, all 8 bits ([question 3](#design-questions)). A write above FFh raises
  #GP, and any other write sets the TPR, as a CR8 write does, but at all 8 bits.
- **`VP_ASSIST_PAGE`.** A read gives the register. A write raises #GP if it sets a reserved bit, 11:1. It also raises
  #GP if it enables the page (bit 0) at a guest page (bits 63:12) that the child doesn't map writable, as for the
  hypercall and reference TSC pages ([overlay pages](#overlay-pages)). Otherwise the write sets the register. If it
  enables or moves the page, hv first stores 0 to `apic_assist` ([question 7](#design-questions)), so a stale bit
  in the frame can't make the guest skip an EOI that hv never armed.
- **`APIC_FREQUENCY`** stays with the VMM ([question 4](#design-questions)).
- **Both modes,** xAPIC and x2APIC ([question 1](#design-questions)), through the vLAPIC's registers in its mode.

#### Lazy EOI

```mermaid
sequenceDiagram
    participant C as Child VP
    participant H as hv
    Note over H: before an entry, the vLAPIC's next EOI is unambiguous, and of an edge-triggered vector
    H->>H: walk the child's tables to the assist page, store bit 0 of apic_assist
    H->>C: enter, injecting the vector or with it in service
    Note over C: the handler's EOI exchanges apic_assist with 0, finds bit 0 set, and skips the WRMSR
    C->>H: the next exit, for any reason
    H->>H: read apic_assist in the frame that the arm found
    alt the guest cleared bit 0
        H->>H: the vLAPIC's EOI, as an EOI write
    else bit 0 is still set
        H->>H: store 0, without an EOI
    end
    Note over H: then the exit's own handling
```

- **When hv arms.** hv uses OpenVMM's rule (`is_lazy_eoi_pending`), so its EOI ends the vector that the guest's
  handler ends. The page must be enabled, and one of two cases must hold. Either the vector that this entry injects
  is the IRR's only vector and the ISR is empty, or the IRR is empty and the EOI would end the ISR's highest vector.
  That vector's TMR bit must be clear, so its EOI broadcasts nothing.
- **When hv settles.** hv settles at every exit of a run that it armed. It does so after a displaced delivery goes
  back to the IRR, before anything else reads or writes the vLAPIC, and before the CPU acks a shootdown's kick. A
  dispatch never returns to the root with lazy EOI armed.
- **The EOI is the vLAPIC's, without a broadcast** ([question 13](#design-questions)). If the guest cleared the
  bit, hv ends the armed vector as the vLAPIC's EOI does. A level-triggered interrupt that the VMM asserts during the
  run can set that vector's TMR bit (hv-vlapic's `receive`), but hv still sends no broadcast. The guest can't read
  its vLAPIC without an exit, so its EOI may be taken as coming before that assertion. The level-triggered
  interrupt's own EOI broadcasts later. A guest that clears the bit without taking the interrupt gets what a stray
  EOI write gets, and no more.
- **Reaching the page** ([question 8](#design-questions)). The arm walks the child's nested tables under
  `shootdown::withheld`, as the flush reads its input page (`read_input`), once the entry has published the
  partition. The walk takes the page only where the tables map it writable, write-back, to the root's RAM. Where it
  finds no such page, hv doesn't arm. The settle reads and clears `apic_assist` in the frame that the arm found,
  without a second walk. An unmap or a rights change during the run, such as a VMM's write protection for dirty-page
  tracking, can hide the page from a second walk after the guest skipped its WRMSR, and losing that EOI would leave
  the vector in service. The arm's frame stays usable: an unmap hands a frame back to the root, and the root unpins
  it, only once every CPU that publishes the partition has acked. This CPU acks only after it settles, so the settle
  is ordered before the change, as the guest's own accesses through translations that it still caches are. If a
  kick comes between the arm and the entry, hv settles before it acks, with the bit still set, and arms again with
  a new walk.

#### The model

hv-spec gets the fast path as it got fast paths 3 to 5 ([verification](verification.md)):
- **Its MSRs.** `fast_path::msrs(6)` is an opaque `apic_msrs()`, as `mtrr_msrs()` is for fast path 5, so the
  queries of T6's lemmas over a run's exits don't grow.
- **The three APIC MSRs.** They join `Exit::Apic` as a new `ApicAccess` case, a synthetic MSR's read or write, which
  hv serves only where the partition's MSR policy holds fast path 6's MSRs. `apic_allows` gives `EOI`'s and
  `ICR`'s result as the result of the vLAPIC access that they stand for, through hv-hwspec's `read_allows` and
  `write_allows` with their x2APIC flag. It gives `TPR`'s as its `Cr8Read` and `Cr8Write` cases do, in either state
  of the vLAPIC, but at all 8 bits:
  - `EOI`: the EOI register's write of 0;
  - `ICR`: the x2APIC ICR's write, or the xAPIC ICR's high write, then its low;
  - `TPR`: the TPR's read, or its write of up to FFh.

  T5's and T7's proofs over `Exit::Apic` then cover these MSRs.
- **The assist page's MSR.** The VP's registers gain `VP_ASSIST_PAGE`. Its read is `msr_read`, and its write is
  `msr_written` or `msr_refused`. The enable's check is `assist_page_mapped`, as `tsc_page_mapped` is for the
  reference TSC page. hv-spec names the 4-byte store to `apic_assist`, as it names the hypercall and TSC pages'
  stores, and the model's state doesn't hold the page.
- **Lazy EOI.** It is two steps of the run ([question 9](#design-questions)):
  - an `arm` at an entry, which `lazy_eoi_allowed` permits by the rule above;
  - a `settle` at the next exit, or at a kick before the entry, which carries the bit that hv read in the arm's
    frame. The bit is an input, as the host's TSC is at a reference-time read, so the model assumes nothing about
    guest memory. A `settle` that finds the bit cleared ends the vector that the arm recorded, as `apic_allows`'s EOI
    write does, but without a broadcast.

  The VP's model state gains an armed flag and the armed vector, which an idle VP never has set.
- **The register.** `HvRegisterVpAssistPage` joins the register calls' model, with the enable's check.

#### What hv proves

- **T1 and T10.** hv reads and writes the assist page only through the child's own nested mappings, writable and
  write-back, to the root's RAM. So it reaches only frames that the child owns or shares with the root. That holds for
  the enable's check and for each arm's walk. The settle stores to the arm's frame, which the shootdown protocol
  keeps the child's until this CPU acks. A trusted 4-byte store logs each store in ghost evidence, as the pages'
  8-byte store does.
- **T5.** The synthetic ICR sends through the vLAPIC's ICR path, so its targets are the partition's VPs. Lazy EOI
  acts only on the VP's own vLAPIC.
- **T6.** The register stays with its VP, and the armed flag never outlives a dispatch. hv's choices depend on the
  VP's view and on the page's bit, which is the child's own memory.
- **T7.** Each MSR's answer, the register calls, and lazy EOI's arm and settle refine hv-spec. `SetMsrPolicy` takes
  fast path 6's MSRs all or none, and only in stage B.
- **At rlimit 10.** hv-vp proves the run's code against these steps.

#### The PRs

As for fast path 5 (#2457):
1. This design.
2. **The ABI.** hv-abi gets bit 6, its four MSRs, `needs_apic`, and the register name, with their hv-abi-verus
   mirrors. hv-spec gets `apic_msrs()` and `SetMsrPolicy`'s check, and `docs/abi.md` gets the table's row and the
   register. Discovery's bit stays clear.
3. **The model.** The synthetic `ApicAccess`, the assist page's MSR and register, lazy EOI's steps, and their T6
   and T7 lemmas.
4. **The three APIC MSRs in the run,** proved against the model, switched off.
5. **The assist page's MSR and register,** with the enable's check, the 4-byte store's evidence, and the register
   calls.
6. **Lazy EOI's arm and settle.**
7. **On.** Discovery reports bit 6 ([question 12](#design-questions)).
8. **Tests** ([question 10](#design-questions)): a root-payloads case whose child takes the fast path, as fast path
   5's `child_mtrr` case does. It also unmaps the assist page while lazy EOI is armed, and asserts a level-triggered
   interrupt of the armed vector during a run.
9. **The fork's opt-in.** OpenVMM opts a stage B HV#1 child into fast path 6 where discovery reports it. Its leaves
   then offer and recommend the APIC MSRs, and it saves and restores `HvRegisterVpAssistPage` per VP rather than
   `hv1`'s copy. This pins the fork in hv. `child-linux-hv1` in stage B then checks that Linux logs its enlightened
   APIC, and that the EOI exits fall; until the fork opts in, Linux sees no APIC MSRs.
10. **Performance,** recorded as [performance](../perf.md#results) records fast path 5's.

The xAPIC page (#2066) is independent. hv serves the page's aligned 4-byte MOVs, and this fast path serves the MSRs.
A stage B guest that stays in xAPIC mode and has these MSRs needs both. `child-azurelinux-xapic`'s child will be one
once OpenVMM opts it in: it stays in xAPIC mode, and has the HV#1 interface (#2918). `child-linux`'s child stays in
xAPIC mode too (#2688), but has no HV#1 interface, so it gets none of the MSRs.

#### Design questions

Each question lists options, with a recommendation. On 2026-12-22 the owner took the recommendations, but for
question 8, where he took (c) (#2405).
1. **xAPIC mode.** (a) Serve the MSRs in both modes from the start, through the vLAPIC's xAPIC registers
   (`xapic_read`, `xapic_write`), which need nothing from #2066. (b) Serve them in x2APIC mode only, with #GP in
   xAPIC mode, and widen after #2066. *Recommended: (a).* The TLFS and OpenVMM define the MSRs in both modes, and
   hv-hwspec already models xAPIC-mode registers and IPIs. Widening later would change the behavior of a bit that the
   ABI has already fixed.
2. **`ICR`'s reserved bits.** (a) Mask them, as OpenVMM does. (b) Raise #GP, as hv's x2APIC ICR does
   (`wrmsr_faults`). *Recommended: (a),* the reference that guests are written against.
3. **`TPR`'s read.** (a) The vLAPIC's TPR, all 8 bits, as hv's x2APIC TPR reads it. (b) Its class shifted left by 4,
   as OpenVMM's MSR reads it, from CR8. *Recommended: (a).* The TLFS makes the MSR the TPR, and the vLAPIC keeps
   the sub-class ([vLAPIC](vlapic.md)), so the two views agree.
4. **`APIC_FREQUENCY`.** (a) Leave it to the VMM, outside fast path 6, as fast path 3 took `TSC_FREQUENCY` but not
   this MSR. (b) Answer OpenVMM's 200 MHz. (c) Answer a frequency that the VMM sets per partition, as it sets
   `APIC_FREQUENCY` for the timer's one-shot and periodic modes ([vLAPIC](vlapic.md#the-timer)). *Recommended: (a).* A
   guest reads it once per VP, so hv gains nothing, and its value belongs to the timer modes' design, which (c) can then
   join. The issue lists the MSR, so this is the owner's call.
5. **`EOI`'s value.** (a) Ignore it, as OpenVMM does. (b) Raise #GP for any value but 0, as the x2APIC EOI
   register does. *Recommended: (a).*
6. **The register's home.** (a) A VP register, `HvRegisterVpAssistPage`, as `virt_mshv` reaches it in the
   Microsoft hypervisor. (b) A new `GetVpState` type. *Recommended: (a).* The TLFS names it a register, as it does
   the hypercall page's MSRs and the reference TSC page's.
7. **What an enable writes.** (a) 0 to `apic_assist` only. (b) Zeros over the whole page, as `hv1`'s first enable
   leaves it. (c) Nothing. *Recommended: (a).* A stale bit would cost an EOI, and the page's other fields belong to
   features that hv doesn't offer. Linux zeroes the page itself.
8. **Reaching the page at each run.** (a) Walk the child's tables under `shootdown::withheld` at the arm, as the
   flush reads its input, and settle in the arm's frame before the CPU acks a shootdown's kick. (b) Walk again at
   the settle, and take an unreachable page as a lost EOI, which leaves the vector in service if the guest had
   cleared the bit. (c) Walk again at the settle, and take an unreachable page as an EOI, which ends a vector early
   if the guest hadn't. (d) Keep the frame from the enable, and drop it in the unmap protocol. *Recommended: (a).* It
   needs no partition-wide lock, never loses or invents an EOI, and reuses a proved walk. It does order the ack
   after the settle, which the shootdown's proofs must then carry.
9. **Lazy EOI's model.** (a) Two steps of the run, `arm` and `settle`, with an armed flag in the VP's model state.
   (b) Folded into every exit step's effect. *Recommended: (a).* It leaves the existing exits' lemmas, and their
   rlimit margins, alone.
10. **The reference for the tests.** In stage B, no forwarded path serves these MSRs, and root-payloads run as hv's
    root, so a stage A child's MSR exits reach the payload, not OpenVMM. (a) A root-payloads case whose expected
    answers come from OpenVMM's semantics (`virt_support_apic` and its unit tests), as fast path 5's `child_mtrr`
    case does. (b) Also a new guest payload under OpenVMM, run in stage A and in stage B, comparing the two.
    *Recommended: (a),* with `child-linux-hv1` after the fork's opt-in as the check through OpenVMM. (b) needs the
    fork's `virt_hv` to route `EOI`, `ICR`, and `TPR` to its APIC first: today it routes only `APIC_FREQUENCY` there,
    and the other three fall to `hv1`, which doesn't serve them, so stage A would compare a fault with the fast path.
    It also needs a flat payload that OpenVMM hosts, which hv's tests don't have: OpenVMM hosts only the Linux
    children, and `child-payload` runs through hv-testvmm.
11. **One bit or two.** (a) The MSRs and lazy EOI form one fast path, turned on once lazy EOI is in. (b) Lazy EOI
    gets a later bit of its own. *Recommended: (a).* In x2APIC mode, Linux uses only the synthetic `EOI`, which costs
    hv the same exit as the x2APIC EOI register, so the MSRs alone gain a stage B Linux child nothing. And one CPUID
    recommendation turns on both, so a VMM couldn't recommend one part without the other.
12. **Where discovery's bit goes.** (a) As for fast path 5: on, then the tests and the fork's opt-in, since
    `SetMsrPolicy` refuses a fast path that discovery doesn't report. (b) Last, as #2405 lists it, with the tests
    and the opt-in first, behind a switch for tests only. *Recommended: (a),* which needs no new switch.
13. **A level-triggered assertion during an armed run.** The VMM can assert a level-triggered interrupt of the
    armed vector during the run, which sets its TMR bit. (a) The settle's EOI ends the vector without a broadcast,
    taking the guest's EOI as coming before the assertion; the level-triggered interrupt's own EOI broadcasts later.
    (b) The settle broadcasts as the vLAPIC's EOI would then, and reports `X64_APIC_EOI` before the next entry,
    which needs a pending broadcast saved with the VP. *Recommended: (a).* The guest can't observe the order without
    an exit, and (a) adds no VP state.

### The SynIC and the synthetic timers

This is fast path 7, for a stage B partition (#2406). The owner decided on 2026-12-22 to build it on the same terms,
before or after #2405's fast path 6 above, and its ABI additions are provisional as that one's are. The text below
takes each [design question](#the-synics-design-questions)'s recommendation. So did he, but for questions 6 and 7,
whose answers are given there. The text doesn't show those yet, nor the corrections that the design's review asked
for, which the first PR brings (#2406). For example, as the text has it, a SINT that the guest masks can keep its VP
from ever running. Where a question depends on one of fast path 6's, it says so.

The SynIC is the TLFS's per-VP synthetic interrupt controller. It has 16 synthetic interrupt sources (SINTs), each
with a vector, and two guest pages per VP. The message page holds one 256-byte message slot per SINT, and the event
flags page holds 2048 flags per SINT. Each VP also has four synthetic timers, whose due times are reference times.
A due timer posts a timer-expired message to its SINT's slot, or, in direct mode, raises its own vector. VMBus runs
on the SynIC: the host posts its messages into the guest's slots and signals its events through the flags.

In stage B today, `hv1`, OpenVMM's emulator, keeps the SynIC and the timers in the VMM. hv forwards every one of
their MSRs, and `hv1` writes the pages itself and raises each vector through `AssertInterrupt`, without auto-EOI
([vLAPIC](vlapic.md#the-contract-with-the-vmm)). So each timer tick costs the VMM's own expiry and
`AssertInterrupt`, plus exits that depend on the timer's mode: a one-shot timer's re-arm writes its count, which a
periodic one doesn't, and a message whose slot was full makes the guest write `EOM`, which neither direct mode nor a
free slot needs. Linux uses one-shot timers, in direct mode where the VMM offers it, as its clockevent device under
the HV#1 interface, and the UEFI firmware ticks on them too ([performance](../perf.md#results)). This fast path
moves the SynIC and the timers into hv, so those accesses and the timers' expiry stay in hv.

#### What hv-abi gets

| Bit | Fast path | TLFS hypercalls | MSRs | Needs |
|---|---|---|---|---|
| 7 | SynIC and synthetic timers | None | `4000_0080h` to `4000_0084h` (`SCONTROL`, `SVERSION`, `SIEFP`, `SIMP`, `EOM`), `4000_0090h` to `4000_009Fh` (`SINT0` to `SINT15`), and `4000_00B0h` to `4000_00B7h` (`STIMER0_CONFIG` to `STIMER3_COUNT`) | hv's APIC (stage B) |

- **The next bit.** Fast path 6's text already says that whichever of the two defines its bit first takes 6, and
  the other takes the next. This design assumes that #2405's ABI PR lands first, so this fast path takes bit 7
  ([question 1](#the-synics-design-questions)). If fast path 6 gets a second bit for lazy EOI (its question 11), this
  one moves up by one more.
- **No hypercall page.** The guest's `HvPostMessage` and `HvSignalEvent` hypercalls carry messages and events from
  the guest to the VMM, and they stay forwarded to the VMM's ports, as `virt_mshv` serves them. So the fast path
  has no hypercalls, like fast paths 3 to 6.
- **Stage B only.** The SINTs' and the timers' vectors go into hv's vLAPIC, so `SetMsrPolicy` refuses the MSRs in a
  partition without stage B, as it refuses fast path 2's and 6's.
- **Reference time.** Due times are reference times, which hv computes only where it has fast path 4. So hv has
  this fast path only where it has fast path 4, but a partition can use it without fast path 4: the VMM computes
  the same clock ([question 10](#the-synics-design-questions)).
- **The MSR policy's word, widened.** `HANDLEABLE_MSRS` grows by 29 MSRs, from 53 to 82, or to 86 with fast path
  6's. hv-vp keeps a partition's MSR policy as a `u64` with one bit per handleable MSR: its `policy::bits` and
  `policy::default`, the directory entry's `AtomicU64`, and `covered` in the dispatch glue. So this fast path
  widens it to two `u64` words ([question 2](#the-synics-design-questions)). The second word is a second
  `AtomicU64`, set in setup only, as the first is, and read without the lock at dispatch. The change is internal:
  the ABI passes the policy as MSR ranges, and hv-spec's policy is a set of MSRs, which only `HANDLEABLE_MSRS`'s
  length bounds. The widening is its own PR, before the ABI's, and fast path 6 doesn't need it.
- **Registers.** The SynIC's MSRs take their TLFS register names, as [state](#the-opt-in) says:
  `Sint0` to `Sint15` (`000A_0000h` to `000A_000Fh`), `Scontrol`, `Sversion`, `Sifp`, `Sipp`, and `Eom`
  (`000A_0010h` to `000A_0014h`), and `Stimer0Config` to `Stimer3Count` (`000B_0000h` to `000B_0007h`).
  `GetVpRegisters` and `SetVpRegisters` reach them while the VP is idle, for a child whose MSR policy holds fast path
  7's MSRs, and fail with `UNKNOWN_REGISTER_NAME` elsewhere. A set applies the guest's WRMSR checks and fails with
  `INVALID_REGISTER_VALUE` where the WRMSR would raise #GP. A set of a timer's count takes the current reference time,
  as the guest's write does. `DeliverabilityNotifications` (`0001_0006h`) joins them: the VMM sets its SINT bits,
  63:48, to ask for a deliverability exit ([below](#messages-and-events)).
- **State.** A new `GetVpState` and `SetVpState` type, `SYNTHETIC_TIMERS`, holds each timer whole: its config and
  count, whether it's armed and its due time, a reference time, and whether its message is pending and that
  message's expiration time. A set restores them as they are, without a count write's rescheduling, so an armed
  periodic timer keeps its due time rather than restarting its interval at the restore's reference time. The fork's
  `hv1` keeps it the same way (`set_stimer_count_at`). So the VMM restores the timers through this type, after
  `SCONTROL` and the SINTs, and not through their registers. The type takes number 3, hv's next, in hv's own layout,
  since the TLFS's (`HV_SYNTHETIC_TIMERS_STATE`) has no field for the due time
  ([question 11](#the-synics-design-questions)). The message and event flags pages are guest RAM, which the VMM saves
  with the rest of memory, so they need no state type.
- **Root calls.** Two new calls in the events class:
  - **`PostMessageDirect`** (`0304h`, simple) takes the TLFS's `HV_INPUT_POST_MESSAGE_DIRECT`, 280 bytes: the
    partition (8), the VP index (4), the VTL (1, 0) and 3 reserved bytes, the SINT (1) and 3 reserved bytes, the
    256-byte message, and 4 reserved bytes. hv writes the message into the SINT's slot and raises the SINT. It
    fails with `OBJECT_IN_USE` if the slot holds a message, after setting the slot's message-pending flag, so that
    the guest's handler writes `EOM`. The VP must be idle ([question 3](#the-synics-design-questions)).
  - **`SignalEventDirect`** (`0305h`, simple) takes `HV_INPUT_SIGNAL_EVENT_DIRECT`, 16 bytes: the partition (8),
    the VP index (4), the VTL (1, 0), the SINT (1), and the flag (2), below 2048. hv sets the flag, and raises the
    SINT if the flag was clear. The output is the TLFS's: 1 if the flag was clear, then 7 reserved bytes. The VP may
    be in any state.

  Both fail with `INVALID_PARTITION_ID` for a partition that isn't a child, `FEATURE_UNAVAILABLE` for one whose MSR
  policy lacks fast path 7, `INVALID_VP_INDEX` for a VP that the partition lacks, and `INVALID_PARAMETER` for a VTL
  other than 0, a SINT above 15, or a reserved bit. They fail with a new status, `INVALID_SYNIC_STATE` (`0018h`, the
  TLFS's), if the SynIC, the page, or the SINT is disabled or masked, or the page isn't mapped writable
  ([question 4](#the-synics-design-questions)). After a successful call, `hvdrv` wakes the VP that the call names,
  as after `AssertInterrupt`.
- **An exit message.** `SYNIC_SINT_DELIVERABLE` (`8000_0062h`), with the TLFS payload: the intercept header, then
  the deliverable SINTs (2 bytes) and 6 reserved bytes. The VMM's reply is nothing; it posts again.
- **Discovery.** Leaf 4000_0006h reports bit 7 once hv serves the whole fast path
  ([question 13](#the-synics-design-questions)).

#### What hv answers

hv answers as the TLFS describes the MSRs, and as `hv1` serves them in the forwarded path, except where a design
question says otherwise:
- **`SCONTROL`.** Bit 0 enables the SynIC, and a new VP starts with it set, as in `hv1`. A disabled SynIC posts and
  signals nothing.
- **`SVERSION`** reads 1, and a write raises #GP.
- **`SIMP` and `SIEFP`.** Bit 0 enables the message or the event flags page, at the guest page in bits 63:12. A
  write raises #GP if it enables a page that the child doesn't map writable, as for the other
  [overlay pages](#overlay-pages). hv writes nothing into the page when the guest enables it
  ([question 7](#the-synics-design-questions)).
- **`SINT0` to `SINT15`.** The vector (bits 7:0), masked (16), auto-EOI (17), and polling (18), which raises no
  interrupt. A new VP starts with every SINT masked. hv keeps the bits that `hv1` keeps
  ([question 9](#the-synics-design-questions)), and the auto-EOI bit has no effect
  ([question 8](#the-synics-design-questions)).
- **`EOM`** reads 0. A write tells hv that the guest freed a slot. hv then checks the SINTs that the VMM asked
  about first, and retries each timer's pending message on the others ([below](#messages-and-events)).
- **The timers' MSRs.** A config holds enabled (bit 0), periodic (1), lazy (2), auto-enable (3), the direct-mode
  vector (11:4), direct mode (12), and the SINT (19:16). A count write with auto-enable set and a nonzero count enables
  the timer. An enabled timer with a nonzero count is due at its count, a reference time, if it is one-shot, or at
  the reference time of the write plus its count if it is periodic, as in `hv1`.

#### Messages and events

```mermaid
sequenceDiagram
    participant V as VMM
    participant H as hv
    participant C as Child VP
    V->>H: PostMessageDirect(VP, SINT, message), between the VP's dispatches
    H->>H: walk the child's tables to the message page, read the SINT's slot header
    alt the slot is free
        H->>H: store the payload, then compare-exchange the header from free to the message's
        H->>H: the SINT's vector into the vLAPIC, edge-triggered, unless polling
        H->>V: success
    else the slot holds a message
        H->>H: compare-exchange the header to set message-pending
        H->>V: OBJECT_IN_USE, and the VMM sets the SINT in DeliverabilityNotifications
    end
    C->>C: the handler takes the message, frees the slot, and seeing message-pending, writes EOM
    C->>H: WRMSR to EOM
    H->>H: the SINT is in DeliverabilityNotifications and its slot is free: clear its bit
    H->>V: the dispatch ends with SYNIC_SINT_DELIVERABLE, and the VMM posts again
```

- **Posting from the VP's thread.** `virt_mshv` queues each VP's messages, and the VP's own thread posts them
  between dispatches. So `PostMessageDirect` needs an idle VP, and fails with `INVALID_VP_STATE` otherwise. The
  target VP can't touch its slot meanwhile.
- **Deliverability.** When a post fails with `OBJECT_IN_USE`, the VMM sets the SINT's bit in
  `DeliverabilityNotifications` ([question 5](#the-synics-design-questions)). At the guest's `EOM`, and before an
  entry, hv checks those SINTs' slots. If any is free, hv clears its bits and ends the dispatch with
  `SYNIC_SINT_DELIVERABLE`, naming them. Until then, each of those SINTs' slots is the VMM's: hv posts no timer
  message into it, and the timer's message stays pending, as `hv1`'s pending SINTs hold timers back. So a periodic
  timer that shares the SINT can't refill the slot at each `EOM` and starve the VMM's queue. The register's other
  bits, which the TLFS uses for NMI and interrupt windows, take only 0: the run page's window serves those.
- **The slot's header.** Its first 8 bytes are the message type (4 bytes, 0 for a free slot), the payload's size,
  the flags, whose bit 0 is message-pending, and 2 reserved bytes. hv stores the payload first and the header last,
  through a compare-exchange from the free header it read, and sets message-pending through a compare-exchange too
  ([question 6](#the-synics-design-questions)). So a guest that frees the slot meanwhile, from another VP, never has
  its write undone: hv reads the slot again. It does so a bounded number of times, since another VP can keep changing
  a free slot's flags so that every compare-exchange fails, and an endless retry would hold the CPU, and under
  `shootdown::withheld` the unmaps that wait for its ack. Once the budget runs out, the slot counts as full: a root
  post fails with `OBJECT_IN_USE`, so the VMM asks for deliverability, which hv answers before the next entry if the
  slot reads free, and a timer's message stays pending. The cost of a guest that fights its own slot falls on it.
- **Events.** `SignalEventDirect` sets the flag with a 1-byte atomic OR on the event flags page, at the SINT's 256
  bytes. If the flag was clear and the SINT is unmasked and doesn't poll, the SINT's vector goes into the vLAPIC as
  `AssertInterrupt`'s does, with the same kick of a running VP. It works in any VP state, since the guest clears
  flags with atomic operations of its own.
- **Reaching the pages** ([question 14](#the-synics-design-questions)). Each write walks the child's nested tables
  under `shootdown::withheld`, as the flush reads its input page, and takes the page only where the tables map it
  writable, write-back, to the root's RAM. Each write completes within the call or the step that walked, so no
  frame outlives its walk, and nothing waits for a settle as fast path 6's lazy EOI does. A page that the VMM
  unmapped since the enable fails the root call with `INVALID_SYNIC_STATE`, and leaves a timer's message pending.
- **Keeping the tables during a walk** ([question 16](#the-synics-design-questions)). `shootdown::withheld` keeps
  only the tables of the partition that the CPU publishes, and two of the writers don't publish the child. The
  dispatch's hold (`latch::latch_hold`) comes before `child::run` publishes the partition (`host.refresh`), and a VP
  that stays asleep never reaches `child::run`. So the hold only decides which timers are due, and where one has a
  message to post, the dispatch publishes the partition as `host.refresh` does and posts before it commits either
  the entry or the sleep, so that a polling SINT's slot fills while its VP sleeps too. A post that raises an
  unmasked SINT's vector wakes a halted VP; one into a polling SINT, or that finds the slot full, leaves it asleep.
  The root calls run on a CPU that publishes the root or another partition, so they take the lock that serializes
  every partition and memory hypercall in v0, which an unmap holds until its shootdown is acked.

#### The timers

- **Each VP's own.** A VP's four timers, with their configs, counts, due times, and pending messages, are its VP
  state. Only that VP's steps, and the VMM's calls on it while it's idle, read or change them (T6).
- **Expiry.** hv expires a VP's due timers where it expires the vLAPIC's timer: in the dispatch's hold before each
  entry, and as it decides whether a halted VP wakes ([vLAPIC](vlapic.md#the-timer)). It takes reference time from
  the host's TSC as fast path 4 does. A due timer in direct mode puts its vector into the vLAPIC, edge-triggered.
  Otherwise hv posts `HvMessageTypeTimerExpired` (`8000_0010h`) into its SINT's slot, once the dispatch has
  published the partition ([above](#messages-and-events)): the timer's index, the due time as the expiration time,
  and the current reference time as the delivery time. Where the SINT is masked, its slot holds a message, or the
  VMM waits for that slot, the message stays pending, and hv retries at the guest's `EOM`, at a write that unmasks
  the SINT, and at each expiry. A full slot also gets its message-pending flag, so that the guest writes `EOM`.
- **Re-arming.** A one-shot timer disables itself once it delivers. A periodic one becomes due again at the
  reference time of the delivery plus its count, as in `hv1` ([question 12](#the-synics-design-questions)).
- **The deadline.** The run page's deadline becomes the earliest of the vLAPIC's deadline and the VP's timers' due
  times, in the root's TSC ([ABI](../abi.md#the-run-page)). A due time converts to the first root TSC value at which
  reference time reaches it, so the conversion rounds up, and `hvdrv`'s timer never fires before the timer is due.
  A timer whose message is pending adds nothing: hv retries it at the events above. The vLAPIC's rule for an earlier
  deadline covers the timers too: a count or config write that makes a timer due sooner than the run page's armed
  value ends the run, **interrupted**, so that `hvdrv` re-arms. `hvdrv` doesn't change.

#### The model

hv-spec gets the fast path as it got fast paths 3 to 5, and as fast path 6 proposes:
- **Its MSRs.** `fast_path::msrs(7)` is an opaque `synic_msrs()`, as `mtrr_msrs()` is for fast path 5.
- **The VP's model state** gains the SynIC: `SCONTROL`, `SIMP`, `SIEFP`, the 16 SINTs, the four timers with their
  due times and pending messages, and `DeliverabilityNotifications`. A new VP's state is the reset state above.
- **The MSRs.** Each access is an `Exit::Msr`, whose host TSC already gives the reference time that a count write
  and `EOM`'s retry take. Its read is `msr_read`, and its write `msr_written` or `msr_refused`, with the page
  enables' checks as `synic_page_mapped`, as `tsc_page_mapped` is for the reference TSC page.
- **The pages.** hv-spec names hv's stores: the payload's 8-byte stores, then the header's compare-exchange; the
  message-pending compare-exchange; and the flag's 1-byte OR. The model's state doesn't hold the pages. What hv
  reads there, a slot's header or a flag byte's old value, is an input to the step, as lazy EOI's bit is, so the
  model assumes nothing about guest memory.
- **The steps.** `expire` at an entry or a halt decision, with the host's TSC as input, whose posts precede the
  entry or the sleep, so a VP that stays asleep gets them too; `eom`, which can end the run with the deliverable
  exit; and the root calls' `post_message_direct` and `signal_event_direct`. A vector that any of them raises enters
  the vLAPIC through hv-vlapic's `receive`, edge-triggered, as `AssertInterrupt`'s does.
- **The deadline.** The run page's deadline is the earliest of the two, and the earlier-deadline rule reads it.
- **The registers and the state type** join the register calls' and the state calls' models, with the WRMSR checks.
  A timer register's set reschedules as the guest's write does; the state type's set restores the due time as given.

#### What hv proves

- **T1 and T10.** hv writes the message and event flags pages only through the child's own nested mappings,
  writable and write-back, to the root's RAM, each found by a walk under `shootdown::withheld` within the step that
  writes. Each walk runs where the CPU publishes the child, or under the lock that unmaps take, so no unmap frees the
  tables or hands back the frame before the write ends, and the proof carries that as the walk's precondition. So it
  reaches only frames that the child owns or shares with the root. Trusted primitives log each store,
  compare-exchange, and OR in ghost evidence, as the pages' 8-byte store does.
- **T5.** A root call names one VP of the partition, and every SINT or timer vector goes into that VP's own
  vLAPIC, so no interrupt reaches another partition.
- **T6.** Each VP's SynIC and timers are its own: no step of one VP reads or writes another's. hv's choices depend
  on the VP's view, on reference time, and on the pages' bytes, which are the child's own memory.
- **T7.** Each MSR's answer, the register and state calls, the root calls, `expire`, `eom`, and the deadline refine
  hv-spec. `SetMsrPolicy` takes fast path 7's MSRs all or none, and only in stage B.
- **The wider word.** hv-vp's policy proofs (`policy::bits`, `bit_holds`, `policy_holds`) carry over to two words,
  so `covered` still answers exactly the policy's MSRs.
- **At rlimit 10.** hv-vp proves the run's code against these steps.

#### The PRs

As for fast paths 5 and 6:
1. This design.
2. **The wider word.** hv-vp's policy word, the directory, and the dispatch glue take two `u64` words, with no
   change of behavior.
3. **The ABI.** hv-abi gets bit 7, its 29 MSRs, `needs_apic`, the register names, the root calls' codes and
   layouts, the state type, the exit message, and the status, with their hv-abi-verus mirrors. hv-spec gets
   `synic_msrs()` and `SetMsrPolicy`'s check, and `docs/abi.md` gets them all. Discovery's bit stays clear.
4. **The model.** The SynIC's state, its MSRs, `expire`, `eom`, the root calls, the deadline, and their T6 and T7
   lemmas.
5. **The SynIC's MSRs and registers in the run,** with the pages' enable checks, proved against the model, switched
   off.
6. **The pages:** the slot's and the flag's trusted primitives, the root calls under the v0 lock, and the
   deliverability exit.
7. **The timers:** expiry, their messages after the dispatch publishes the partition, direct mode, the deadline, and
   the state type.
8. **On.** Discovery reports bit 7 ([question 13](#the-synics-design-questions)).
9. **Tests** ([question 15](#the-synics-design-questions)): a root-payloads case for what Linux doesn't reach: a full
   slot, a masked or polling SINT, deliverability, an unmapped page, and each root call on an idle and on a running
   VP.
10. **The fork's opt-in.** OpenVMM's `virt_hv` opts a stage B HV#1 child into fast path 7 where discovery reports
    it. Its SynIC then posts and signals through the root calls, as `virt_mshv`'s does, and it saves and restores
    the registers and the state type rather than `hv1`'s copy. This pins the fork in hv. `child-linux-hv1` and
    `child-azurelinux` then check the timers and VMBus against their forwarded runs. Linux's minimal init measures
    a forwarded MSR's cost with `SCONTROL` ([Linux images](../linux-images.md)), which hv then answers, so it moves
    to another MSR that the VMM answers.
11. **Performance:** the firmware's timer tick, as [performance](../perf.md#results) plans with #2108.

#### Interactions with fast path 6

- **The bit.** Fast path 6 takes bit 6 if its ABI PR lands first, and this one the next; its question 11 can shift
  both.
- **The word.** Fast path 6 fits in the `u64`, so it doesn't wait for the widening, and the widening doesn't wait
  for it.
- **Lazy EOI.** The SINTs' and direct timers' vectors are edge-triggered, so lazy EOI can arm on them. The vector
  of a SINT that the guest marks auto-EOI enters the ISR all the same ([question 8](#the-synics-design-questions)).
- **Shared answers.** Where both fast paths face the same choice, this design follows fast path 6's answer: how a
  run reaches a guest page (its question 8, this one's 14), and where discovery's bit goes (its 12, this one's 13).
  Fast path 6 asks whether its value is a register or a state type (its 6). Here the TLFS names the SynIC's values
  as registers, and [state](#the-opt-in) already puts the timers' state in a state type.
- **The tests.** Fast path 6 has no forwarded path in stage B to compare with (its question 10). This one does:
  `hv1` serves the SynIC in stage B today, so the Linux children run with and without the opt-in.

#### The SynIC's design questions

Each question lists options, with a recommendation. On 2026-12-22 the owner took the recommendations, but for
questions 6 and 7, where he took a third option (#2406). For 6, hv sets only the flag's byte, with the atomic OR that
the event flags need anyway, and then looks at the slot again. For 7, an enable writes zeros where the child's own
WRMSR turns the page on or moves it, and nothing where it writes the same value again, or where the VMM sets the
register. Question 14's (a) stands, since he took (c), not (d), for fast path 6's question 8.
1. **The bit.** (a) Whichever of #2405's and #2406's ABI PRs lands first takes bit 6, and the other bit 7, as fast
   path 6's text says. (b) Fix the order now: 6 for #2405 and 7 for this, so this ABI PR waits for #2405's.
   *Recommended: (a).* The list only grows at its end, and neither fast path needs the other. It depends on fast
   path 6's question 11: a second bit for lazy EOI comes before this one's if it lands first.
2. **The wider word.** (a) Two `u64` words, up to 128 MSRs, each an `AtomicU64` in the directory. (b) One `u128`,
   which vstd has no atomic for. (c) One bit per fast path, plus v0's 17 MSRs, since a policy holds each fast path
   whole. *Recommended: (a).* Its proofs follow the one word's, bit for bit. (c) would never need widening again,
   but changes `covered`'s proof and the policy's meaning.
3. **`PostMessageDirect`'s VP.** (a) An idle VP only, as `virt_mshv` posts from the VP's own thread. (b) Any VP,
   under the VP's lock, with a kick of a running one. *Recommended: (a).* The guest's handler can't race with the
   post, and the VMM already posts between dispatches.
4. **The status for a disabled SynIC.** (a) Add the TLFS's `INVALID_SYNIC_STATE` (`0018h`) to hv's statuses, which
   `virt_mshv` expects, and tolerates from `SignalEventDirect`. (b) Reuse `INVALID_VP_STATE`. (c) For
   `SignalEventDirect`, succeed with 0, as `hv1`'s does. *Recommended: (a),* for both calls.
5. **Deliverability.** (a) `DeliverabilityNotifications`' SINT bits and the `SYNIC_SINT_DELIVERABLE` exit, as
   `virt_mshv` uses them. (b) Forward `EOM` to the VMM, which splits the fast path's MSRs and costs an exit per
   `EOM`. (c) The VMM retries before each dispatch. *Recommended: (a).* (c) spins while the guest keeps a slot full.
6. **The slot's writes.** (a) The header through compare-exchanges, as above. (b) Plain stores, as `hv1` does.
   *Recommended: (a).* `hv1`'s read-modify-write can set message-pending on a slot that another VP just freed, and
   so bring back a message that the guest already took. It costs a trusted compare-exchange. With (a), the retries'
   budget: (i) a few compare-exchanges per write, say 4, enough for an honest guest's free between the read and the
   write; (ii) one, with a failure taken as a full slot. *Recommended: (i).* (ii) costs a deliverability round trip
   for each such race.
7. **What an enable writes.** (a) Nothing. (b) Zeros over the page, as an overlay page starts. *Recommended:
   (a).* A restore sets `SIMP` and `SIEFP` through the WRMSR's path, and zeros would wipe the pages that the VMM
   restored with memory. Linux zeroes them itself.
8. **Auto-EOI.** (a) The vLAPIC gains auto-EOI: the vector is delivered without entering the ISR. (b) No auto-EOI,
   as in today's forwarded stage B: the bit is kept but has no effect, and the VMM's leaves recommend that the
   guest not use it (leaf 4000_0004h EAX bit 9, `DEPRECATING_AEOI_RECOMMENDED`). (c) #GP for a SINT write that
   sets it. *Recommended: (b).* It matches the forwarded reference, and changes neither the vLAPIC nor its model.
   (a) is a model change for guests that ignore the recommendation; (c) would break them at once.
9. **The SINTs' other bits.** Reserved bits, the proxy bit (20), and a vector below 16. (a) Keep the value as
   written, as `hv1` does, with a proxied SINT taken as masked, as `hv1`'s posts do. (b) #GP for a reserved or proxy
   bit, and for an unmasked vector below 16. *Recommended: (a),* the forwarded path's behavior.
10. **Fast path 4.** (a) `FAST_PATH_NEEDS` lists fast path 4, so a partition with this fast path takes reference
    time from hv too. (b) A platform condition only: discovery reports bit 7 only with bit 4. *Recommended: (b).*
    The VMM's reference time is hv's formula on the same TSC and offset, so the clocks agree either way.
11. **The state type.** (a) Number 3, hv's next, in hv's own layout, with each timer's due time. (b) Number 4, the
    TLFS's `SYNTHETIC_TIMERS`, in the TLFS's layout, which has no due time, so a restore restarts an armed periodic
    timer's interval. *Recommended: (a).* hv's types already differ from the TLFS's (`APIC` is 2, not 0), and the
    restore stays exact. If fast path 6's question 6 takes a state type, the two take 3 and 4 in their ABI PRs'
    order.
12. **A periodic timer's next due time.** (a) The delivery's reference time plus the count, as in `hv1`. (b) The due
    time plus the count, skipping missed periods. *Recommended: (a),* which the forwarded tests compare with.
13. **Where discovery's bit goes.** (a) As for fast path 5: on, then the tests and the opt-in. (b) Last, as #2406
    lists it, behind a switch for tests only. *Recommended:* fast path 6's answer to its question 12, which
    recommends (a).
14. **Reaching the pages.** (a) A walk under `shootdown::withheld` at each write. (b) The frames found at the
    enable, dropped by the unmap protocol. *Recommended: (a),* as fast path 6's question 8 recommends, but simpler:
    nothing outlives the step. If the owner takes (d) there, this one's (b) follows.
15. **The tests' reference.** (a) The Linux children, stage B, with and without the opt-in, plus the root-payloads
    case. (b) The root-payloads case alone, as fast path 6's question 10 recommends for it. *Recommended: (a),*
    since `hv1` gives a forwarded reference here.
16. **Keeping the tables during a walk.** For the timers' posts: (a) decide in the hold, then publish the partition
    and post before the entry or the sleep commits; (b) publish the child before the hold, which reorders the
    verified dispatch; (c) take the v0 lock at each post. For the root calls: (i) the v0 lock; (ii) a new `shootdown`
    primitive that makes the calling CPU ack the child's unmaps for the walk's span. *Recommended: (a) and (i).* (a)
    publishes only when a timer has a message to post, and posts where fast path 6 arms when the VP enters; (i)
    reuses the unmap's own serialization, which the planned per-partition mapping locks narrow later. (c) would
    serialize every timer expiry with every partition hypercall.

### Verification

- **Isolation.** A fast path reads and writes guest memory, such as a call's input page or an overlay page, only
  through the child's own mappings, so it reaches only frames that the child owns or shares with the root (T1, T10).
  An IPI names only the partition's VPs (T5). A fast path's state stays with its VP or its partition, as the
  registers that the world switch moves do (T6).
- **The model.** hv-spec gets a child-side model of the hypercalls next to the root's: the partition's hypercall
  policy, the calls that hv handles, and each one's effect, such as a flush's stale marks (T7).
- **The flush's guarantee.** The world switch's proofs already show that a VP that the flush rule finds stale enters
  with its VPID invalidated (`Binding::stale`, `Processor::linear`). A flush adds its targets to the stale ones,
  and the proofs show that every target that was running has left that run before the call returns.
- **Behavior.** Tests run each fast path against the forwarded path, where the VMM implements the call: for the
  flush, the conservative emulation below.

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
- **Fast paths as units, which discovery announces.** Splitting a fast path's calls or MSRs between hv and the VMM
  would split its state, and a VMM needs to know what hv can take before it opts in, as it does for CPUID with
  `GetSupportedCpuid`.
- **hv completes every call that it takes.** A call in the policy that the TLFS allows never reaches the VMM, so the
  VMM needn't implement it too, and a guest gets one behavior for it.
- **hv owns the hypercall page when it takes hypercalls.** The TLFS's #UD rules depend on whether the guest enabled
  its page. hv applies them for the calls that it handles, so it keeps the page's MSRs itself rather than a copy that
  the VMM would have to keep in step.
- **The flush reuses the world switch's rule.** Making its targets' translations stale, with the unmap protocol's
  kicks for the running ones, needs no new invalidation path and no new state, and the TLFS allows a flush of more
  than the call asks.

## Open points

- The ABI additions of fast paths 6 and 7, which are provisional: the owner ratifies them once the Linux and Azure
  Linux children pass with them on Intel and AMD (2026-12-22; #2405, #2406).
- The trusted rows of both fast paths, whose exact text goes to the owner with their PRs (owner, 2026-12-22): fast
  path 6's store to a child's page (#2405), and fast path 7's part of the DispatchVp glue, whose approach he approved
  (#2406).
- The stage B contract between hv and `virt_hv` ([vLAPIC](vlapic.md#open-points)), which the APIC, IPI, and SynIC
  fast paths build on (`vlapic-hv`).

Related: [exits and interrupts](exits-and-interrupts.md), [OpenVMM](openvmm.md),
[hypercall interface](hypercall-interface.md), [vLAPIC](vlapic.md), [memory](memory.md),
[OpenVMM integration](../openvmm-integration.md) §9, and the [ABI](../abi.md).
