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
and hv does: children share one VPID ([world switch](partitions-and-world-switch.md#vmcs-migration)), so hv drops a
target's translations whole, whatever the address space, the list of ranges, or the global bit. hv already
invalidates the VPID on a CPU before a dispatch unless the VP was the last child to run there and its translations
haven't gone stale since, so a flush only has to make its targets' translations stale:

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
- The wait is bounded: a target leaves the child at the kick, and a CPU that waits keeps acknowledging other CPUs'
  kicks, as in an unmap. A kicked target's dispatch returns `interrupted`, and its VMM thread dispatches it again.
  The flush waits only until each kicked target has left the run that it was in, or a take cleared its mark: the
  target may enter again at once, since its mark makes it invalidate first. The kick is the one that the IPIs use
  ([vLAPIC](vlapic.md#ipis-and-kicks)), and the flush kicks and waits for one target at a time, as an unmap does for
  one CPU at a time.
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

### The other fast paths

They come one at a time, each with its own design:

| Fast path | Synthetic MSRs | State that moves into hv | Depends on |
|---|---|---|---|
| APIC EOI, ICR, and TPR MSRs, the APIC timer's frequency, and the VP assist page's lazy EOI | `EOI`, `ICR`, `TPR`, `APIC_FREQUENCY`, `VP_ASSIST_PAGE` | The assist page's address | `vlapic-hv` |
| Synthetic timers and the SynIC | `SCONTROL` to `EOM`, `SINT0` to `SINT15`, and the timers' | The SynIC's registers and the timers' state | `vlapic-hv` |

Once the SynIC's message slots are hv's, the VMM can't write VMBus's messages into them itself: it posts them, and
signals its events, through new root calls, as `virt_mshv` does with the Microsoft hypervisor.

### Verification

- **Isolation.** A fast path reads and writes guest memory, such as a call's input page or an overlay page, only
  through the child's own mappings, so it reaches only frames that the child owns or shares with the root (T1, T10).
  An IPI names only the partition's VPs (T5). A fast path's state stays with its VP or its partition, as the
  registers that the world switch moves do (T6).
- **The model.** hv-spec gets a child-side model of the hypercalls next to the root's: the partition's hypercall
  policy, the calls that hv handles, and each one's effect, such as a flush's stale marks (T7).
- **The flush's guarantee.** The world switch's proofs already show that a VP that its CPU's binding finds stale
  enters with the children's VPID invalidated (`Binding::stale`, `Processor::linear`). A flush adds its targets to
  the stale ones, and the proofs show that every target that was running has left that run before the call returns.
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

- The designs of the later fast paths: the SynIC's root calls (`hyperv-enlightenments`, step 2).
- The stage B contract between hv and `virt_hv` ([vLAPIC](vlapic.md#open-points)), which the APIC, IPI, and SynIC
  fast paths build on (`vlapic-hv`).

Related: [exits and interrupts](exits-and-interrupts.md), [OpenVMM](openvmm.md),
[hypercall interface](hypercall-interface.md), [vLAPIC](vlapic.md), [memory](memory.md),
[OpenVMM integration](../openvmm-integration.md) §9, and the [ABI](../abi.md).
