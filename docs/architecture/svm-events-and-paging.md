# The SVM backend: instruction lengths, events, and nested paging

Part of [the SVM backend (M8)](svm-backend.md): what the backend does without next-RIP saving, decode assists, and
virtual NMIs, and how NPT serves as the interface's second nested-paging format, with ASIDs instead of flushes by
ASID. Plan: §9.4 `svm-backend`.

## Instruction lengths and operands without next-RIP

An exit that hv completes must advance RIP past the instruction. Only IOIO reports the next RIP (in EXITINFO2), and
without decode assists no exit names a CR access's register. So the backend fetches the instruction at the guest's
RIP and decodes it itself, as KVM does on CPUs without next-RIP:
- **Fetch:** up to 15 bytes, which cross at most one page boundary, through hv-guest's verified walker, over the
  guest's paging state in the VMCB and the block's nested tables, with a read-only memory port that hv's wiring gives
  the processor. Under nested paging, the processor reads a PAE guest's four PDPTEs from memory as part of each walk
  rather than when CR3 is written (APM §15.25.11), so the fetch reads them at CR3 too, and one that the port can't
  read stops it, as the walk's nested page fault would. The same fetch serves the instruction bytes of a child's MMIO
  exit, which decode assists would otherwise provide.
- **Decode:** a small verified decoder for the intercepted instructions alone: CPUID, RDMSR, WRMSR, HLT, VMMCALL,
  XSETBV, MONITOR, MWAIT, MONITORX, MWAITX, RDPMC, WBINVD, WBNOINVD, INVD, PAUSE, MOV to or from CR0, CR4, and CR8,
  CLTS, LMSW, SMSW, and ICEBP. INT n, INT3, and INTO join them for the length of a software event whose delivery an
  exit interrupted, which its re-injection needs. It also tells apart, by opcode alone, the instructions that a
  backend step must not run ([events](#events-without-virtual-nmis)).
  - Legacy prefixes count toward the length, and REX does only in 64-bit code: elsewhere 40h–4Fh are INC and DEC.
    F3 is part of PAUSE's and WBNOINVD's opcodes, which tells them from NOP and WBINVD.
  - Only INT n has an immediate, its vector byte, and the forms decoded have no displacement, so operand- and
    address-size prefixes don't change a length; only the prefix count and the 15-byte limit do.
  - MOV to or from a control register ignores ModRM's mod field: it's always the register form, three bytes after
    its prefixes. ModRM's fields name the control register and the general register.
  - LMSW and SMSW are decoded in their register forms. Their memory forms exit for every LMSW in a block that owns
    CR0 bits, and for SMSW while the CR0 read intercept is on, and v0 refuses them as unsupported: no guest that hv
    runs in v0 uses them, and ModRM's addressing forms can join the decoder if one does.
  - On AMD, LOCK MOV CR0 is the alternate encoding of MOV CR8, so a CR8 exit may carry LOCK.
- **Refusal:** if the fetch fails, or the bytes aren't an instruction of the kind that the exit names, the exit is
  unsupported. The guest runs no further, and nothing outside it is affected. The run hands hv's wiring what it knew
  of the exit before it puts the state back, so for the root's, which stops hv, hv logs the exit's code and
  EXITINFO words, the root's CS:RIP and code size, an MSR exit's MSR and direction, why the run gave up, the bytes
  that it fetched and what they decode to, and, where the root's fetch port refused its last read, the word's
  address and why: no NPT leaf there, a write-combining leaf, or memory that isn't the root's RAM. In 64-bit mode, hv
  then logs RIP's guest-physical address, whether the translation denies the fetch, and the run's fetch's own reads,
  in order, page-table entries included, each with its address and word: the wiring keeps the port's last 32 reads,
  and the fetch's are the last run of them that hv-guest's fetch, replayed over them in order, makes whole and gets
  the run's bytes from. It then fetches the same bytes again, a moment later, through the same walk and port, and
  logs them with whether they differ from the run's, where the run fetched them for the exit, the port's reason
  where it refuses the re-read, and the re-read's address and reads. It does neither, and logs the port's last reads
  as they are, outside 64-bit mode and where the state after the exit failed the entry checks, whose registers may
  not be those that the fetch took.
  In the nested WHPX setup, on an AMD host whose CPUs are saturated, the platform below hv can show the fetch other
  bytes than the root's for a moment. Where that hits the root's fetch, bytes that aren't an instruction of the
  exit's kind are refused, the exit is unsupported, and hv stops the root and logs them; bytes that are one are
  completed on the root's state, as an older instruction would be. A stop is the platform's only where the same bytes
  read as the root's a moment later through the same translation ([testing](../testing.md), "Wrong reads under
  nested WHPX").
- **Checks that the intercept comes before:** some intercepts precede an invalid LOCK's #UD, or the checks of the
  CPL and of virtual-8086 mode, which VMX makes before its exits (Table 15-7; hv-hwspec's
  `svm::intercepts::lock_may_exit` and `privilege_may_exit`). For an instruction that hv completes, the backend
  makes those checks itself and raises the exception: #UD for a LOCK that the decoded instruction can't take, and
  XSETBV's #GP above CPL 0 or in virtual-8086 mode and #UD with CR4.OSXSAVE clear. EVENTINJ skips the exception
  intercepts (§15.20), so a fault that the block intercepts is the interface's exception exit at the instruction,
  as VMX's would be, and only another is injected. So hv's handlers see only the exits that VMX reports. The
  instructions that hv refuses get #UD anyway, VMMCALL reaches the hypercall path from any CPL as VMCALL does on
  VMX, and IRET's exit only starts a step, which runs IRET with its own checks. IN and OUT can carry LOCK too,
  since §15.10.2 checks only the virtual-8086, IOPL, and TSS-bitmap exceptions first. So on an IOIO exit the
  backend fetches the bytes before the opcode, which EXITINFO2's next RIP bounds, and checks them with the
  decoder's prefix rules: a LOCK gets #UD, and a fetch that fails makes the exit unsupported. A one-byte IN or OUT
  has no prefix, and needs no fetch.
- **Stability:** the fetch reads the guest's memory after the exit, so another VP, or a child's VMM, can rewrite the
  instruction in between, which is cross-modifying code without the synchronization that the architecture asks for. The
  decoder may then see other prefixes or operands of the same kind. hv completes the instruction that the guest's memory
  held at the fetch, so its length and operands are that instruction's, and its effects stay within the guest's own
  state, as with KVM's emulation. `Processor::enter`'s contract says so: hv-svm decodes only what it fetched at this
  guest's RIP after the processor's last VMRUN (`processor::chain::At`).
- **Reserved bits:** hv-guest's walker checks the reserved bits of the processor's vendor. AMD's, which SVM's
  processors have, include bit 8 of a PML4E or PML5E, which Intel's ignore (APM §5.4.1). So the fetch stops at such
  an entry, where the guest's own fetch takes #PF. The same walk serves the TranslateVirtualAddress hypercall, which
  takes the vendor from CPUID: on AMD's processors it reports such an entry's invalid page-table flags, as AMD's own
  walk faults with RSV, and on Intel's it translates through the entry.

The interface's instruction length is therefore the length of the instruction at the guest's RIP when the backend
fetches it, which is the one that exited unless the guest rewrote it meanwhile, and hv's handlers complete
instructions as on VMX.

## Events without virtual NMIs

- **Injection:** EVENTINJ carries the one injection per entry. An interrupted delivery comes back in EXITINTINFO,
  valid only with its bit 31 (the probe saw a stale value with the bit clear). The backend gives back exactly the
  event whose delivery the exit cut short:
  - its own injection, as planned, when EXITINTINFO reports it (the same type, vector, and error code) and the guest
    didn't take it. An NMI's report, and an interrupt's in a block that intercepts physical interrupts, can only be
    that untaken injection: every block intercepts NMIs, and such a block sets V_IRQ only with the VINTR intercept,
    so its guest receives no other. Elsewhere the guest must also still be at the RIP that its entry loaded, KVM's
    test, whose premise is that the guest didn't take the injection and then raise the same event at the same RIP
    within the run. hv-svm proves the first from hv-hwspec's model of event delivery (`svm::delivery`), and the
    second from it given that premise, which the model leaves open, and nothing else. Where it fails, the outcome
    stays within the guest;
  - otherwise, the event that EXITINTINFO reports. A software event of the guest's own, INT n or INT3's and INTO's
    exceptions, needs its instruction's length, which EXITINTINFO lacks. A fault during its delivery leaves RIP at
    the instruction, as hv-hwspec's exit model reads §15.7 (`first_exit_rip_ok`, which the owner reviews with the
    other SVM models), so the backend fetches and decodes it there, checks that it raises that event and has no
    LOCK, and gives the event back with its length; a fetch that fails, or another instruction, makes the exit
    unsupported. ICEBP always exits on its own intercept ([exits](svm-control-blocks.md#exits)), so a #DB there
    that isn't the backend's own injection is a hardware one, and needs no fetch.
- **Interrupt window:** a virtual interrupt request (V_IRQ, with TPR ignored) and the VINTR intercept exit as soon as
  the guest can take an interrupt (the probe's check 14), as hv-hwspec's model of virtual interrupts says.
- **NMI blocking and the NMI window:** without vNMI, the CPU doesn't track a guest's NMI blocking across exits, so hv
  does, and reports it as the view's blocking:
  - set when an injected NMI's delivery completes;
  - cleared when an IRET completes, or, for an IRET that switches tasks, once the outgoing TSS's update completes
    (§8.1.4). Unlike on Intel, an IRET that faults leaves NMIs blocked until a later IRET, normally the fault
    handler's, completes. While hv tracks a blocked NMI, the IRET intercept is on, whether or not the block asked for
    an NMI window; it's taken before the IRET executes (Table 15-7), and the backend then steps the guest over the
    IRET, with the guest's exceptions intercepted for the step. If the IRET faults, the blocking and the IRET
    intercept stay, so the handler's IRET is caught too; a nested fault during the step leaves the IRET to run again.
    Only the end of that step clears the blocking: `Processor::enter` promises that an NMI that the guest took, or
    one that blocked NMIs at the entry, still blocks them at the exit unless the run stepped over an IRET
    (`iret_ran`) or reports the NMI's delivery as interrupted (`processor::spec::ran_on`, #3037).
  - **The NMI window** opens once the guest can take an NMI: hv tracks no blocked NMI, no interrupt shadow holds,
    and no event is being delivered. VMX exits there before the guest's next instruction. The backend finds that
    point from the state that it enters the guest with, and checks again after each step:
    - a blocked NMI: the IRET intercept and the step above, whose end is the window unless the IRET faulted;
    - a planned injection: an NMI's delivery sets the blocking, so the IRET path follows. For any other event, the
      backend kicks its own CPU after the gate check, under GIF=0, before VMRUN, as a request, so hv's NMI handler
      owes no guest that NMI. VMRUN delivers an injected event before a pending interrupt makes the guest exit, as
      KVM relies on, so the guest exits right after the delivery, which also ends any interrupt shadow, and the
      backend checks again. If the exit comes first anyway, the event comes back in EXITINTINFO, and its next entry
      goes without the kick, so the window then waits for that run's exit;
    - an interrupt shadow (STI or MOV SS), with nothing planned: a step over the one instruction that it covers;
    - otherwise the window is open at entry, and the backend reports it without running the guest, as VMX's exit
      comes before the guest's first instruction.

    The backend looks for the window only for a block that asked for one, as the interface allows. The IRET
    intercept, though, stays on while hv tracks a blocked NMI, so for a block that didn't ask, the backend takes the
    IRET's exit and the step itself, and enters the guest again after another gate check, without returning an exit.
  - **A step** runs one instruction with TF set, IA32_DEBUGCTL.BTF clear, so that TF traps after any instruction,
    not only after a branch, and no injection planned. #DB, the guest's other exceptions, and physical interrupts
    are intercepted for it, so nothing is delivered with the step's TF in its frame. Afterwards the backend puts the
    guest's own IA32_DEBUGCTL back, and its TF too, unless the stepped instruction loaded RFLAGS itself (IRET, POPF,
    or SYSRET in 64-bit code, `insn::loads_rflags`), whose TF stays; and it clears from DR6 only the single-step bit
    that a trap of its own set. A TF that SYSRET loads from R11 traps before the target instruction executes, where
    one that IRET or POPF loads traps only after the next instruction (APM Vol. 2 §13.1.4), so after a SYSRET that
    sets TF the step's trap is the guest's own too: the backend keeps its BS and sends the #DB on as the guest's,
    delivered, or the exception exit where the block intercepts #DB. The backend decodes the instruction first, and
    steps only one that can't observe or keep what the step changed, DR6's BS aside, as the residuals below say: its
    trap comes right after it, and it neither saves an RFLAGS image that the guest can read later nor reads or writes
    IA32_DEBUGCTL:
    - in the interrupt shadow, it doesn't step PUSHF, SYSCALL, INT n, INT3, INTO, ICEBP, or a far CALL or JMP outside
      64-bit code, which save an image or can switch tasks; MOV SS or POP SS, which hold the trap past the next
      instruction; RDMSR or WRMSR, which could read or write IA32_DEBUGCTL while the step holds BTF clear; fetched
      bytes that hold fewer than three after their prefixes, or a prefix where the opcode should be, as after a
      misplaced REX; nor anything while the guest's own TF and BTF are both set. No kick follows a refused step, so
      the backend looks for that window again only at its next entry attempt, which may come within the same
      `enter`: it may miss the first opening that VMX would report, and reports the window only once it finds it
      open, later than VMX might, never wrongly. hv-hwspec's `insn::step_skip` classifies them by opcode;
    - an IRET is a branch that saves no image, so it's stepped, except one that returns from a task (NT set, outside
      64-bit code), which saves EFLAGS in the outgoing TSS. v0 refuses that one as unsupported, as it refuses LMSW's
      memory forms: no guest that hv runs in v0 switches tasks. The IRET that ends a blocked NMI is stepped even while
      the guest's own TF and BTF are both set, as long as `insn::step_skip` accepts its bytes: one that it refuses, a
      task's return or a short fetch among them, is unsupported. The step still clears BTF while it runs, as every
      step does, but an IRET is a control transfer, after which the guest's own branch single-step would trap anyway
      (APM Vol. 2 §13.1.6.2), so the step ends as the guest's trap. Any other IRET, one in an interrupt shadow, is
      stepped like the rest, and so refused while the guest's TF and BTF are both set.

    A guest that rewrites the instruction between that decode and the step, without the synchronization that the
    architecture asks of cross-modifying code, may find the step's TF in what the new instruction saves. As with
    the decoder's fetch ([stability](#instruction-lengths-and-operands-without-next-rip)), that stays within the
    guest's own state. DR6 leaves residuals for a guest that leaves it dirty, or moves to or from it in an interrupt
    shadow, which Linux's and Windows' #DB handlers don't:
    - with the guest's own TF clear, a breakpoint already reported in DR6's sticky B0 to B3, which the stepped
      instruction hits again as it completes, with no other new debug condition, reads as the step's own trap, so
      the guest doesn't get that #DB;
    - a MOV from DR6 in an interrupt shadow reads BS clear, even where the guest left it set;
    - with the guest's own TF clear too, a MOV to DR6 there can't change BS, since the backend puts back the BS from
      before the step, and one that changes any other debug-condition bit, B0 to B3 or BD among them, reads as a new
      debug condition, so a #DB that the guest didn't cause is delivered or reported. With the guest's TF set, the
      step's trap is the guest's own, and DR6 stays as the instruction and the trap left it.

    Intercepting DR6's reads and writes during the step would remove the MOVs' residuals, later. The first also
    needs the step to run with B0 to B3 clear and merge them back after it, since the instruction can hit a
    breakpoint without touching DR6.
  - No exit reaches the interface that the block didn't ask for, whatever a step catches: a #DB, the residuals'
    above among them, is reported only where the block intercepts #DB, and the unsupported exits below are ones that
    every block allows. And what a step catches goes where it would have gone without the step, but for DR6's
    residuals, which can drop a #DB or add one, and two v0 deviations, which the backend reports as unsupported exits:
    a #TS, or a #DF that only the step intercepts, would go to the guest without the step, and a #DF that the block
    intercepts is unsupported whether a step ran or not, where VMX reports an exception exit. One is a #DF, whether
    the block or the step intercepts it: its exit leaves the saved RIP undefined (§15.12.9), so the backend puts back
    the state from before the entry ([capabilities](svm-control-blocks.md#capabilities)). The other is a #TS, which
    only the step intercepts, and which a far CALL through a call gate can still raise in 64-bit code: its exit leaves
    the error code undefined (§15.12.11). Otherwise:
    - the single-step trap that the backend's TF caused is the backend's alone;
    - an exception that the block itself intercepts is reported as the interface's exception exit, a #DB with the
      guest's own debug conditions, as VMX would report them;
    - one that only the step intercepts, the guest's own breakpoint or single-step trap among them, the backend
      delivers to the guest, as the processor would have, with its CR2 or DR6;
    - a physical interrupt that only the step intercepts, at the root, ends the step before its instruction: the
      backend enters the guest again without the step, so the root takes the interrupt itself, and steps later;
    - an instruction that exits by itself ends the step with that exit.

    After any of these, the backend checks again at the next entry.
  - An exit that cut an NMI's delivery short leaves NMIs unblocked (the interface's rule), which holds here by
    construction.
- **Software interrupts and exceptions:** without next-RIP, VMRUN can't inject INTn, INT3, or INTO with the right
  return address (APM §15.20). The backend advances RIP past the instruction, injects the event, and moves RIP back
  if its delivery didn't complete: when EXITINTINFO reports an exception or a software interrupt and the guest is
  still at the RIP that the entry loaded, which also covers a fault that the delivery itself raised, as KVM's rule
  does. ICEBP's #DB goes in the same way.
  - **Types:** INT n goes as a software interrupt (TYPE 4), and the events of INT3, INTO, and ICEBP as exceptions
    (TYPE 3), as EXITINTINFO reports them. §15.20 makes an injected #BP or #OF behave as INT3's or INTO's trap, so it
    has those instructions' gate privilege check, and none of INT n's IOPL check or VME redirection in virtual-8086
    mode. An injected #DB skips that check, as ICEBP does.
  - **Next-RIP:** a CPU that saves next-RIP pushes the VMCB's next-RIP field as the return address of a software
    interrupt, #BP, or #OF, whatever hv uses. So on those CPUs the backend sets next-RIP to the RIP that it enters
    with at every entry that injects, as KVM learned to: past the instruction for an event injected past one, and
    where the guest is for any other, which covers a VMM's #BP or #OF injected as a hardware exception. The backend
    never reads the field. Either way, an injection pushes the RIP that its entry loaded, as hv-hwspec's model of the
    return address says.
  - **A v0 deviation:** such a #BP or #OF still gets INT3's or INTO's privilege check, which VMX's hardware
    exceptions skip, since SVM can't inject either without it. A guest whose #BP and #OF gates allow CPL 3, as
    Linux's do, can't tell.
- **Interrupt shadow:** the VMCB's interrupt-shadow bit is the view's STI or MOV SS blocking.
- **A pending debug exception:** the VMCB has no field for the pending debug exceptions that VMX's VMCS holds, so the
  backend keeps them beside it (`Reg::PendingDebug`): the single step that it owes after an instruction that it
  completed under the guest's TF, or what a VMM set. While one is pending that an entry delivers, a single step or a
  breakpoint that DR7 enables (hv-virt's `event::debug_pending`), hv-virt's plan holds fresh NMIs and interrupts
  back, since the processor takes a trap of the last instruction first (SDM Vol. 3A Table 7-2). Before each entry
  that no step holds, the backend takes it (`Block::take_debug`):
  - with nothing planned, where the block doesn't intercept #DB, it injects the #DB through EVENTINJ, which isn't
    subject to the intercept checks (§15.20). EVENTINJ writes no DR6, so the backend gives DR6 what the #DB's
    detection sets (§13.1.1.3): BS for a single step, with B3 to B0 kept, and for a breakpoint, B3 to B0 rewritten to
    the enabled breakpoints detected. Bits 15:13 are sticky, and DR7.GD stays, since the processor clears it only for
    a general-detect #DB (§13.1.3.5). The #DB then leaves the pending exceptions, and an exit that cuts its delivery
    short reports it as interrupted, so hv redoes it as a delivery;

  - where the block intercepts #DB, as every child's does, the run reports the #DB without an entry, with the exit
    that the backend's own #DB intercept gives (`Exit::Exception`, vector 1, with DR6's conditions): VMX delivers it
    after its entry, and it exits at once under the exception bitmap's bit 1, so a VMM that intercepts #DB sees the
    step on both backends. DR6 takes what the #DB's detection sets, as it does before AMD's #DB intercept
    (§15.12.2), the #DB leaves the pending exceptions, and the run counts as entered. hv-vp's reflection then plans
    it as an exception, which EVENTINJ delivers. The CVE-2015-8104 guard holds either way: a #DB that a delivery
    raises exits;
  - the NMI window kicks for the #DB as for any planned event, so the guest exits at the #DB handler's first
    instruction, where VMX's NMI-window exit comes, which debug traps outrank (SDM Vol. 3C §29.7, NMI-window exiting,
    and §29.7.3), and the interrupt window's V_IRQ can only be taken after the delivery too. A redelivery after an
    exit that came before the delivery goes without the kick, as for any event, so the run makes progress, and the
    window then waits for that run's exit: an NMI is never lost and never goes ahead of the #DB;
  - with a delivery planned, a redelivery or the VMM's event 0, the backend discards every pending bit, enabled or
    not, as VMX's vectoring entry clears the whole field (§29.7.3), so that none waits for DR7 to enable it later;
  - a breakpoint that DR7 doesn't enable is discarded with nothing planned too: no entry delivers it, and VMX's exit
    clears it (§30.3.4). It goes at the entry, not at the end of the run, which can enter several times: a guest that
    enabled the breakpoint in between would take a #DB that never happened. One difference stays: where a guest exits
    in a MOV SS shadow right after the entry, VMX may keep the bit, and a VMM can read it back;
  - in an interrupt shadow, the entry checks refuse such a #DB (`entry::spec::debug_in_shadow`), so DispatchVp fails and
    the VP keeps its state. The backend can't tell when the #DB comes: where MOV SS made the shadow, VMX's entry holds
    it until after the next instruction, and keeps it over a software event's delivery; where STI did, it delivers the
    #DB at once, or discards it for that delivery (§29.7.3). The view's one shadow bit doesn't say which. This check
    reads the guest's state alone, as the interface asks, so it also refuses the #DB where the next entry wouldn't
    deliver it: before a hardware exception's or INT1's delivery, which would discard it under either shadow, and for a
    stage B VP that's asleep, or that has an INIT latched, which would clear it: DispatchVp's check comes first. Only a
    VMM's SetVpRegisters builds that state: nothing is pending while the guest runs, and hv's completions, which leave
    a single step pending, end the shadow;
  - **A residual:** a #DB that the processor itself holds after MOV SS or POP SS, for a breakpoint on the load, is
    lost where an exit cuts short the delivery of the software interrupt that follows it (CVE-2018-8897's sequence):
    the VMCB doesn't hold it, and the APM doesn't say that it survives the #VMEXIT, so the backend can't see it. VMX
    keeps it in the pending debug exceptions.

## Nested paging

NPT is the interface's second nested-paging format, beside EPT, and reuses what EPT built:
- **The format,** in `hv-paging`: long-mode entries over four levels, as in hv's own tables, since nested walks use
  the host's paging mode. Every nested access is a user access, so every level sets U, and none sets G. The
  accessed and dirty bits are preset, so the processor never writes the tables, as with hv's own. The encoding
  reuses the long-mode format's field definitions, with its own lemmas for the mark, and the walk is proved against
  the NPT walk model.
- **A trait for nested formats,** in `hv-paging` beside the format trait, with EPT and NPT as its instances. It
  gives a page's views: its rights, its memory type, whether the guest's PAT combines with it, and the mark that
  tells a large page's leaves, in bit 11, which both formats leave to software. It also says whether the format can
  override the guest's PAT, and builds a page's attributes from those views. Every instance expresses every set of
  rights that includes read, all five memory types (UC, WC, WT, WP, and WB), and the guest's PAT combining with a
  page; only a format that can override the guest's PAT, as EPT can, expresses the opposite.
- **One table manager:** `hv-ept`'s root and child managers are generic over that trait, and run their tests on
  both formats. They keep EPT's names as aliases, so hv's wiring compiles unchanged. A separate NPT manager would
  have duplicated about 5,000 lines of verified code. The partition table's ports to them become generic over the
  format too ([below](#the-partition-table-over-the-format)), and T4's cache model stays EPT's until the NPT walk and
  ASID models give NPT its own, with ASIDs as the cache's tags.
- **Its meaning,** in `hv-virt`: as for EPT, `hv-virt` uses the nested format's views (`hv-paging`'s `Nested`) and
  their types as they are, and gives them their meaning in hv-spec's terms. A leaf allows reads when it's present,
  writes when it's writable, and execution unless it's no-execute. Its memory type is the entry of hv's PAT that its
  PAT, PCD, and PWT bits select. The guest's PAT, which the VMCB holds, always combines with that type, since NPT
  can't override it.
- **hv's PAT:** an NPT leaf's memory type is an entry of the PAT that hv runs with, so the root's write-combining
  and write-protected types, which come from its MTRRs, need entries that hold them. The power-up default, which hv
  has used so far, holds neither, so hv's PAT gains WC in entry 4 and WP in entry 5. hv's own mappings use only
  entries 0 (WB) and 3 (UC), which a check pins, so they don't change.
- **The root's memory types,** as on EPT: each leaf of the root's identity NPT takes the type that the root's shadow
  MTRRs give its frames, so the runs of one type and the two-step retype of a root MTRR write carry over. Unlike an
  EPT type, an NPT type also combines with the MTRRs that firmware set and hv leaves alone (hv-hwspec's
  `svm::memtype`, with paging on and CR0.CD clear). So firmware's MTRRs cap the cacheability of the root's types:
  memory that they keep uncacheable stays uncacheable, and memory is write-back only where their type is write-back
  too, whatever the root writes, where EPT's type would replace the MTRRs. Until the root writes its MTRRs, which
  under SVM are hv's shadow of the bootstrap processor's at boot, the leaves keep their boot-time types, and the
  root's accesses get bare metal's types, but for its write-combining over WT, WP, or WB memory, which gets WC+
  (hv-paging's `lemma_mtrr_typed`, with hv-hwspec's `lemma_bare_metal`). Below firmware's cap, a root MTRR write
  changes the effective type as on EPT. The kernel doesn't widen types by itself at run time, but an administrator can,
  through /proc/mtrr, and under NPT such a change doesn't reach past firmware's types; KVM on NPT ignores its guests'
  MTRRs altogether.
- **The root's fetch while its MTRRs are off:** Linux turns its MTRRs off on each CPU while it programs them, which
  makes every leaf of the root's NPT uncacheable, and the MSR accesses that it makes meanwhile exit, so the backend
  fetches their bytes then. The root's fetch port reads the root's RAM through hv's write-back direct map under every
  leaf type but write-combining, and hv's read sees what the root's accesses leave. Through an uncacheable leaf, over
  memory that firmware's MTRRs make cacheable, the root's accesses are CD (APM Tables 15-19 and 15-20), which writes
  back any copy newer than memory and invalidates it in every cache before it reaches memory (§7.4); over memory that
  firmware makes uncacheable, hv's read takes that type too. hv's direct map holds the root's RAM write-back anyway,
  so the fetch adds no alias, and §15.25.9 expects a VMM's types and a guest's to differ. hv's read writes nothing,
  so it changes no line's bytes, and once the root turns its MTRRs back on, its accesses find what they would have
  without it. Under a write-combining leaf, the root's write-back accesses would be WC, which doesn't probe the
  caches, so the port refuses those leaves. Two residuals remain ([open points](svm-backend.md#open-points)): the
  root's own write-combining mapping under an uncacheable leaf, and CR0.CD set, under which the APM leaves the L2
  and L3 caches' behavior to the model (§7.6.2), as Linux has it throughout its MTRRs' programming.
- **Firmware's TOP_MEM2 override:** AMD's firmware can make the memory from 4 GiB up to TOP_MEM2 write-back by
  default, in place of the MTRRs' default type, which the variable MTRRs still override (SYSCFG's MtrrTom2En and
  Tom2ForceMemTypeWB; Linux allows for it in `amd_special_default_mtrr`). hv-hwspec's SVM-only `svm::mtrr` adds the
  override over `memtype` (#1540), `hv-ept`'s verified MTRR map, from which the root's leaves take their types, gives
  it (#1543), and the root's NPT hands the map SYSCFG and TOP_MEM2 as the bootstrap processor reads them, for its build
  and the root's MTRR writes alike. hv refuses to build the root's NPT only where the override can't be typed:
  Tom2ForceMemTypeWB without MtrrTom2En, which leaves the type of that memory undefined, or a TOP_MEM2 that hv can't
  read. Before it reads the MTRRs, hv clears SYSCFG's MtrrFixDramModEn on the bootstrap processor where firmware left
  it set, as Linux does, so that the fixed-range MTRRs read as their types alone, and writes no other bit of SYSCFG.
  QEMU and WHPX leave the override off, so the SVM scenarios don't need it, but the manual run on AMD hardware may
  ([open points](svm-backend.md#open-points)).
- **Children's memory types:** a child's leaves are write-back, and the child's PAT always combines with that type
  ([open points](svm-backend.md#open-points)).
- **Width:** the physical-address width, which capability discovery requires to be at least 36 bits, as EPT's is, and of
  which four levels translate at most 48. It caps the frame table (`root::npt_width`), as EPT's does, so hv starts on
  processors with more than 48 bits, such as the EPYC 9004 and 9005 series, which have 52. The root reaches no address
  past it, and its CPUID shows it no more than 48 bits ([CPUID policy](root-partition.md#cpuid-policy)). MMIO that
  firmware puts there is out of its reach, and hv refuses memory there ([what hv
  refuses](../bare-metal.md#what-hv-refuses-on-bare-metal)).
- **Memory encryption** must be off, with one key (SME) or with several (SME-MK). hv-hwspec's model of nested paging
  covers no other host (`svm::npt`), and with SME-MK, the width's top bits hold a key ID, so that each frame has an
  address for every key. So each CPU's capability discovery reads SYSCFG (bits 23 and 26), whatever CPUID says, which
  enumerates the two in different leaves. That covers SEV-SNP too, which SYSCFG takes only with SME (bit 24 with bit
  23, APM Vol. 2 §3.2.1). hv runs no root where firmware turned the encryption on, and the root can't turn it on later,
  since hv drops its writes of SYSCFG. Supporting it takes a model of it first, which the owner approves.
- **Addresses past the walk's reach:** where the CPU has more than 48 physical-address bits, a guest can put addresses
  of up to 52 bits in its own tables, but the nested walk's four levels translate 48. The APM doesn't say what the CPU
  then does, so hv-hwspec's `svm::npt` allows both answers: the access faults, or goes where the address's low 48 bits
  lead. Either way the guest reaches only what hv mapped for it. What hv makes of a fault there depends on what the
  CPU reports:
  - The whole address: hv finds no page there (`hv-ept`'s `lookup_in`), and reports an unmapped one to a child's VMM,
    as for any other address that maps nothing.
  - Only its low 48 bits: hv may find the page that they name, take the fault for a spurious one, and run the guest
    again. That costs only the guest's own time.
  - A reserved bit (EXITINFO1's RSV): hv walks its own tables for the address, finds no entry that sets one, and
    reports an unmapped address to a child's VMM ([exits](exits-and-interrupts.md)).
- **Large pages:** 2 MiB always, and 1 GiB where CPUID reports it. The iTLB-multihit rule is for affected Intel
  CPUs, so NPT keeps its large leaves wherever EPT would split them.

## Tags and invalidation

- **An ASID stands for one nested root.** SVM tags TLB entries by ASID alone, while VMX's also carry the EPT root.
  So the backend gives each ASID on a CPU one VP tag and one nested root: a VP that enters with a nested root other
  than the one that its ASID ran under gets a fresh ASID first. ASIDs thereby refine the interface's tags as VPIDs
  with EPT roots do, and partitions stay isolated by the backend itself, beside hv's rule of flushing before it runs
  a VP that isn't the last one on a CPU.
- **Fresh ASIDs instead of flushes by ASID,** as KVM does on CPUs without them. A flush gives the tags that it names
  fresh ASIDs on its CPU, at their next VMRUN: a partition's flush, the ASIDs that ran under its nested root; a VP's,
  its ASID. A retired ASID's translations stay in the TLB, but no VMRUN uses it until the CPU has flushed every ASID
  (TLB_CONTROL 1). That happens when the CPU runs out of ASIDs, which starts a new generation, and for a flush of
  everything. A CPU hands out at most 255 ASIDs per generation, whatever its ASID count, so a small table records
  exactly what each one stands for; the cost is a flush of every ASID per 255 fresh ones.
- **A change of a guest's paging registers takes a fresh ASID too,** where hv must flush for it: VMRUN loads CR0, CR3,
  CR4, and EFER without flushing. The APM has a VMM flush where it changes CR0's PG, CD, NW, or WP, CR3, CR4's PGE,
  PAE, or PSE, or EFER's NXE, LMA, or LME (§15.16), and a processor also flushes where a MOV sets CR4.PKE or clears
  CR4.PCIDE (§5.5.3). The block gives up its ASID with the change itself (`Block::write`), so it holds whoever makes
  the change: the backend as it completes a guest's write, `hv-vp`, the VMM, or an INIT. A guest that toggles CR4.PGE
  to flush thus takes one ASID a toggle. Linux does that only on CPUs without INVPCID.
- **The deferral is sound** only because nothing runs in a guest ASID before the CPU's next VMRUN. The backend's
  flush states and proves it, so a later path into a guest can't break it silently. hv's own translations aren't in
  a guest ASID and are flushed as today.
- **Steps:** the backend's first flush, of any kind, is a flush of every ASID at the CPU's next VMRUN; fresh ASIDs
  then replace it for the flushes of a partition or a VP. TCG flushes its TLB at every VMRUN, so CI sees no
  difference.
- **T4:** the processor's cached tags stay exact: an entry adds the block's nested root, and a flush removes what it
  names, since no VMRUN uses a retired ASID before the CPU flushes every ASID. The model of ASIDs and TLB_CONTROL
  shows it.

## The partition table over the format

The partition table changes the managers' tables through two ports, one for a child's address space and one for the
root's identity tables. Their contracts carry T4's histories: the memories that each change leaves, which hardware may
walk meanwhile, and what each of them translates. The root's identity NPT needs the ports generic over the nested
format, which they are (#1536, #1537, #1553, #1556), in this shape:
- **Each port names its format.** A port's tables have one nested format, and its contracts state the walks that each
  of its memories allows in that format's terms. hv's wiring names EPT under VMX and NPT under SVM.
- **The link to the processor moves into the format.** The ports stop naming a processor's translation. Each says
  instead, in the table engine's terms, that what a walk of one of its memories finds is what that memory holds: the
  frame of each address in the page, with the format's rights for the page. The step from what a processor translates
  to that walk belongs to the format, in `hv-paging`, which proves each format's walk against the processor's walk
  model: EPT's today, and NPT's once the NPT walk model exists. T4's cache model joins the two steps, and the
  managers' adapters forward only software facts.
- **What the calls prove for T4 holds in any format.** Each call keeps facts about histories:
  - each partition's history follows the table engine's discipline from the memory at which each of its generations
    began;
  - a table leaves an address space only through an unmap, which begins a generation after it;
  - the table then waits in the quarantine until the invalidation that follows the unmap releases it.

  Each partition's facts are stated in its own tables' format, so the calls' proofs need no rule that the root's and
  the children's formats agree, and they verify for EPT and NPT alike. The root's identity NPT can then be built and
  verified against the ports before the cache model covers NPT.
- **The cache model waits for the processor models.** What the run loop proves of the CPUs' caches, through each
  hold of the table's lock and from the run loop's start, rests on a processor's cache model: the translations that a
  CPU caches, the pointer that names a root, and the tags that a flush drops. It stays EPT's until the NPT walk and
  ASID models exist. It then becomes generic over each backend's model of its processor, with an ASID's nested root
  as a translation's tag ([tags](#tags-and-invalidation)). One model covers all of a CPU's partitions, the root and
  the children, so that's where their formats must be one, as they are with one backend per machine. The root runs
  under SVM only once the cache model covers it ([open points](svm-backend.md#open-points)).
- **What stays:** the DispatchVp chain's interfaces, the calls' contracts, and everything proved for EPT. hv's adapters
  forward the software statement where they forwarded the link to the processor. Both are generic over the format:
  the root's EPT and NPT share the root's (`RootSpace<F>`), and the children's (`Space<F>`), with what differs by
  backend from `ChildFormat`: the width from the backend's shared capabilities, whether the child's PAT applies (EPT:
  where the processor self-snoops; NPT: always, since NPT can't override it), and whether a large page may be one
  2 MiB leaf (EPT: where every CPU allows it, `vmx::large_leaves`; NPT: always).

## T4's cache model over the backends

What the run loop proves of the CPUs' caches (T4's O1, `hv-partition`'s `o1`) reads a processor's cache through a few
facts, which `hv-paging`'s EPT cache states over hv-hwspec's TLB model today. Each backend states them over its own
processor model, and `o1` takes them from a cache model generic over the backend, as the ports take their format:
- **What a CPU may use for a nested root (`under`).** VMX: the guest-physical and combined mappings tagged with the
  root's EPTRTA. SVM: the nested and guest-linear mappings tagged with an ASID that stands for a block with that
  nested root, in the CPU's current generation, once the CPU has flushed every ASID in it (hv-svm's ASID pool, whose
  proof gives `under`, root-vmx).
- **Fills** happen only while the CPU runs a guest, under the root that it entered with: VMX's `tlb_fill` with the
  VMCS's EPT pointer; SVM's `npt_may_cache` and `linear_may_cache` with the VMCB's N_CR3, under the ASID that
  `assign` gave, which stands for that root. So a fill grows only `under` of the root that the CPU runs. A nested
  mapping comes from a walk of that root's current memory, or one that resumes below a cached entry, in which the
  tables that an unmap dropped read as not present (`dead_ok`); a combined or guest-linear mapping may also come
  through a nested mapping that the CPU cached earlier, so it reaches what a memory since the CPU's flush of the root
  translates, as `tlb_ok` says for EPT today.
- **Evictions** and exits only shrink `under`.
- **While the guest runs,** its context's tags stand for its root (`current`): hv's entry into the guest makes them
  stand (`enters`, SVM's take, `assign` and VMRUN), and the guest's fills and the processor's own evictions (`drops`)
  keep them so up to the exit. hv's steps between an exit and the next entry may not: under SVM, a stored flush
  request leaves no ASID standing until the next entry takes it, and no guest runs meanwhile. So fills and uses take
  `current` as a premise, and under VMX, whose tags are the roots, it always holds. Under SVM, what's under a root is
  settled only while the pool and the processor's caches agree (`Caches::inv`), so NPT's `tagged` carries that, which
  every CPU's cache meets (`tags_paired`), and an entry and a flush take a tagged cache.
- **Flushes** empty `under` of the roots that they name. VMX's INVEPT does at once. Under SVM, `under` empties at once
  too. A partition's flush retires the ASIDs that stand for its nested root: their mappings may stay cached, but no
  VMRUN uses those ASIDs again before the CPU flushes every ASID. A flush of everything starts a new generation, whose
  first VMRUN flushes every ASID (TLB_CONTROL 1), and nothing runs in a guest ASID before it
  ([tags](#tags-and-invalidation)).
- **Uses** stay within what the root's memories since the CPU's flush translate, whether they walk or hit the cache. A
  CPU running a guest may translate a guest-physical address by walking the root's current memory, or through a nested
  mapping in `under` of that root (`used`). The model puts such a translation in some memory since the flush
  (`lemma_used`, which is `lemma_translate` for EPT today). It also places each guest-linear mapping under the root
  (`linear`, VMX's combined mappings) on the frame of such a translation, with permissions within that translation's
  (`lemma_linear`). So `o1`'s reads (`o1_read`) cover everything that a CPU may use.
- **Writes** by a guest go through a used translation or a linear mapping that allows them (`may_write`). That
  includes the processor's accessed and dirty updates to the guest's own page tables (#1454). The model also carries
  the processor's own writes to the tables that it walks:
  - AMD's nested walks, from N_CR3 or resumed below a cached link, set the accessed and dirty bits of the NPT
    entries that they read (#1361, hv-hwspec's `npt_walk_may_write`). hv's tables already set them (#1427), and a
    dropped table's entries aren't present, so those writes change nothing (`npt::cache::lemma_walk_write`).
  - EPT's walks write nothing, since hv leaves EPT's accessed and dirty flags off (EPTP bit 6, hv-hwspec's `ept`).

  The model names the hardware relation of one such write (`writes`): hv-hwspec's `guest_writes` under VMX, and under
  SVM, word by word, `svm_may_access`'s writes or `npt_walk_may_write`. Each word that one changes is one that
  `may_write` or `walk_write` allows (`lemma_writes`). And what a guest may write reads physical memory only through
  hv's tables: two physical memories that hold the current memory and read the dropped tables as not present let it
  write the same frames (`lemma_may_write_kept`, which is `lemma_translate_kept` under each root), so a run of writes
  that miss the tables is judged against the memory before it. hv-partition does so over a trace of such writes
  (`cpus_wrote`, `lemma_cpus_wrote`), and `lemma_system_writes` takes a trace whose steps are such writes, devices'
  writes, or writes that miss every table (`memory_steps`). That memory changes in no other way while no CPU holds the
  partition table's lock is trusted (docs/TRUSTED.md, hv's run loop through a hold, its clause (5)).

The invalidation protocol's steps keep their meaning. Each CPU's part of the protocol keeps the nested root that it
took for each partition, the root of the block that it enters the partition with, under which its proofs show the
processor caches the partition's translations alone. A CPU's own flush of a partition before it enters it names
that root, and a purge, which another CPU asks for by NMI, flushes every partition that the CPU caches
(`shootdown`'s `OwnTlb`):
- **VMX:** INVEPT single-context with that root's pointer for a partition's flush, or all-context where the processor
  refuses that, and all-context for a purge, in hv or in the NMI.
- **SVM:** a store of a request for a flush of every ASID in the CPU's flush cell (#1828), since the NMI can't touch
  the pool, which hv may be using when it comes. Only the CPU itself stores its own request. Before each VMRUN, a
  re-entry's included, the CPU takes the request with GIF clear, before its `assign` (`Cpu::take_flush_request`,
  #1591), and a pending request flushes every ASID. From the store to the take, the CPU runs no guest, so T4 takes
  the flush at the store, with `under` empty while a request is pending. `Processor::flush`, which hv's other flushes
  call while the CPU is in hv, retires the ASIDs of the roots that it names through the pool at once (`Cpu::flush`),
  as the flushes above say.

A VMRUN that GIF held the NMI back for may deliver an injected event through the old translations, but before the
#VMEXIT that lets the NMI in, and so before the acknowledgment. Every guest intercepts NMIs.

Steps, paging-ept's unless named:
1. **The cache model as an interface,** in `hv-paging`, with EPT's instance from today's EPT cache over hv-hwspec's
   TLB model. `o1` states each CPU's invariant and the hold's traces over `under` and the steps above, still bound to
   EPT, with no change to the proofs in substance.
2. **`o1`'s run-loop side generic over the model,** lifting the bound to EPT from step 3a of the ports (#1553) in the
   CPUs' invariants, the hold's traces, and `system_ok`. One model covers all of a CPU's partitions, so the ports'
   formats are the model's.
   - **2b. The uses and writes above join the interface,** with EPT's instance from its facts on main. Then `o1`'s
     read side (`used`, `o1_read`, guests' writes) and the run loop's start, where no CPU caches anything
     (`tagged(s, |r| false)`), are generic too, and step 3 only supplies NPT's facts.
3. **NPT's instance,** over hv-hwspec's ASID model (#1376) and the NPT walk's link (#1427), with `under` from the
   pool's proof (root-vmx): hv-svm's `asid::cache::NptCache`, with hv-paging's `npt::cache` on what stands for each
   root, and hv's flushes and entries as the pool's relations (`Caches::flushes`, `Caches::enters`).
4. **hv's shootdown over SVM:** the protocol's flushes and the NMI's purge as each CPU's flush request (#1828), and
   the TRUSTED rows, where "hv's caches through a hold" gains SVM's clauses, which lift the root NPT's deposit
   refusal (#1869).

Steps 1, 2 and 2b need no SVM hardware model, so they landed first. Step 3 is on main (#1855), and so is step 4's
code (#1828). Its rows, and the lift of the root NPT's deposit refusal (#1869), are on main too (#1918).

Related: [the SVM backend](svm-backend.md), [capabilities, control blocks, and exits](svm-control-blocks.md),
[virtualization interface](virtualization-interface.md), [memory](memory.md), [verification](verification.md).

