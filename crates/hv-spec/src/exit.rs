// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VM exits (§4.6, and the root's intercepts of §4.3) and event injection.
use vstd::prelude::*;

use crate::prim::*;
#[cfg(verus_only)]
use crate::state::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// What the VMCS reports about an exit beyond its `Exit`, as hv-hwspec models it. hv's handling
/// of an exit may depend on it: a control-register access on the register and direction in its
/// qualification, for example, and every emulated instruction on its length.
pub struct ExitInfo {
    /// The basic exit reason.
    pub reason: nat,
    pub qualification: nat,
    pub instruction_length: nat,
    pub instruction_info: nat,
    /// For an exit on an exception or an interrupt, which one it is (the VM-exit interruption
    /// information), and the exception's error code, if it has one.
    pub interruption_info: nat,
    pub interruption_error_code: nat,
    /// For an exit during the delivery of an event, that event and its error code (the
    /// IDT-vectoring information). hv reflects an exception that interrupted a delivery as the
    /// processor would combine the two: an exception during a double fault's delivery combines into
    /// a triple fault, which hv reports as `Exit::TripleFault`. An event that a forwarded exit
    /// interrupted waits as the VP's pending interruption (`saved`).
    pub idt_vectoring_info: nat,
    pub idt_vectoring_error_code: nat,
    /// For an EPT violation, the guest-physical address that the access used, whose frame is
    /// `Exit::Mmio`'s `gfn`. The exit message carries it, byte offset included.
    pub guest_physical_address: nat,
    /// For an EPT violation, the guest-linear address that the access used, when the
    /// qualification says that it's valid. The exit message carries it, so that the VMM walks the
    /// child's page tables from it.
    pub guest_linear_address: nat,
}

/// A VM exit of the VP that a CPU runs. A triple fault of the root, or an INIT at its bootstrap
/// processor, resets the platform (§4.3), which ends the system, so neither has a step.
pub enum Exit {
    /// CPUID, for `leaf` and `subleaf`, answered with `cpuid_result`.
    Cpuid { leaf: nat, subleaf: nat },
    Xsetbv,
    /// A control-register access.
    CrAccess,
    /// An access to an MSR that the partition's policy covers.
    Msr { msr: nat },
    /// A VMX instruction: hv injects #UD.
    VmxInstruction,
    /// The VMX preemption timer.
    PreemptionTimer,
    /// One of the root's other intercepts (§4.3, §4.7): MTRR accesses, microcode loads
    /// (blocked), ACPI sleep requests (refused), GETSEC, INVD, the hidden COM1 ports, ICR writes,
    /// which hv emulates, accesses to frames that hv keeps, and the HLT, MWAIT, and MONITOR exits
    /// that nested VMX forces (hv resumes the root halted, and hides MONITOR and MWAIT), plus PAUSE
    /// and WBINVD where enabled.
    RootIntercept,
    /// Any other exit that hv handles itself. At a child: MONITOR, MWAIT, and GETSEC, which CPUID
    /// hides, so they get #UD; RDPMC, which gets #GP, since children have no PMU; and INVD,
    /// WBINVD, and PAUSE (the root's are `RootIntercept`). At the root or a child: the exceptions
    /// that hv intercepts and reflects (#AC and #DB, against the benign-exception denial of
    /// service, and #MC).
    Local,
    /// INIT, at a root VP other than root VP 0, which runs on the bootstrap processor (§4.2). INIT
    /// and SIPI are hv-level signals on every platform: hv delivers them when it emulates the
    /// root's ICR writes, and parks APs itself instead of relying on the wait-for-SIPI activity
    /// state, which nested VMX lacks.
    Init,
    /// SIPI, at a root VP that waits for one, also delivered by hv's ICR emulation.
    Sipi { vector: nat },
    /// A physical interrupt while a child runs: the CPU returns to the root, which takes the
    /// interrupt when it re-enables interrupts (§4.4).
    ExternalInterrupt,
    /// An NMI while a child runs: the CPU returns to the root, and hv then handles the NMI, or
    /// re-injects it into the root if no mailbox explains it (`env::platform_nmi`, §4.3). At the
    /// root, hv handles NMIs without an exit step.
    Nmi,
    /// A child's triple fault, reported to the VMM.
    TripleFault,
    /// Port I/O, forwarded to the VMM with the instruction bytes that hv fetched through the guest
    /// page-table walker for a string instruction (INS, OUTS), as for MMIO; empty for the others.
    PortIo { insn: Seq<u8> },
    /// An access to a guest frame that the child's address space doesn't translate with the
    /// rights the access needs (MMIO), forwarded with the instruction bytes that hv fetched
    /// through the guest page-table walker.
    Mmio { gfn: Gfn, access: Perms, insn: Seq<u8> },
    /// An access to an MSR that the policy doesn't cover, such as Hyper-V's synthetic MSRs,
    /// forwarded.
    UnknownMsr { msr: nat },
    /// VMCALL other than a hypercall: a child's, which is a Hyper-V hypercall that hv forwards to
    /// its VMM (OpenVMM's hv1 emulator), or one from the root outside CPL 0, such as from its user
    /// mode, which gets #UD. Only the root's kernel calls hv (`hypercall::hypercall`).
    Vmcall,
    /// HLT, which hv completes and forwards.
    Hlt,
    /// An interrupt or NMI window that the child's VMM asked for opened: the CPU returns to the
    /// root, with an interruption-deliverable message (§4.6, stage A). Windows that hv opens for
    /// the events it injects itself are part of `inject`.
    Deliverable,
    /// hv returns a child's CPU to the root on its own, right after an exit that it handled (owner
    /// decision). It does so after it reflects an exception whose exit interrupted another event
    /// delivery, and after 64 consecutive exits that it handled itself, so a child can never pin
    /// a CPU in hv. `info` is the VMCS's report of that exit. The child's state stays as hv left
    /// it: the reflected exception, and any event whose delivery it cut short, wait in the VP's
    /// registers (the ABI's pending-interruption state, which that exit's `handled_effect` set)
    /// until the VMM dispatches the VP again.
    Yield,
}

/// The effect of an exit that hv handles: a function of the exit, what the VMCS reports about it,
/// the VP's own state, which includes what CPUID reports to it (`cpuid`, from `cpuid_view`), and
/// its partition's MSR policy only (T6). CPUID says which features the VP has, and so which writes
/// hv accepts, such as the XCR0 bits that XSETBV may set. For a VMX instruction, and for the
/// root's VMCALL outside CPL 0, it injects #UD. root-vmx and world-switch define it against
/// hv-hwspec.
#[verifier::opaque]
pub open spec fn handled_effect(
    exit: Exit,
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
    policy: Policy,
) -> Regs {
    arbitrary::<
        spec_fn(Exit, ExitInfo, Regs, spec_fn(nat, nat) -> (nat, nat, nat, nat), Policy) -> Regs,
    >()(exit, info, regs, cpuid, policy)
}

/// The hypervisor CPUID range, 0x4000_0000 to 0x4FFF_FFFF, which holds hv's discovery leaves.
pub open spec fn hypervisor_leaf(leaf: nat) -> bool {
    0x4000_0000 <= leaf < 0x5000_0000
}

/// hv's discovery leaves (§4.8): its vendor signature, version, features, and privileges, and
/// values of the platform that hv set up at boot, such as the TSC's frequency and the partition
/// cap. hv-abi-v0 defines them.
#[verifier::opaque]
pub open spec fn discovery(platform: Platform, leaf: nat, subleaf: nat) -> (nat, nat, nat, nat) {
    arbitrary::<spec_fn(Platform, nat, nat) -> (nat, nat, nat, nat)>()(platform, leaf, subleaf)
}

/// What CPUID reports to the root VP on `cpu` outside the hypervisor range (§4.3): the CPU's own
/// results, without VMX, the hypervisor bit, and the features hv can't support. root-vmx defines
/// it.
#[verifier::opaque]
pub open spec fn root_cpuid(cpu: CpuId, leaf: nat, subleaf: nat) -> (nat, nat, nat, nat) {
    arbitrary::<spec_fn(CpuId, nat, nat) -> (nat, nat, nat, nat)>()(cpu, leaf, subleaf)
}

/// `base`, CPUID's results for `leaf` and `subleaf`, with the bits that reflect the VP's state
/// `regs` as a processor reports them: OSXSAVE from CR4, the XSAVE area sizes in leaf 0Dh from
/// XCR0 and IA32_XSS, and the like. hv-abi-v0 and root-vmx define it.
#[verifier::opaque]
pub open spec fn cpuid_dynamic(base: (nat, nat, nat, nat), regs: Regs, leaf: nat, subleaf: nat) -> (
    nat,
    nat,
    nat,
    nat,
) {
    arbitrary::<spec_fn((nat, nat, nat, nat), Regs, nat, nat) -> (nat, nat, nat, nat)>()(
        base,
        regs,
        leaf,
        subleaf,
    )
}

/// CPUID's results (EAX, EBX, ECX, EDX) for VP `v`. The root gets hv's discovery leaves in the
/// hypervisor range, and elsewhere its CPU's own results minus what hv hides. A child VP gets what
/// its CPUID table, which its VMM sets, holds for the leaf and subleaf, or else for the leaf and
/// any subleaf, the hypervisor range included, and zeros where the table is silent. So hv's
/// discovery leaves are the root's alone. Either way, the bits that reflect the VP's state come
/// from its registers.
pub open spec fn cpuid_result(s: State, v: VpRef, leaf: nat, subleaf: nat) -> (nat, nat, nat, nat) {
    let table = s.vp(v).cpuid;
    let exact = CpuidKey { leaf, subleaf: Some(subleaf) };
    let any = CpuidKey { leaf, subleaf: None };
    let base = if v.partition == ROOT {
        if hypervisor_leaf(leaf) {
            discovery(s.platform, leaf, subleaf)
        } else {
            root_cpuid(v.index, leaf, subleaf)
        }
    } else if table.contains_key(exact) {
        table[exact]
    } else if table.contains_key(any) {
        table[any]
    } else {
        (0, 0, 0, 0)
    };
    cpuid_dynamic(base, s.vp(v).regs, leaf, subleaf)
}

/// A VP's state after CPUID returns `result`: EAX to EDX hold it, and RIP is past the
/// instruction, whose length `info` reports.
#[verifier::opaque]
pub open spec fn cpuid_return(regs: Regs, result: (nat, nat, nat, nat), info: ExitInfo) -> Regs {
    arbitrary::<spec_fn(Regs, (nat, nat, nat, nat), ExitInfo) -> Regs>()(regs, result, info)
}

/// A VP's state after INIT, which resets most of it (§4.2).
#[verifier::opaque]
pub open spec fn init_state(regs: Regs) -> Regs {
    arbitrary::<spec_fn(Regs) -> Regs>()(regs)
}

/// A VP's state after a SIPI with `vector`: real mode, at the vector's page.
#[verifier::opaque]
pub open spec fn sipi_state(regs: Regs, vector: nat) -> Regs {
    arbitrary::<spec_fn(Regs, nat) -> Regs>()(regs, vector)
}

/// Whether a VP with registers `regs` and activity `activity` can take event `e` now: an
/// interrupt once RFLAGS.IF is set and no interrupt shadow blocks it, an NMI once NMIs aren't
/// blocked. Until then, the event stays pending (§4.6). virt-arch-abstraction and world-switch
/// define it.
#[verifier::opaque]
pub open spec fn can_take(regs: Regs, activity: Activity, e: Event) -> bool {
    arbitrary::<spec_fn(Regs, Activity, Event) -> bool>()(regs, activity, e)
}

/// A VP's state after hv injects event `e` into it.
#[verifier::opaque]
pub open spec fn injected(regs: Regs, e: Event) -> Regs {
    arbitrary::<spec_fn(Regs, Event) -> Regs>()(regs, e)
}

/// The root VP's state as DispatchVp returns: its own state plus the exit message of child VP
/// `vp`, from `exit` and what the VMCS reports about it, `info`, with RIP past its VMCALL, `len`
/// bytes long. The message names the VP, and may carry its state `child`, since the root is the
/// VMM (§4.3, §4.6). hv-abi-v0 defines the message and the run page.
#[verifier::opaque]
pub open spec fn dispatch_return(
    root: Regs,
    vp: VpRef,
    exit: Exit,
    info: ExitInfo,
    child: Regs,
    len: nat,
) -> Regs {
    arbitrary::<spec_fn(Regs, VpRef, Exit, ExitInfo, Regs, nat) -> Regs>()(
        root,
        vp,
        exit,
        info,
        child,
        len,
    )
}

/// The VP that CPU `cpu` runs takes `exit`, which the VMCS reports with `info`.
pub open spec fn exit(pre: State, post: State, cpu: CpuId, exit: Exit, info: ExitInfo) -> bool {
    let v = pre.running(cpu);
    let policy = pre.partitions[v.partition].policy;
    let a = pre.aspace(v.partition);
    &&& pre.cpus.contains_key(cpu)
    &&& match exit {
        Exit::Cpuid { leaf, subleaf } => {
            let result = cpuid_result(pre, v, leaf, subleaf);
            post == pre.with_vp(
                v,
                Vp { regs: cpuid_return(pre.vp(v).regs, result, info), ..pre.vp(v) },
            )
        },
        Exit::Msr { msr } => policy.msrs.contains(msr) && post == handled(pre, v, exit, info),
        Exit::RootIntercept => v.partition == ROOT && post == handled(pre, v, exit, info),
        Exit::Init => {
            &&& v.partition == ROOT
            &&& v.index != 0
            &&& post == pre.with_vp(
                v,
                Vp {
                    regs: init_state(pre.vp(v).regs),
                    activity: Activity::WaitForSipi,
                    ..pre.vp(v)
                },
            )
        },
        Exit::Sipi { vector } => {
            &&& v.partition == ROOT
            &&& pre.vp(v).activity is WaitForSipi
            &&& post == pre.with_vp(
                v,
                Vp {
                    regs: sipi_state(pre.vp(v).regs, vector),
                    activity: Activity::Active,
                    ..pre.vp(v)
                },
            )
        },
        Exit::Mmio { gfn, access, insn: _ } => {
            &&& v.partition != ROOT
            &&& !(a.contains_key(gfn) && access.within(a[gfn].perms))
            &&& post == to_root(pre, cpu, exit, info)
        },
        Exit::UnknownMsr { msr } => {
            &&& v.partition != ROOT
            &&& !policy.msrs.contains(msr)
            &&& post == to_root(pre, cpu, exit, info)
        },
        Exit::ExternalInterrupt => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::Nmi => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::TripleFault => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::PortIo { insn: _ } => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::Vmcall => if v.partition == ROOT {
            crate::hypercall::cpl(pre.vp(v).regs) != 0 && post == handled(pre, v, exit, info)
        } else {
            post == to_root(pre, cpu, exit, info)
        },
        Exit::Hlt => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::Deliverable => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::Yield => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        _ => post == handled(pre, v, exit, info),
    }
}

/// hv handles an exit of VP `v`, which keeps running: only `v`'s own state changes.
pub open spec fn handled(s: State, v: VpRef, exit: Exit, info: ExitInfo) -> State {
    let policy = s.partitions[v.partition].policy;
    let regs = handled_effect(exit, info, s.vp(v).regs, cpuid_view(s, v), policy);
    s.with_vp(v, Vp { regs, ..s.vp(v) })
}

/// What CPUID reports to VP `v` in `s`, by leaf and subleaf (`cpuid_result`).
pub open spec fn cpuid_view(s: State, v: VpRef) -> spec_fn(nat, nat) -> (nat, nat, nat, nat) {
    |leaf: nat, subleaf: nat| cpuid_result(s, v, leaf, subleaf)
}

/// A child VP's state as hv saves it when the VP's CPU returns to the root after `exit`, which the
/// VMCS reports with `info`. An event whose delivery the exit interrupted (`info`'s IDT-vectoring
/// information) becomes the VP's pending interruption, which hv delivers again at the VP's next
/// entry, so the event isn't lost and the VMM sees it. hv completes a HLT: RIP past the
/// instruction, whose length `info` reports, and no STI blocking, so the VP doesn't execute it
/// again when the VMM dispatches it after a wakeup (§4.6). world-switch defines it.
#[verifier::opaque]
pub open spec fn saved(exit: Exit, regs: Regs, info: ExitInfo) -> Regs {
    arbitrary::<spec_fn(Exit, Regs, ExitInfo) -> Regs>()(exit, regs, info)
}

/// The child VP on `cpu` stops, and the CPU returns to its root VP, which resumes from
/// DispatchVp with the exit message, past the VMCALL whose length the CPU kept (§4.4, §4.6). hv
/// saves the VP's state (`saved`), except after a yield, which keeps the state that the handled
/// exit left, and a triple fault shuts the VP down. Entering the root, the CPU flushes the root's
/// translations if its flushed generation is behind, since a deposit may have run meanwhile.
pub open spec fn to_root(s: State, cpu: CpuId, exit: Exit, info: ExitInfo) -> State {
    let v = s.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    let len = s.cpus[cpu].mode->vmcall_len;
    let activity = if exit is TripleFault {
        Activity::Shutdown
    } else {
        s.vp(v).activity
    };
    let regs = if exit is Yield {
        s.vp(v).regs
    } else {
        saved(exit, s.vp(v).regs, info)
    };
    let stopped = s.with_vp(v, Vp { run: RunState::Idle, activity, regs, ..s.vp(v) });
    let resumed = stopped.with_vp(
        r,
        Vp { regs: dispatch_return(s.vp(r).regs, v, exit, info, regs, len), ..s.vp(r) },
    );
    let back = Cpu { mode: CpuMode::Root, ..s.cpus[cpu] };
    State { cpus: s.cpus.insert(cpu, back.catch_up(ROOT, s.partitions[ROOT].ept_gen)), ..resumed }
}

/// hv injects a pending event into the VP that CPU `cpu` runs, as hv enters the VP or at an
/// interrupt or NMI window (§4.6): of the pending events that the VP can take now, one that comes
/// first in hv's order (`first`). The others stay pending.
pub open spec fn inject(pre: State, post: State, cpu: CpuId, e: Event) -> bool {
    let v = pre.running(cpu);
    &&& pre.cpus.contains_key(cpu)
    &&& pre.vp(v).events.contains(e)
    &&& can_take(pre.vp(v).regs, pre.vp(v).activity, e)
    &&& first(pre.vp(v), e)
    &&& post == pre.with_vp(
        v,
        Vp { regs: injected(pre.vp(v).regs, e), events: pre.vp(v).events.remove(e), ..pre.vp(v) },
    )
}

/// Event `f` comes before `e` in the order in which hv injects a VP's pending events, the ABI's:
/// an NMI (vector 2) first, then the fixed interrupts by vector, the highest first. The model
/// doesn't bound vectors, so the NMI test comes before any vectors are compared: no vector
/// outranks an NMI.
pub open spec fn outranks(f: Event, e: Event) -> bool {
    if e.vector == 2 {
        false
    } else {
        f.vector == 2 || f.vector > e.vector
    }
}

/// No event pending at VP `vp` that it can take now outranks `e`.
pub open spec fn first(vp: Vp, e: Event) -> bool {
    forall|f: Event| #[trigger]
        vp.events.contains(f) && can_take(vp.regs, vp.activity, f) ==> !outranks(f, e)
}

} // verus!
