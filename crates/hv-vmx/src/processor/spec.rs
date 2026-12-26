// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the VM-entry checks make of a guest's view (`Processor::accepts`) and of the controls that
//! a block enters with (`Processor::controls_ok`), so that a canonical block's validity splits into
//! the two (`Processor::lemma_valid_splits`, T7); what every `Cpu` keeps (`cpu_ok`), so that
//! the control checks pass for every block whose controls hv keeps well formed
//! (`Processor::lemma_controls_ok`); the APIC features that a block's controls leave off
//! (`apic_unvirtualized`); and what an entry's last step hands back (`concluded`).

use hv_hwspec::regs::Reg as HwReg;
use hv_hwspec::vmx::caps::VmxCaps;
use hv_hwspec::vmx::controls::{VmcsControls, controls_modeled, controls_ok};
use hv_hwspec::vmx::entry::vm_entry_checks_pass;
use hv_hwspec::vmx::guest::{Segment as Descriptor, VmcsGuest, guest_modeled, guest_state_ok};
use hv_hwspec::vmx::host::{VmcsHost, host_state_ok};
use hv_spec::exit as model;
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::Placement;
use hv_virt::caps::{Caps as Shared, Intercepts};
use hv_virt::event::Injection;
use hv_virt::event::spec::len_fits;
use hv_virt::exit::spec::{fits, unfit};
use hv_virt::exit::{CrOp, Exit, ExitInfo, GivenUp};
use hv_virt::guest::spec::{Guest, GuestState, ran};
use hv_virt::guest::{Activity, Reg, Segment};
use vstd::prelude::*;

use crate::block::Block;
use crate::block::spec::{canonical_guest, soft_same};
use crate::caps::spec::requirements_met;
use crate::cpu::Cpu;
use crate::cpu::spec::switch;
use crate::exits::declined;
use crate::offer::spec::offer;
use crate::processor::Gave;
use crate::run;
use crate::run::Run;
use crate::run::fields::{self, due, kept};
use crate::run::soft_spec::{Own, SPEC_CTRL, own, put_back, ran as soft_ran, waits};
use crate::vmcs::spec::{adopted, transitions_switch};
use crate::vmcs::{Checked, Unchecked, Vmcs};

verus! {

/// Host state `h` passes the VM-entry checks on a processor with capabilities `caps`, with the
/// controls that hv's entries use there: the host checks read only the exit controls, which those
/// take from the processor and hv alone (`vmcs::spec::adopted`), whatever the block.
pub open spec fn host_ok(caps: VmxCaps, h: VmcsHost) -> bool {
    host_state_ok(caps, adopted(caps, arbitrary(), 0, 0, arbitrary()), h)
}

/// What every `Cpu` keeps (`Cpu::inv`): its capabilities meet hv's requirements; the capabilities
/// that hv-virt sees allow only intercepts that its own offer allows (with `keyid_bits` of a
/// physical address for the key ID, no fewer than TDX reserves, and under another hypervisor if
/// `hypervisor`), with no wider physical addresses and no more VP tags (`Cpu::share`); and its host
/// state passes the VM-entry checks (`host_ok`).
pub open spec fn cpu_ok(
    caps: VmxCaps,
    keyid_bits: u64,
    hypervisor: bool,
    shared: Shared,
    host: VmcsHost,
) -> bool {
    let own = offer(caps, keyid_bits, hypervisor);
    &&& requirements_met(caps)
    &&& caps.tme_keyid_bits <= keyid_bits
    &&& forall|x: Intercepts| #[trigger] shared.allows(x) ==> own.allows(x)
    &&& shared.phys_width <= own.phys_width
    &&& shared.max_vp_tag <= own.max_vp_tag
    &&& host_ok(caps, host)
}

/// Controls `c` without what `Processor::controls_ok` sets aside: the injection and the windows,
/// which the guest's blocking decides, and the IA-32e mode control, which its EFER does.
pub open spec fn plain(c: VmcsControls) -> VmcsControls {
    VmcsControls {
        proc1: c.proc1 & !0x40_0004,
        entry: c.entry & !0x200,
        event: 0,
        event_error_code: 0,
        entry_instruction_length: 0,
        ..c
    }
}

/// The checks on controls `c`, as a block with no injection enters with them, and on host state
/// `h`, on a processor with capabilities `caps` (`Processor::controls_ok`).
pub open spec fn controls_pass(caps: VmxCaps, c: VmcsControls, h: VmcsHost) -> bool {
    controls_modeled(c) && controls_ok(caps, c, 0) && host_state_ok(caps, c, h)
}

/// Controls `c` leave every APIC feature off (`Processor::apic_unvirtualized`): "process posted
/// interrupts" (pin-based bit 7); "activate tertiary controls", without which IPI virtualization
/// is off, and "use TPR shadow" (primary bits 17 and 21); and, of the secondary controls in effect,
/// "virtualize APIC accesses", "virtualize x2APIC mode", "APIC-register virtualization", and
/// "virtual-interrupt delivery" (bits 0, 4, 8, and 9).
pub open spec fn apic_unvirtualized(c: VmcsControls) -> bool {
    &&& c.pin as u64 & 0x80 == 0
    &&& c.proc1 as u64 & 0x22_0000 == 0
    &&& c.proc2_in_effect() & 0x311 == 0
}

/// The access rights that `view::access_rights` makes of attributes `a`: unusable if the segment
/// isn't present.
pub open spec fn access_rights(a: u64) -> u32 {
    if a & 0x80 == 0 {
        (a as u32) | 0x1_0000
    } else {
        a as u32
    }
}

/// The activity state of activity `a` (`view::activity_state`).
pub open spec fn activity_state(a: Activity) -> u32 {
    match a {
        Activity::Active => 0,
        Activity::Halted => 1,
        Activity::Shutdown => 2,
        Activity::WaitForSipi => 3,
    }
}

/// Segment register `seg` of view `s`.
pub open spec fn descriptor(s: GuestState, seg: Segment) -> Descriptor {
    Descriptor {
        selector: (s.reg)(Reg::Selector(seg)) as u16,
        base: (s.reg)(Reg::Base(seg)),
        limit: (s.reg)(Reg::Limit(seg)) as u32,
        access_rights: access_rights((s.reg)(Reg::Attributes(seg))),
    }
}

/// The interruptibility state of view `s`: its shadow as blocking by MOV SS, which the checks
/// accept wherever they accept a canonical block's blocking by STI, and blocking by NMI.
pub open spec fn interruptibility(s: GuestState) -> u32 {
    (if s.shadow {
        2u32
    } else {
        0
    }) | (if s.nmi_blocked {
        8u32
    } else {
        0
    })
}

/// The guest state that view `s` stands for, with nothing beyond it: no shadow VMCS linked, no
/// pending debug exception but the view's, and no PDPTE, which the checks read only under PAE
/// paging.
pub open spec fn guest(s: GuestState) -> VmcsGuest {
    let pd = (s.reg)(Reg::PendingDebug);
    VmcsGuest {
        cr0: (s.reg)(Reg::Cr0),
        cr3: (s.reg)(Reg::Cr3),
        cr4: (s.reg)(Reg::Cr4),
        dr7: (s.reg)(Reg::Dr7),
        rip: (s.reg)(Reg::Rip),
        rflags: (s.reg)(Reg::Rflags),
        es: descriptor(s, Segment::Es),
        cs: descriptor(s, Segment::Cs),
        ss: descriptor(s, Segment::Ss),
        ds: descriptor(s, Segment::Ds),
        fs: descriptor(s, Segment::Fs),
        gs: descriptor(s, Segment::Gs),
        ldtr: descriptor(s, Segment::Ldtr),
        tr: descriptor(s, Segment::Tr),
        gdtr_base: (s.reg)(Reg::GdtrBase),
        gdtr_limit: (s.reg)(Reg::GdtrLimit) as u32,
        idtr_base: (s.reg)(Reg::IdtrBase),
        idtr_limit: (s.reg)(Reg::IdtrLimit) as u32,
        debugctl: (s.reg)(Reg::DebugCtl),
        sysenter_esp: (s.reg)(Reg::SysenterEsp),
        sysenter_eip: (s.reg)(Reg::SysenterEip),
        pat: (s.reg)(Reg::Pat),
        efer: (s.reg)(Reg::Efer),
        activity: activity_state(s.activity),
        interruptibility: interruptibility(s),
        pending_debug: (pd & 0xf) | (pd >> 4 & 1) << 14,
        link_pointer: u64::MAX,
        pdpte0: 0,
        pdpte1: 0,
        pdpte2: 0,
        pdpte3: 0,
    }
}

/// The controls that the guest-state checks read of a canonical block with no injection
/// (`block::spec::canonical_controls`): unrestricted guest; loading the debug controls, IA32_PAT,
/// and IA32_EFER; and IA-32e mode as the guest's EFER.LMA says (`view::spec::in_mode`).
pub open spec fn controls(s: GuestState) -> VmcsControls {
    VmcsControls {
        pin: 0,
        proc1: 0x8000_0000,
        proc2: 0x80,
        exit: 0,
        entry: if (s.reg)(Reg::Efer) & 0x400 != 0 {
            0xc204
        } else {
            0xc004
        },
        cr3_target_count: 0,
        io_bitmap_a: 0,
        io_bitmap_b: 0,
        msr_bitmap: 0,
        vpid: 0,
        eptp: 0,
        tsc_multiplier: 0,
        exit_msr_store_count: 0,
        exit_msr_load_count: 0,
        entry_msr_load_count: 0,
        event: 0,
        event_error_code: 0,
        entry_instruction_length: 0,
    }
}

/// The VM-entry checks on the guest state accept view `s` on a processor with capabilities
/// `caps` (`Processor::accepts`), where those are capabilities that hv runs on
/// (`caps::spec::requirements_met`), as every CPU's are: on others, which no `Cpu` has, it holds
/// of every view, so that what it takes of hv's requirements holds of the capabilities that a
/// proof reads (`proofs::lemma_cr0_switch`). It's opaque, so that the proofs that don't read the
/// checks, the entry's among them, carry it over unexamined.
#[verifier::opaque]
pub open spec fn accepts(caps: VmxCaps, s: GuestState) -> bool {
    requirements_met(caps) ==> guest_modeled(guest(s)) && guest_state_ok(
        caps,
        controls(s),
        guest(s),
    )
}

/// What hv-virt's `Processor::enter` promises of a child's run, on its guest state before the run
/// (`before`) and after it (`after`): IA32_DEBUGCTL gains no bit, and the processor is active (0),
/// or in the activity state that it was in.
pub open spec fn child_kept(before: VmcsGuest, after: VmcsGuest) -> bool {
    &&& after.debugctl & !before.debugctl == 0
    &&& after.activity == 0 || after.activity == before.activity
}

/// Guest state `g`, with no blocking by NMI (interruptibility bit 3) where `planned` is an NMI's
/// injection, which an exit that puts `g` back reports as interrupted (`Cpu::restore`): its
/// handler doesn't run yet.
pub open spec fn unblocked(g: VmcsGuest, planned: Option<Injection>) -> VmcsGuest {
    if planned == Some(Injection::Nmi) {
        VmcsGuest { interruptibility: g.interruptibility & !8u32, ..g }
    } else {
        g
    }
}

/// What `Cpu::conclude` hands back once an entry is over, against the block that `enter` prepared
/// (`prepared`): the block (`block`), whose view keeps what hv-virt's `Processor::enter` promises,
/// and the exit (`info`). Each of its paths ends here (`Cpu::finish`, `Cpu::restore`).
pub open(crate) spec fn concluded(prepared: Block, block: Block, info: ExitInfo) -> bool {
    &&& block.placement() == (Placement {
        launched: prepared.placement().launched || info.exit.entered(),
        ..prepared.placement()
    })
    &&& ran(prepared.guest(), block.guest())
    &&& !info.exit.entered() ==> {
        &&& block.guest() == (Guest { injection: None, ..prepared.guest() })
        &&& info.interrupted == prepared.guest().injection
    }
    &&& len_fits(prepared.guest().injection) ==> len_fits(info.interrupted)
    &&& info.exit.entered() && info.interrupted == Some(Injection::Nmi)
        ==> !block.guest().nmi_blocked
    &&& prepared.child ==> block.guest().reg(Reg::DebugCtl) & !prepared.guest().reg(Reg::DebugCtl)
        == 0
    &&& prepared.child ==> block.guest().activity == Activity::Active || block.guest().activity
        == prepared.guest().activity
    &&& block.vmcs.checked.controls == (VmcsControls {
        event: 0,
        event_error_code: 0,
        entry_instruction_length: 0,
        ..prepared.vmcs.checked.controls
    })
    &&& canonical_guest(prepared.vmcs.checked.guest) ==> canonical_guest(block.vmcs.checked.guest)
    &&& block.vmcs.unchecked.xss_exiting == prepared.vmcs.unchecked.xss_exiting
    &&& block.vmcs.unchecked.pf_error_code_mask == prepared.vmcs.unchecked.pf_error_code_mask
    &&& block.vmcs.unchecked.pf_error_code_match == prepared.vmcs.unchecked.pf_error_code_match
    &&& block.nested_root == prepared.nested_root
    &&& block.vp_tag == prepared.vp_tag
    &&& block.filter == prepared.filter
    &&& info.wf()
    &&& prepared.guest().allows_exit(info.exit)
}

/// Reason `g` holds of an unsupported exit that processor `cpu` reported as `m` and handed back
/// with block `b`:
/// - the report fits none of the exits that `b` allows (`unfit`), or is one that the decoder
///   declines (`exits::declined`);
/// - it fits an access to CR0, CR4, or CR8 that `b` allows but that hv doesn't take
///   (`Guest::cr_exit_ok`);
/// - the shadow that `enter` prepared fails the entry checks, or uses a field that `run::run`
///   doesn't write (`run::spec::fields_written`), so that the guest didn't run;
/// - the guest state that the exit saved isn't in the form that hv-virt's view reads
///   (`canonical_guest`), or fails the entry checks here, in `b` with the shadow and
///   IA32_SPEC_CTRL that the run left;
/// - or a child's run set a bit of its IA32_DEBUGCTL, halted it, or shut it down (`child_kept`).
///
/// Each of the last three puts `b` back as `enter` prepared it (`Cpu::restore`). `Invalid`,
/// `Unfit`, and `Unkept` name states that the code records, so `gave` says that some such state
/// failed its check, not that it was this run's.
#[verifier::opaque]
pub open(crate) spec fn gave(cpu: Cpu, b: Block, m: model::ExitInfo, g: Gave) -> bool {
    match g {
        Gave::Decoded(raw, _) => m == run::spec::report(raw) && (unfit(b.guest(), m) || declined(
            raw,
            b,
        )),
        Gave::Held => false,
        Gave::Refused(e, _, _) => {
            &&& e is CrAccess
            &&& e.described(m)
            &&& fits(b.guest(), e)
            &&& !b.guest().cr_exit_ok(e)
        },
        Gave::Invalid(v) => !(vm_entry_checks_pass(cpu.caps@, v.checked, v.launched, v.launched)
            && run::spec::fields_written(v.checked.controls)),
        Gave::Unfit(v, s, _) => !(canonical_guest(v.checked.guest) && cpu.spec_valid(
            &Block { vmcs: v, spec_ctrl: s, ..b },
        )),
        Gave::Unkept(before, after, _) => b.child && !child_kept(before, after),
    }
}

/// Block `b` holds the guest state that VMREADs gave in shadow `v` after exit `e`
/// (`run::spec::read_back`): hv-virt sees in it the registers, the activity, and the blocking that it
/// sees in `v`, whose bits of CR0 and CR4 that hv owns are the block's. `Cpu::take` only puts that
/// state in the form that hv-virt's view reads, which the view doesn't show.
pub open(crate) spec fn holds_read(b: Block, v: Vmcs, e: run::Exit) -> bool {
    let (g, h) = (b.guest(), Block { vmcs: v, ..b }.guest());
    &&& run::spec::read_back(v, e)
    &&& v.unchecked.cr0_mask == b.vmcs.unchecked.cr0_mask
    &&& v.unchecked.cr4_mask == b.vmcs.unchecked.cr4_mask
    &&& g.regs == h.regs
    &&& g.activity == h.activity && g.shadow == h.shadow && g.nmi_blocked == h.nmi_blocked
}

/// Exit `info`, with report `m`, with which `enter` left block `b`, is the one that the processor
/// took, as `enter` recorded how the entry ended (`g`, `Block::gave`): VMREADs of the VM-exit
/// information fields gave exit `raw` (`run::spec::read`), whose report `m` is, and those of the
/// guest-state fields the guest state that `b` holds (`holds_read`), and the decoder took `info`
/// from both, as `exits::decode` takes it: with that exit reason; one that ran the guest
/// (`Exit::entered`); never one that the decoder `declined`; unsupported where the IDT-vectoring
/// information is valid but names no event that the decoder reads; a nested fault never `reserved`,
/// with a linear address exactly where the qualification's bit 7 says that it's valid; an MSR exit
/// with the MSR that the saved ECX names; and an LMSW with the source in the qualification's bits
/// 31:16. Or hv refused it as an access to a control register, with the exit reason and LMSW source
/// that the decoder read, and that guest state; or, where `raw`'s exit reason is a machine check
/// that failed the entry (basic reason 41 with bit 31), it's that machine check, with that reason;
/// the gate held the entry back; or `enter` put the block back, with the unsupported exit whose
/// payload is `u32::MAX` and the exit reason of the exit that the processor took (`Unfit`,
/// `Unkept`), or 0 where no exit reached it (`Invalid`). It's opaque, since `enter` only hands it on.
#[verifier::opaque]
pub open(crate) spec fn took(g: Gave, m: model::ExitInfo, info: ExitInfo, b: Block) -> bool {
    match g {
        Gave::Decoded(raw, v) => run::spec::read(raw) && if raw.reason == 0x8000_0029 {
            info.exit == (Exit::MachineCheck { entry: true }) && info.reason == raw.reason
        } else {
            &&& holds_read(b, v, raw)
            &&& m == run::spec::report(raw)
            &&& !(info.exit is Unsupported) ==> !declined(raw, b)
            &&& info.exit matches Exit::Msr { msr, .. } ==> msr == b.guest().reg(Reg::Gpr(1)) as u32
            &&& info.reason == raw.reason
            &&& info.exit is Unsupported ==> info.exit == (Exit::Unsupported { reason: raw.reason })
            &&& info.exit.entered()
            &&& info.exit matches Exit::NestedFault { linear, reserved, .. } ==> !reserved && (
            linear is Some == (raw.qualification & 0x80 != 0))
            &&& info.exit matches Exit::CrAccess { op: CrOp::Lmsw { source }, .. } ==> source == ((
            raw.qualification >> 16) & 0xffff) as u16
            &&& raw.idt_vectoring_info & 0x8000_0000 != 0 ==> info.interrupted is Some
                || info.exit is Unsupported
        },
        Gave::Refused(e, raw, v) => {
            &&& run::spec::read(raw)
            &&& holds_read(b, v, raw)
            &&& m == run::spec::report(raw)
            &&& info.reason == raw.reason
            &&& info.exit == (Exit::Unsupported { reason: raw.reason })
            &&& e matches Exit::CrAccess { op: CrOp::Lmsw { source }, .. } ==> source == ((
            raw.qualification >> 16) & 0xffff) as u16
        },
        Gave::Held => info.exit is Gated,
        Gave::Invalid(_) => info.exit == (Exit::Unsupported { reason: u32::MAX }) && info.reason
            == 0,
        Gave::Unfit(_, _, raw) | Gave::Unkept(_, _, raw) => {
            &&& run::spec::read(raw)
            &&& info.exit == (Exit::Unsupported { reason: u32::MAX })
            &&& info.reason == raw.reason
        },
    }
}

/// The exit that reached the processor in an entry that ended as `g` records, if one did.
pub open spec fn reached(g: Gave) -> Option<run::Exit> {
    match g {
        Gave::Decoded(raw, _)
        | Gave::Refused(_, raw, _)
        | Gave::Unfit(_, _, raw)
        | Gave::Unkept(_, _, raw) => Some(raw),
        Gave::Held | Gave::Invalid(_) => None,
    }
}

/// The shadow of the guest state that the decoder read with that exit, if it read it.
pub open spec fn read_with(g: Gave) -> Option<Vmcs> {
    match g {
        Gave::Decoded(_, v) | Gave::Refused(_, _, v) => Some(v),
        _ => None,
    }
}

/// Records `g` and `h` say the same of how an entry ended: whether hv put the block back (`undone`),
/// and with which exit, and which guest state, the run came back. hv only refuses the exit in one of
/// them (`Gave::Refused`), or in neither.
pub open(crate) spec fn same_end(g: Gave, h: Gave) -> bool {
    &&& undone(h) == undone(g)
    &&& reached(h) == reached(g)
    &&& read_with(h) == read_with(g)
}

/// What the entry that ended as `g` records gave up, where it reports exit `e`, of the exits on
/// which hv acts all the same: the exit that reached the processor, where `e` is unsupported.
pub open spec fn gave_up_on(g: Gave, e: Exit) -> Option<GivenUp> {
    if e is Unsupported {
        match reached(g) {
            Some(raw) => run::spec::acted_on(raw),
            None => None,
        }
    } else {
        None
    }
}

/// hv learns of each NMI's and each machine check's exit, and of no other as one: the exit that
/// reached the processor, as `g` records it, is what `enter`'s exit `e` says, or what it says that
/// it gave up, `up` (`Processor::gave_up_on`). A machine check that failed the entry is `e` itself.
pub open spec fn said(g: Gave, e: Exit, up: Option<GivenUp>) -> bool {
    (match reached(g) {
        Some(raw) => run::spec::acted_on(raw),
        None => None,
    }) == (match e {
        Exit::Nmi => Some(GivenUp::Nmi),
        Exit::MachineCheck { entry: false } => Some(GivenUp::MachineCheck),
        _ => up,
    })
}

/// What a run with outcome `outcome` keeps of the block that `enter` prepared (`b`), which it
/// leaves as `c` (`Cpu::run`): all but the shadow and the guest's IA32_SPEC_CTRL; of the shadow,
/// what `run::run` keeps; and, where the guest ran, the bits of CR0 and CR4 that hv owns, and no
/// blocking by an NMI whose delivery the exit cut short.
pub open(crate) spec fn run_kept(
    b: Block,
    c: Block,
    outcome: Result<run::Exit, run::NotRun>,
) -> bool {
    let (v, w) = (b.vmcs, c.vmcs);
    &&& c == (Block { vmcs: w, spec_ctrl: c.spec_ctrl, ..b })
    &&& run::spec::kept(v, w)
    &&& outcome matches Ok(exit) ==> {
        &&& w.checked.guest.cr0 & v.unchecked.cr0_mask == v.checked.guest.cr0 & v.unchecked.cr0_mask
        &&& w.checked.guest.cr4 & v.unchecked.cr4_mask == v.checked.guest.cr4 & v.unchecked.cr4_mask
        &&& run::nmi_cut_short(exit.idt_vectoring_info) ==> w.checked.guest.interruptibility & 8
            == 0
    }
}

/// An entry that ended as `g` records (`Block::gave`) hands the block back with all its registers from
/// before: the guest didn't run, since the gate held the entry back or the shadow failed the checks;
/// or a machine check failed the entry (basic exit reason 41 with bit 31); or the guest ran, and hv
/// put the block back (`Cpu::restore`). After every other, the block has what the guest left.
/// `soft_switched`, `fields_switched`, and `entry_ran` all go by this, so hv never hands back some
/// registers from before the entry and others that the guest left, but for the root's soft ones,
/// which stay in the processor as the root left them (`run::soft_spec::put_back`).
pub open(crate) spec fn undone(g: Gave) -> bool {
    match g {
        Gave::Decoded(raw, _) => raw.reason == 0x8000_0029,
        Gave::Refused(_, _, _) => false,
        Gave::Held | Gave::Invalid(_) | Gave::Unfit(_, _, _) | Gave::Unkept(_, _, _) => true,
    }
}

/// What `Cpu::conclude` hands back of the registers that hv-vmx's code switches (`h`), after a run
/// with outcome `outcome` that left `a` of the ones that `enter` prepared (`g`), with exit `exit`:
/// the ones that `enter` prepared, where the entry ended so (`undone`, by `gave`), and otherwise the
/// ones that the run left.
#[verifier::opaque]
pub open(crate) spec fn soft_concluded(
    g: Own,
    a: Own,
    outcome: Result<run::Exit, run::NotRun>,
    h: Own,
    exit: Exit,
    gave: Gave,
) -> bool {
    &&& exit is Gated ==> outcome == Err::<run::Exit, _>(run::NotRun::Gated)
    &&& if undone(gave) {
        h == (Own { soft: g.soft, gprs: g.gprs, ..a })
    } else {
        outcome is Ok && h == a
    }
}

/// What an entry did with the registers that hv-vmx's code switches, CR2, DR0 to DR3, DR6, and the
/// general ones but RSP (`run::soft_spec::covered`, T6), from processor `p` and block `b` to
/// processor `q` and block `c`, with exit `exit`:
/// - the guest didn't run, and the same registers are still due to it (`waits`), as at each gated
///   entry;
/// - or it ran, found the ones that were due to it, and what it left is due to it next (`ran`), as
///   at each exit of its own;
/// - or it ran, found the ones that were due to it, and hv put its block back, so that the same
///   ones are due to it again, but for the root's soft ones, which are as the root left them
///   (`put_back`).
///
/// On every path, what's due to every other guest is as it was (`run::soft_spec::others_keep`).
#[verifier::opaque]
pub open(crate) spec fn soft_switched(p: Cpu, b: Block, q: Cpu, c: Block, exit: Exit) -> bool {
    let (s, g, t, h) = (p.soft, own(b.vmcs, b.child), q.soft, own(c.vmcs, c.child));
    if exit is Gated || t.runs() == s.runs() {
        undone(c.spec_gave()) && waits(s, g, t, h)
    } else if undone(c.spec_gave()) {
        put_back(s, g, t, h)
    } else {
        soft_ran(s, g, t, h)
    }
}

/// Processor `q` holds what `p` does in the soft registers, and the root's own are the same. So
/// what's due to each guest is as it was, by its block (`run::soft_spec::due`).
pub open(crate) spec fn soft_held(p: Cpu, q: Cpu) -> bool {
    q.soft == p.soft
}

/// As `soft_held`, and the same registers are due to block `c`'s guest as to `b`'s.
pub open(crate) spec fn soft_kept(p: Cpu, b: Block, q: Cpu, c: Block) -> bool {
    soft_held(p, q) && soft_same(b, c)
}

/// The shadow with which block `b` enters on processor `p` (`Cpu::ready`): its own, with the
/// processor's host state and the controls that the block enters with there.
pub open(crate) spec fn readied(p: Cpu, b: Block) -> Vmcs {
    Vmcs {
        checked: Checked {
            controls: p.entry_controls(&b),
            host: p.host,
            guest: b.vmcs.checked.guest,
        },
        unchecked: Unchecked { host_sysenter_cs: p.host_sysenter_cs, ..b.vmcs.unchecked },
        ..b.vmcs
    }
}

/// Run `run` was of block `b`'s guest on processor `p`, with shadow `v` in the VMCS, as hv has to
/// prepare one (`Prepared::ok`): as a child's exactly if the block is one, and with what the
/// processor's mitigations ask around it (`cpu::spec::switch`), the guest's IA32_SPEC_CTRL included.
pub open(crate) spec fn run_of(p: Cpu, b: Block, v: Vmcs, run: Run) -> bool {
    &&& run.prepared.ok(v.launched)
    &&& run.prepared.vmcs == v
    &&& run.prepared.child == b.child
    &&& run.prepared.switch == switch(p.spec_mitigations(), p.spec_host().ds, b.child, b.spec_ctrl)
}

/// What a run with outcome `outcome` added to the processor's record (`Cpu::run`), from processor
/// `p` and block `b`, which `enter` prepared, to `q` and `c`: with an exit, one run, of the block's
/// guest with its shadow (`run_of`), which found the block's IA32_SPEC_CTRL and left the one that
/// the block then has, if hv switches the MSR, whose registers that the VM transitions switch its
/// shadow has (`run::fields::ran`), and whose exit it is (`run::spec::exit_in`); and nothing
/// otherwise.
#[verifier::opaque]
pub open(crate) spec fn ran_once(
    p: Cpu,
    b: Block,
    q: Cpu,
    c: Block,
    outcome: Result<run::Exit, run::NotRun>,
) -> bool {
    let run = q.soft.runs().last();
    match outcome {
        Ok(exit) => {
            &&& q.soft.runs() == p.soft.runs().push(run)
            &&& exit == run::spec::exit_in(run.saved)
            &&& run_of(p, b, b.vmcs, run)
            &&& p.spec_mitigations().spec_ctrl is Some ==> {
                &&& (run.found)(SPEC_CTRL) == b.spec_ctrl
                &&& (run.left)(SPEC_CTRL) == c.spec_ctrl
            }
            &&& fields::ran(run, b.vmcs, c.vmcs)
        },
        Err(_) => q.soft.runs() == p.soft.runs(),
    }
}

/// What `Cpu::conclude` hands back, in a block with view `h` and shadow `w`, after a run with outcome
/// `outcome` that left shadow `a` where `enter` had prepared a block with view `g`: that guest, with
/// the event that the entry planned as the exit's interrupted one, `interrupted`, where the entry
/// ended so (`undone`, by `gave`; `handed_back`); and otherwise what the run left in the registers
/// that the VM transitions switch (`run::fields::held`).
#[verifier::opaque]
pub open(crate) spec fn fields_concluded(
    g: Guest,
    a: Vmcs,
    outcome: Result<run::Exit, run::NotRun>,
    h: Guest,
    w: Vmcs,
    interrupted: Option<Injection>,
    gave: Gave,
) -> bool {
    if undone(gave) {
        handed_back(g, h, interrupted)
    } else {
        outcome is Ok && fields::same(a, w)
    }
}

/// hv-virt sees in view `h` the guest of view `g` again, whole: its registers, its activity, and what
/// blocks events. Only the event that `g` was to inject is out of it, for hv to deliver again, since
/// the exit reports it as interrupted, `interrupted`. If that's an NMI, `h` may have NMIs unblocked,
/// since the NMI's handler doesn't run yet (`unblocked`).
pub open(crate) spec fn handed_back(g: Guest, h: Guest, interrupted: Option<Injection>) -> bool {
    &&& interrupted == g.injection
    &&& h == (Guest { injection: None, nmi_blocked: h.nmi_blocked, ..g })
    &&& h.nmi_blocked == g.nmi_blocked || interrupted == Some(Injection::Nmi) && !h.nmi_blocked
}

/// What an entry did with the registers that the VM transitions switch
/// (`vmcs::spec::transitions_switch`), by hv-virt's view of the block (`run::fields::due`, T6),
/// from processor `p` and block `b` to `q` and `c`, with `interrupted` as the exit's interrupted event:
/// - the guest didn't run, and hv hands it back as it was (`handed_back`);
/// - or it ran once, by the processor's record, in the mode that its view has, and found what was
///   due to it, before any event that the entry injects; and what it left is due to it next, in the
///   mode in which it exited, but for the bits of CR0 and CR4 that hv owns (`run::fields::kept`);
/// - or it ran so, and hv put the block back, or a machine check failed the entry, as `c` records
///   (`undone`), so that hv hands the guest back as it was, too.
#[verifier::opaque]
pub open(crate) spec fn fields_switched(
    p: Cpu,
    b: Block,
    q: Cpu,
    c: Block,
    interrupted: Option<Injection>,
) -> bool {
    let (g, h, run) = (b.guest(), c.guest(), q.soft.runs().last());
    if q.soft.runs() == p.soft.runs() {
        undone(c.spec_gave()) && handed_back(g, h, interrupted)
    } else {
        &&& q.soft.runs() == p.soft.runs().push(run)
        &&& run.entered_in() == g.mode()
        &&& forall|r: HwReg| transitions_switch(r) ==> #[trigger] (run.found)(r) == due(g, r)
        &&& if undone(c.spec_gave()) {
            handed_back(g, h, interrupted)
        } else {
            &&& run.exited_in == h.mode()
            &&& forall|r: HwReg|
                transitions_switch(r) ==> kept(
                    (g.cr0_owned.mask, g.cr4_owned.mask),
                    r,
                    #[trigger] (run.left)(r),
                    due(h, r),
                )
        }
    }
}

/// What block `c` records of an entry from processor `p` to `q` (`Block::gave`) is of the entry's own
/// run, by the processor's record of it (`Run::saved`, T6, #3027). The exit that reached the
/// processor (`reached`) is what the VMCS reported as this run's exit left it
/// (`run::spec::exit_in`). And the guest state that the decoder read with it, which `c` holds (`took`),
/// is the one that this exit saved, each field as a whole (`run::fields::holds_left`). If no exit
/// reached it, the guest didn't run.
#[verifier::opaque]
pub open(crate) spec fn recorded(p: Cpu, q: Cpu, c: Block) -> bool {
    let run = q.soft.runs().last();
    match reached(c.spec_gave()) {
        Some(raw) => {
            &&& q.soft.runs() == p.soft.runs().push(run)
            &&& raw == run::spec::exit_in(run.saved)
            &&& read_with(c.spec_gave()) matches Some(v) ==> fields::holds_left(run.saved, v)
        },
        None => q.soft.runs() == p.soft.runs(),
    }
}

/// What `Cpu::conclude` hands back of the guest's IA32_SPEC_CTRL (`h`), after a run with outcome
/// `outcome` that left `a` where `enter` had prepared `g`, with exit `exit`: what `enter` prepared,
/// where the entry ended so (`undone`, by `gave`), which only a put-back's exit and one that never
/// entered show, and otherwise what the run left.
pub open(crate) spec fn spec_ctrl_concluded(
    g: u64,
    a: u64,
    outcome: Result<run::Exit, run::NotRun>,
    h: u64,
    exit: Exit,
    gave: Gave,
) -> bool {
    &&& exit is Gated ==> outcome == Err::<run::Exit, _>(run::NotRun::Gated)
    &&& if undone(gave) {
        h == g && (exit == (Exit::Unsupported { reason: u32::MAX }) || !exit.entered())
    } else {
        outcome is Ok && h == a
    }
}

/// What an entry of block `b` on processor `p` ran (T3, T6, T8), which left `q` and `c`, with exit
/// `exit`:
/// - the guest didn't run, as at each gated entry, and the block keeps its IA32_SPEC_CTRL;
/// - or it ran once, by the processor's record: with the block's own shadow in the VMCS (`readied`),
///   as a child's exactly if the block is one, and with what the processor's mitigations ask around
///   it (`run_of`). If hv switches IA32_SPEC_CTRL, the guest found the block's value there, and the
///   block then has the one that it left, which its next run finds.
///
/// Where hv put the block back, or a machine check failed the entry, as `c` records (`undone`), the
/// block has the IA32_SPEC_CTRL from before instead. Only a put-back's exit, unsupported with reason
/// `u32::MAX`, and one that never entered show that.
#[verifier::opaque]
pub open(crate) spec fn entry_ran(p: Cpu, b: Block, q: Cpu, c: Block, exit: Exit) -> bool {
    let run = q.soft.runs().last();
    let back = undone(c.spec_gave());
    &&& back ==> c.spec_ctrl == b.spec_ctrl && (exit == (Exit::Unsupported { reason: u32::MAX })
        || !exit.entered())
    &&& if q.soft.runs() == p.soft.runs() {
        back
    } else {
        &&& !(exit is Gated)
        &&& q.soft.runs() == p.soft.runs().push(run)
        &&& run_of(p, b, readied(p, b), run)
        &&& p.spec_mitigations().spec_ctrl is Some ==> {
            &&& (run.found)(SPEC_CTRL) == b.spec_ctrl
            &&& !back ==> (run.left)(SPEC_CTRL) == c.spec_ctrl
        }
    }
}

} // verus!
