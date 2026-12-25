// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! That a guest runs on its own registers under SVM (T6): what the processor holds in each as a
//! VMRUN enters the guest and as its #VMEXIT comes (`held`), from what hv-hwspec's model says that
//! the VMRUN does with the block (`found`, `left`); what the guest is due in each, from hv-virt's
//! view of its block (`due`); and what one `Processor::enter` does over its VMRUNs, of which it may
//! make several, or none (`carried`, `ended`): the first finds what's due to the guest, each later
//! one what the one before it left, but for the one thing that hv-svm may do for the guest in
//! between (`followed`), and what the last one left is due next. Of a general register, that's the
//! part that the guest's mode has at each point, as the rest is undefined there (hv-hwspec's
//! `regs::gpr_held`), while hv's own part, what it hands over and takes back, is about all of it.
//!
//! Four registers are left out there, which hv-svm itself changes around a guest's runs
//! (`adjusted`), and IA32_SPEC_CTRL on a processor where hv doesn't switch it (`cpu::On`), since no
//! guest reaches it there. Of the four, this says what each run's guest found and left, too: of
//! RIP, RFLAGS, and DR6 (`in_vmcb`) by `finds_composed` and `keeps_left`, and of IA32_DEBUGCTL by
//! `finds_debugctl` and `keeps_debugctl`. And `processor::chain` says how hv-svm changes them
//! between two runs. The interrupt shadow, which VMRUN loads and #VMEXIT saves as well, is no
//! register: hv-virt's view has it apart.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::bit;
use hv_hwspec::insn::Insn;
use hv_hwspec::regs::{
    IA32_DEBUGCTL, IA32_EFER, IA32_FS_BASE, IA32_GS_BASE, IA32_PAT, IA32_SYSENTER_CS,
    IA32_SYSENTER_EIP, IA32_SYSENTER_ESP, Reg as HwReg, SegmentReg, gpr_held,
};
use hv_hwspec::svm::caps::{SvmCaps, canonical};
use hv_hwspec::svm::exit::{VMEXIT_EXCP0, VMEXIT_INVALID, rip_defined, save_defined};
use hv_hwspec::svm::intercepts::{Instruction, msr_exits};
use hv_hwspec::svm::regs::{CSTAR, KERNEL_GS_BASE, LSTAR, SFMASK, STAR};
use hv_hwspec::svm::state::{
    base_held, compared, cr0_held, dr6_held, dr7_held, rflags_held, vmexit_written, vmload_loaded,
    vmrun_loaded, vmsave_agree,
};
use hv_hwspec::svm::vmcb as model;
use hv_hwspec::svm::vmrun::{long_mode, mode};
use hv_intrinsics::svm::Switch;
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::{IA32_SPEC_CTRL, IA32_XSS};
use hv_virt::exit::Exit;
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Reg, Segment as Name};
use hv_virt::held::{Held, same, software};
use vstd::prelude::*;

use super::spec::unsaved;
use crate::block::events::spec::injected_rip;
use crate::block::run_msrs::spec::{debugctl, taken};
use crate::block::{Block, DEBUGCTL_BTF, SVME};
use crate::cpu::spec::moves_spec_ctrl;
use crate::cpu::{On, Run, State, Vmrun};
use crate::exits::cr::spec::done as cr_done;
use crate::exits::msr::spec as msr;
use crate::intercepts::spec::exits;
use crate::step::Armed;
use crate::view::spec::vmcb_attributes;

pub mod proofs;

verus! {

/// CR0.NW and CR0.CD, which hv-hwspec's register file names apart (`Reg::Cr0CacheControl`).
pub spec const NW_CD: u64 = 0x6000_0000;

/// The registers that hv-svm itself changes around a guest's runs:
/// - RIP, which an entry that injects a software event moves past the event's instruction
///   (`Block::advance_for_injection`), and which an exit that cut the delivery short puts back
///   (`Block::note_exit`);
/// - RFLAGS and DR6, whose TF and BS its single step takes (`step`), and DR6 also for a #DB that it
///   delivers itself (`Block::take_debug`);
/// - IA32_DEBUGCTL, whose BTF a step runs without (`run_msrs`).
///
/// hv-svm writes other registers only for the guest: where it completes one of its instructions, RIP,
/// RFLAGS.RF, and what the instruction writes (`exits::insn::complete`: general registers, CR0, CR4,
/// IA32_EFER, or IA32_DEBUGCTL); and CR2, for a page fault that its step caught (`step::finish`).
pub open spec fn adjusted(r: HwReg) -> bool {
    r is Rip || r is Rflags || r == HwReg::Dr(6) || r == HwReg::Msr(IA32_DEBUGCTL)
}

/// Register `r` is one that this module speaks of, on a processor where hv switches IA32_SPEC_CTRL
/// if `spec_ctrl`: hv-svm switches it (`ControlBlock::switches`), and doesn't change it itself
/// around a run (`adjusted`).
pub open spec fn covered(spec_ctrl: bool, r: HwReg) -> bool {
    Block::switches(r, spec_ctrl) && !adjusted(r)
}

/// A segment register's parts as one number: its selector, its attribute bits `attributes`, its
/// limit, its base, and, for SS, the CPL (0 for the others).
pub open spec fn number(selector: u16, attributes: u16, limit: u32, base: u64, cpl: u8) -> int {
    selector + 0x1_0000 * attributes + 0x1_0000_0000 * limit + 0x1_0000_0000_0000_0000 * base
        + 0x1_0000_0000_0000_0000_0000_0000_0000_0000 * cpl
}

/// Segment register `s` as `number`, where the VMCB's format gives it as `d`, on the bits that the
/// processor gives back (hv-hwspec's `state::compared`, `base_held`), and with the CPL `cpl` for SS.
pub open spec fn segment_held(s: SegmentReg, d: model::Segment, cpl: u8) -> int {
    number(
        d.selector,
        d.attributes & compared(s, d.attributes),
        d.limit,
        base_held(s, d.base),
        if s is Ss {
            cpl
        } else {
            0
        },
    )
}

/// GDTR or IDTR as `number`, where the VMCB's format gives it as `d`: its base, and its limit's bits
/// 15:0 (Table B-2).
pub open spec fn table_held(base: u64, limit: u64) -> int {
    number(0, 0, (limit & 0xffff) as u32, base, 0)
}

/// Segment register `s` of state-save area `v`.
pub open spec fn segment_in(v: model::Save, s: SegmentReg) -> model::Segment {
    match s {
        SegmentReg::Es => v.es,
        SegmentReg::Cs => v.cs,
        SegmentReg::Ss => v.ss,
        SegmentReg::Ds => v.ds,
        SegmentReg::Fs => v.fs,
        SegmentReg::Gs => v.gs,
        SegmentReg::Ldtr => v.ldtr,
        SegmentReg::Tr => v.tr,
    }
}

/// The CPL of a guest whose state is `v`: 3 in virtual-8086 mode, as hv-hwspec's `vmrun_cpl` has it,
/// and otherwise the CPL field's two bits.
pub open spec fn cpl_in(v: model::Save) -> u8 {
    if hv_hwspec::bits::bit(v.cr0, 0) && hv_hwspec::bits::bit(v.rflags, 17) && !long_mode(v) {
        3
    } else {
        v.cpl & 3
    }
}

/// All 64 bits of general register `n` in guest state `s`, whatever the guest's mode has of them.
pub open spec fn whole(s: State, n: u8) -> u64 {
    if n == 0 {
        s.vmcb.save.rax
    } else if n == 4 {
        s.vmcb.save.rsp
    } else {
        s.gprs[n as int]
    }
}

/// Register `r` is one that hv-svm changes itself around a guest's runs (`adjusted`), and that
/// VMRUN loads from the VMCB and #VMEXIT saves there: RIP, RFLAGS, or DR6.
pub open spec fn in_vmcb(r: HwReg) -> bool {
    r is Rip || r is Rflags || r == HwReg::Dr(6)
}

/// What a processor that holds guest state `s` holds in register `r`, one of `covered`'s or
/// `in_vmcb`'s, as a number, on the bits that the register has (hv-hwspec's `svm::state`,
/// `rflags_held` and the like), and, for a general register, that the guest's mode has
/// (`regs::gpr_held`). IA32_EFER's is without SVME, which VMRUN needs set, and which isn't the
/// guest's.
pub open spec fn held(s: State, r: HwReg) -> int {
    let v = s.vmcb.save;
    match r {
        HwReg::Gpr(n) => gpr_held(mode(v), n, whole(s, n)) as int,
        HwReg::Cr0 => (cr0_held(v.cr0) & !NW_CD) as int,
        HwReg::Cr0CacheControl => (cr0_held(v.cr0) & NW_CD) as int,
        HwReg::Cr2 => v.cr2 as int,
        HwReg::Cr3 => v.cr3 as int,
        HwReg::Cr4 => v.cr4 as int,
        HwReg::Rip => v.rip as int,
        HwReg::Rflags => rflags_held(v.rflags) as int,
        HwReg::Dr(n) => if n == 6 {
            dr6_held(v.dr6) as int
        } else {
            s.debug[n as int] as int
        },
        HwReg::Dr7 => dr7_held(v.dr7) as int,
        HwReg::Segment(n) => segment_held(n, segment_in(v, n), cpl_in(v)),
        HwReg::Gdtr => table_held(v.gdtr.base, v.gdtr.limit as u64),
        HwReg::Idtr => table_held(v.idtr.base, v.idtr.limit as u64),
        HwReg::Msr(index) => if index == IA32_EFER {
            (v.efer & !SVME) as int
        } else if index == IA32_PAT {
            v.g_pat as int
        } else if index == IA32_FS_BASE {
            v.fs.base as int
        } else if index == IA32_GS_BASE {
            v.gs.base as int
        } else if index == KERNEL_GS_BASE {
            v.kernel_gs_base as int
        } else if index == STAR {
            v.star as int
        } else if index == LSTAR {
            v.lstar as int
        } else if index == CSTAR {
            v.cstar as int
        } else if index == SFMASK {
            (v.sfmask & 0xffff_ffff) as int
        } else if index == IA32_SPEC_CTRL {
            s.spec_ctrl as int
        } else if index == IA32_DEBUGCTL {
            s.debugctl as int
        } else if index == IA32_SYSENTER_CS {
            (v.sysenter_cs & 0xffff) as int
        } else if index == IA32_SYSENTER_ESP {
            (v.sysenter_esp & 0xffff_ffff) as int
        } else {
            (v.sysenter_eip & 0xffff_ffff) as int
        },
        _ => 0,
    }
}

/// hv-virt's name for hv-hwspec's segment register `s`.
pub open spec fn name_of(s: SegmentReg) -> Name {
    match s {
        SegmentReg::Es => Name::Es,
        SegmentReg::Cs => Name::Cs,
        SegmentReg::Ss => Name::Ss,
        SegmentReg::Ds => Name::Ds,
        SegmentReg::Fs => Name::Fs,
        SegmentReg::Gs => Name::Gs,
        SegmentReg::Ldtr => Name::Ldtr,
        SegmentReg::Tr => Name::Tr,
    }
}

/// What a guest whose block hv-virt sees as `g` must find in register `r`, one of `covered`'s, at
/// its next entry, unless hv sets the register before then (T6), as `held` gives it: its own value,
/// which the block holds, on the bits that the register has, and, for a general register, that the
/// guest's mode has. SS has the guest's CPL, its DPL.
pub open spec fn due(g: Guest, r: HwReg) -> int {
    match r {
        HwReg::Gpr(n) => gpr_held(g.mode(), n, g.reg(Reg::Gpr(n))) as int,
        HwReg::Cr0 => (cr0_held(g.reg(Reg::Cr0)) & !NW_CD) as int,
        HwReg::Cr0CacheControl => (cr0_held(g.reg(Reg::Cr0)) & NW_CD) as int,
        HwReg::Cr2 => g.reg(Reg::Cr2) as int,
        HwReg::Cr3 => g.reg(Reg::Cr3) as int,
        HwReg::Cr4 => g.reg(Reg::Cr4) as int,
        HwReg::Dr(n) => g.reg(Reg::Dr(n)) as int,
        HwReg::Dr7 => dr7_held(g.reg(Reg::Dr7)) as int,
        HwReg::Segment(s) => {
            let n = name_of(s);
            segment_held(
                s,
                model::Segment {
                    selector: g.reg(Reg::Selector(n)) as u16,
                    attributes: vmcb_attributes(g.reg(Reg::Attributes(n))) as u16,
                    limit: g.reg(Reg::Limit(n)) as u32,
                    base: g.reg(Reg::Base(n)),
                },
                ((g.reg(Reg::Attributes(n)) >> 5) & 3) as u8,
            )
        },
        HwReg::Gdtr => table_held(g.reg(Reg::GdtrBase), g.reg(Reg::GdtrLimit)),
        HwReg::Idtr => table_held(g.reg(Reg::IdtrBase), g.reg(Reg::IdtrLimit)),
        HwReg::Msr(index) => if index == IA32_EFER {
            (g.reg(Reg::Efer) & !SVME) as int
        } else if index == IA32_PAT {
            g.reg(Reg::Pat) as int
        } else if index == IA32_FS_BASE {
            g.reg(Reg::Base(Name::Fs)) as int
        } else if index == IA32_GS_BASE {
            g.reg(Reg::Base(Name::Gs)) as int
        } else if index == KERNEL_GS_BASE {
            g.syscall->0.kernel_gs_base as int
        } else if index == STAR {
            g.syscall->0.star as int
        } else if index == LSTAR {
            g.syscall->0.lstar as int
        } else if index == CSTAR {
            g.syscall->0.cstar as int
        } else if index == SFMASK {
            g.syscall->0.fmask as int
        } else if index == IA32_SPEC_CTRL {
            g.spec_ctrl as int
        } else if index == IA32_DEBUGCTL {
            g.reg(Reg::DebugCtl) as int
        } else if index == IA32_SYSENTER_CS {
            (g.reg(Reg::SysenterCs) & 0xffff) as int
        } else if index == IA32_SYSENTER_ESP {
            (g.reg(Reg::SysenterEsp) & 0xffff_ffff) as int
        } else {
            (g.reg(Reg::SysenterEip) & 0xffff_ffff) as int
        },
        _ => 0,
    }
}

/// What a VMRUN's guest `g` finds in register `r` is known to be what it's due (`ran_on_own`), on a
/// processor with capabilities `caps`: in every register but LSTAR, CSTAR, and KernelGsBase, and in
/// these where the block holds a canonical address, since the APM says of those alone that VMLOAD
/// loads them (hv-hwspec's `state::vmload_loaded`). The block doesn't rule out another one. But no
/// guest leaves one there, since WRMSR refuses it, and hv-vp's dispatch checks the ones that it sets
/// (`exits::msrs_loadable`).
pub open spec fn loadable(caps: SvmCaps, g: Guest, r: HwReg) -> bool {
    r == HwReg::Msr(LSTAR) || r == HwReg::Msr(CSTAR) || r == HwReg::Msr(KERNEL_GS_BASE)
        ==> canonical(caps, due(g, r) as u64)
}

/// The guest's registers as hv hands them over for a VMRUN, and as it gets them back, on a
/// processor with capabilities `caps`: the VMCB, `v`; the general registers `gprs` for the
/// trampoline; `debug` in DR0 to DR3; and the two MSRs that the trampoline's switch `s` may take.
/// IA32_SPEC_CTRL is in the VMCB's SPEC_CTRL field where the processor moves the MSR itself
/// (`moves_spec_ctrl`, §15.37.1), and in the switch elsewhere. IA32_DEBUGCTL is in the switch if it
/// takes the MSR, and hv's 0 otherwise.
pub open spec fn passed(
    caps: SvmCaps,
    v: model::Vmcb,
    gprs: Seq<u64>,
    debug: Seq<u64>,
    s: Switch,
) -> State {
    State {
        vmcb: v,
        gprs,
        debug,
        spec_ctrl: if moves_spec_ctrl(caps) {
            v.save.spec_ctrl
        } else {
            s.guest_spec_ctrl
        },
        debugctl: if s.debugctl {
            s.guest_debugctl
        } else {
            0
        },
    }
}

/// The guest whose VMCB was `v` at the VMRUN found state `g` as it entered, before the VMRUN
/// delivered the event that it injects, if any (§15.20), on a processor with capabilities `caps`,
/// where hv handed the trampoline the general registers `gprs` and switch `s`, and the processor
/// held `debug` in DR0 to DR3:
/// - what VMRUN loads from the VMCB (§15.5.1), and what the trampoline's VMLOAD does (§15.5.2);
/// - the general registers but RAX and RSP, which are the VMCB's, as the trampoline loads them, on
///   the bits that the guest's mode has as it enters (`regs::gpr_held`);
/// - DR0 to DR3, which none of these loads, as they were;
/// - IA32_SPEC_CTRL, if the switch takes it, and IA32_DEBUGCTL, as hv handed them over (`passed`):
///   the trampoline loads what the switch has, and VMRUN what the VMCB has.
#[verifier::opaque]
pub open spec fn found(
    caps: SvmCaps,
    v: model::Vmcb,
    gprs: Seq<u64>,
    debug: Seq<u64>,
    s: Switch,
    g: State,
) -> bool {
    let h = passed(caps, v, gprs, debug, s);
    &&& vmrun_loaded(caps, v, g.vmcb)
    &&& vmload_loaded(caps, v.save, g.vmcb.save)
    &&& forall|n: int|
        0 <= n < 16 && n != 0 && n != 4 ==> gpr_held(mode(v.save), n as u8, #[trigger] g.gprs[n])
            == gpr_held(mode(v.save), n as u8, gprs[n])
    &&& g.debug == debug
    &&& s.spec_ctrl ==> g.spec_ctrl == h.spec_ctrl
    &&& g.debugctl == h.debugctl
}

/// The guest whose VMCB was `before` at the VMRUN left state `g` as it exited, on a processor with
/// capabilities `caps`, where the VMCB then holds `after`, the trampoline gave hv the general
/// registers `gprs` and switch `s`, and the processor holds `debug` in DR0 to DR3:
/// - what #VMEXIT saves in the VMCB (§15.6), and what the trampoline's VMSAVE does (§15.5.2);
/// - the general registers but RAX and RSP, which are the VMCB's, as the trampoline saves them, on
///   the bits that the guest's mode has as it exits, which may be another than at its entry;
/// - DR0 to DR3, which none of these changes;
/// - IA32_SPEC_CTRL, if the switch takes it, and IA32_DEBUGCTL, as hv gets them back (`passed`):
///   the trampoline saves them in the switch, and #VMEXIT saves in the VMCB what it has.
#[verifier::opaque]
pub open spec fn left(
    caps: SvmCaps,
    before: model::Vmcb,
    after: model::Vmcb,
    gprs: Seq<u64>,
    debug: Seq<u64>,
    s: Switch,
    g: State,
) -> bool {
    let h = passed(caps, after, gprs, debug, s);
    &&& vmexit_written(before, g.vmcb, unsaved(before, after))
    &&& vmsave_agree(after.save, g.vmcb.save)
    &&& forall|n: int|
        0 <= n < 16 && n != 0 && n != 4 ==> gpr_held(mode(g.vmcb.save), n as u8, gprs[n])
            == gpr_held(mode(g.vmcb.save), n as u8, #[trigger] g.gprs[n])
    &&& debug == g.debug
    &&& s.spec_ctrl ==> g.spec_ctrl == h.spec_ctrl
    &&& g.debugctl == h.debugctl
}

/// What a run gives hv back of its guest's registers, from which the exit takes them: in block `a`,
/// but for IA32_SPEC_CTRL and IA32_DEBUGCTL, which it takes from the trampoline's switch `s`, where
/// that has them (`Block::conclude_switch`).
pub open spec fn handed(a: Block, s: Switch) -> State {
    State {
        spec_ctrl: taken(a, s),
        debugctl: if s.debugctl {
            s.guest_debugctl
        } else {
            0
        },
        ..a.state()
    }
}

/// The guest of block `b`, as hv composed it for VMRUN `v`, ran on its own registers, on processor
/// `on`, and block `a` holds what it left (`Block::run`), in the registers that this module speaks
/// of (`covered`): if the guest ran, it found in each what it's due by the block's view, where
/// that's known (`loadable`); and if the exit defines what it left, which a shutdown doesn't
/// (`save_defined`), hv got that back in each, in `a` but for the MSRs that the switch has
/// (`handed`).
///
/// Of a general register, that's only about the bits that the guest's mode has. So this also says
/// what hv did with all of them: it handed over what `b` holds, and `a` holds what it got back. No
/// guest gets anything but its own from hv, even where its mode doesn't let it see that yet. Of
/// IA32_DEBUGCTL, it handed over what a step lets the guest have (`ran_debugctl`).
///
/// In RIP, RFLAGS, and DR6 (`in_vmcb`), it found what `b`'s VMCB holds, and `a`'s holds what it
/// left, but for the RIP of an intercepted #DF, which is undefined (`rip_defined`).
#[verifier::opaque]
pub open spec fn ran_on_own(on: On, b: Block, a: Block, v: Vmrun) -> bool {
    &&& v.given() == (State { debugctl: v.given().debugctl, ..b.state() })
    &&& v.taken() == (State {
        spec_ctrl: v.taken().spec_ctrl,
        debugctl: v.taken().debugctl,
        ..a.state()
    })
    &&& v.code() != VMEXIT_INVALID ==> forall|r: HwReg|
        covered(on.spec_ctrl, r) && loadable(on.caps, b.guest(), r) ==> #[trigger] held(
            v.found(),
            r,
        ) == due(b.guest(), r)
    &&& save_defined(v.code()) ==> forall|r: HwReg|
        covered(on.spec_ctrl, r) ==> #[trigger] held(v.left(), r) == held(v.taken(), r)
    &&& v.code() != VMEXIT_INVALID ==> forall|r: HwReg|
        in_vmcb(r) ==> #[trigger] held(v.found(), r) == held(b.state(), r)
    &&& save_defined(v.code()) ==> forall|r: HwReg|
        in_vmcb(r) && (r is Rip ==> rip_defined(v.code())) ==> #[trigger] held(v.left(), r) == held(
            a.state(),
            r,
        )
}

/// In VMRUN `v` of block `b`, which hv stepped if `armed`, the guest found in IA32_DEBUGCTL what hv
/// gives it for such a run (`run_msrs::spec::debugctl`). The trampoline's switch had that, `s`, and
/// has what the guest left there afterwards, `t`, unless it's hv's 0, as it is in each step, which
/// the switch leaves alone.
pub open spec fn ran_debugctl(b: Block, armed: bool, s: Switch, t: Switch, v: Vmrun) -> bool {
    let d = debugctl(b.guest(), armed);
    &&& s.debugctl == (d != 0) && (armed ==> !s.debugctl)
    &&& v.code() != VMEXIT_INVALID ==> v.found().debugctl == d
    &&& save_defined(v.code()) ==> v.left().debugctl == if s.debugctl {
        t.guest_debugctl
    } else {
        0
    }
}

/// Guest `g`, as hv keeps it, is due in each register what state `s` holds, as a run left it
/// (`Block::settle`), and it has all 64 bits of each general register that `s` does.
#[verifier::opaque]
pub open spec fn settles(s: State, g: Guest) -> bool {
    &&& forall|r: HwReg| covered(true, r) ==> #[trigger] due(g, r) == held(s, r)
    &&& forall|n: u8| n < 16 ==> g.reg(Reg::Gpr(n)) == #[trigger] whole(s, n)
}

/// From guest `g` to `h`, hv-svm changed no register but the four that it takes for itself
/// (`adjusted`), and the pending debug exceptions, which only the block holds.
#[verifier::opaque]
pub open spec fn adjusts(g: Guest, h: Guest) -> bool {
    &&& h.syscall == g.syscall && h.spec_ctrl == g.spec_ctrl
    &&& h.cr0_owned == g.cr0_owned && h.cr4_owned == g.cr4_owned
    &&& forall|r: Reg|
        !(r is Rip || r is Rflags || r is Dr6 || r is DebugCtl || r is PendingDebug)
            ==> #[trigger] h.reg(r) == g.reg(r)
}

/// hv-svm completed an instruction of guest `g`'s, which left `h`, as hv-hwspec's models of the
/// instructions say, from `g`'s own registers (`exits::insn::complete`): a MOV from or to CR0 or CR4,
/// CLTS, LMSW, or SMSW (`exits::cr::spec::done`), or, where it doesn't fault, an RDMSR or a WRMSR of
/// IA32_EFER or a WRMSR of IA32_DEBUGCTL (`exits::msr::spec::done`). That it's the instruction at
/// the guest's RIP, and on this processor, is in that function's contract, and not said here.
pub open spec fn completes(g: Guest, h: Guest) -> bool {
    ||| exists|caps: SvmCaps, insn: Insn, len: u8, size: u8| #[trigger]
        cr_done(caps, g, insn, len, size) == Some(h)
    ||| exists|b: Block, index: u32, write: bool, len: u8|
        b.guest() == g && #[trigger] msr::done(b, index, write, len) == Some(h)
}

/// From guest `g`, as a run left it, to `h`, hv-svm did at most one thing for the guest, beside
/// changing the registers that it takes for itself (`adjusts`), and lets the guest run on
/// (`exit::Route::Again`, `Route::Step`):
/// - it completed one of the guest's instructions (`completes`);
/// - or it put into CR2 the address of the page fault that ended the run (`fault`), which its step
///   caught, and which goes to the guest (`step::finish`).
#[verifier::opaque]
pub open spec fn followed(fault: Option<u64>, g: Guest, h: Guest) -> bool {
    ||| adjusts(g, h)
    ||| exists|x: Guest, y: Guest| adjusts(g, x) && #[trigger] completes(x, y) && adjusts(y, h)
    ||| fault matches Some(a) && adjusts(g.with_reg(Reg::Cr2, a), h)
}

/// The address of the page fault that an exit with code `code` and EXITINFO2 `info2` reports, if it's
/// a page fault's (§15.12.15).
pub open spec fn fault(code: u64, info2: u64) -> Option<u64> {
    if code == VMEXIT_EXCP0 + 14 {
        Some(info2)
    } else {
        None
    }
}

/// The page fault that ended run `e`, by its address, if one did (`fault`).
pub open spec fn fault_of(e: Run) -> Option<u64> {
    fault(e.exit.exit_code, e.exit.exit_info2)
}

/// Register `r` is one that hv switches itself around a child's runs, and that hv-svm leaves alone
/// (hv-virt's `held::software` and `ControlBlock::untouched`): XCR0, an XSAVE component, IA32_TSC_AUX,
/// or IA32_XSS.
pub open spec fn spared(r: HwReg) -> bool {
    software(r) && Block::untouched(r)
}

/// The run that VMRUN `v` made.
pub open spec fn run_of(v: Vmrun) -> Run {
    Run {
        guest: v.guest(),
        found: |r: HwReg|
            if spared(r) {
                v.had().at(r)
            } else {
                held(v.found(), r)
            },
        left: |r: HwReg|
            if spared(r) {
                v.has().at(r)
            } else {
                held(v.left(), r)
            },
        given: |n: u8| whole(v.given(), n),
        taken: |n: u8| whole(v.taken(), n),
        exit: v.taken().vmcb.control,
    }
}

/// Run `e` gave guest `g` its own registers, on processor `on`: the guest found what it's due in
/// each that the processor can load (`loadable`), and hv handed over all that `g` has of each
/// general register, whatever the guest's mode has of it.
pub open spec fn finds(on: On, e: Run, g: Guest) -> bool {
    &&& forall|r: HwReg|
        covered(on.spec_ctrl, r) && loadable(on.caps, g, r) ==> #[trigger] (e.found)(r) == due(g, r)
    &&& forall|n: u8| n < 16 ==> #[trigger] (e.given)(n) == g.reg(Reg::Gpr(n))
}

/// hv took what the guest of run `e` left on processor `on` into view `g`: what it left in each
/// register, and of each general one, all that hv got back.
pub open spec fn takes(on: On, e: Run, g: Guest) -> bool {
    &&& forall|r: HwReg| covered(on.spec_ctrl, r) ==> #[trigger] (e.left)(r) == due(g, r)
    &&& forall|n: u8| n < 16 ==> #[trigger] (e.taken)(n) == g.reg(Reg::Gpr(n))
}

/// A call that made VMRUN `v`, or none, passed on what the processor held in the registers that hv
/// switches itself and hv-svm leaves alone (`spared`): the guest found what the processor held there,
/// `before`, and the processor holds what it left, `after`. If no guest ran, it holds the same as before.
pub open spec fn passed_on(v: Option<Vmrun>, before: Held, after: Held) -> bool {
    match v {
        Some(v) if v.code() != VMEXIT_INVALID => {
            &&& same::<Block>(before, v.had())
            &&& same::<Block>(v.has(), after)
        },
        _ => same::<Block>(before, after),
    }
}

/// The guest of VMRUN `v`, which entered block `b`, left XCR0 as it found it if the VMCB has XSETBV
/// exit, and IA32_XSS if it has each of the guest's writes of the MSR exit, by hv-hwspec's model
/// (`svm::intercepts`, T3), in any physical memory that holds the MSRPM of the block's filter, as
/// the processor's does (`Block::msrpm_in_memory`). No other instruction leaves another value in
/// XCR0, and one that exits doesn't write its register.
pub open spec fn unwritten(b: Block, v: Vmrun) -> bool {
    let (c, xss) = (b.page()@.control, HwReg::Msr(IA32_XSS));
    &&& exits(c, Instruction::Xsetbv) ==> v.has().at(HwReg::Xcr0) == v.had().at(HwReg::Xcr0)
    &&& (forall|pm: PhysMem| #[trigger] b.msrpm_in_memory(pm) ==> msr_exits(pm, c, IA32_XSS, true))
        ==> v.has().at(xss) == v.had().at(xss)
}

/// The processor had made the runs `was`, and has made `runs` since. In the registers that hv switches
/// itself and hv-svm leaves alone (`spared`), the first of the new ones found what the processor held,
/// `before`, and each later one what the one before it left; and what the last one left is what the
/// processor holds, `after`. If there's no new one, it holds the same as before.
#[verifier::opaque]
pub open spec fn passes(was: Seq<Run>, runs: Seq<Run>, before: Held, after: Held) -> bool {
    let n = was.len() as int;
    &&& was.is_prefix_of(runs)
    &&& runs.len() == n ==> same::<Block>(before, after)
    &&& runs.len() > n ==> {
        &&& forall|r: HwReg| spared(r) ==> #[trigger] (runs[n].found)(r) == before.at(r)
        &&& forall|k: int, r: HwReg|
            n < k < runs.len() && spared(r) ==> #[trigger] (runs[k].found)(r) == (runs[k - 1].left)(
                r,
            )
        &&& forall|r: HwReg| spared(r) ==> #[trigger] after.at(r) == (runs.last().left)(r)
    }
}

/// In RIP, RFLAGS, and DR6 (`in_vmcb`), the guest of run `e` found what the view has with which hv
/// entered it, on the bits that the registers hold: RIP past the instruction of a software event
/// that the VMRUN injects (`injected_rip`), and TF and BS as a step has them, if hv stepped the
/// guest.
pub open spec fn finds_composed(e: Run) -> bool {
    &&& (e.found)(HwReg::Rip) == injected_rip(e.guest) as int
    &&& (e.found)(HwReg::Rflags) == rflags_held(e.guest.reg(Reg::Rflags)) as int
    &&& (e.found)(HwReg::Dr(6)) == dr6_held(e.guest.reg(Reg::Dr6)) as int
}

/// View `g` has in RIP, RFLAGS, and DR6 what the guest of run `e` left there: RIP where the run's
/// exit defines it, which an intercepted #DF doesn't (`rip_defined`), and RFLAGS but for VM (bit
/// 17) where the processor ignores it, outside protected mode or in long mode
/// (`super::spec::settled_rflags`).
pub open spec fn keeps_left(e: Run, g: Guest) -> bool {
    let (x, y) = ((e.left)(HwReg::Rflags), rflags_held(g.reg(Reg::Rflags)));
    &&& rip_defined(e.exit.exit_code) ==> (e.left)(HwReg::Rip) == g.reg(Reg::Rip) as int
    &&& y & !0x2_0000u64 == x as u64 & !0x2_0000u64
    &&& bit(g.reg(Reg::Cr0), 0) && !bit(g.reg(Reg::Efer), 10) ==> y as int == x
    &&& (e.left)(HwReg::Dr(6)) == dr6_held(g.reg(Reg::Dr6)) as int
}

/// The guest of run `e`, which hv stepped with `a`, if at all, found its own value in IA32_DEBUGCTL,
/// but for BTF in a step, which runs without it (`run_msrs::spec::debugctl`).
pub open spec fn finds_debugctl(e: Run, a: Option<Armed>) -> bool {
    (e.found)(HwReg::Msr(IA32_DEBUGCTL)) == debugctl(e.guest, a is Some) as int
}

/// View `g` has in IA32_DEBUGCTL what the guest of run `e` left there, which hv stepped with `a`, if
/// at all: its own value, but for BTF, if the run cleared it, as a #DB that the guest takes does.
/// After a step, which ran without BTF, it's the guest's own again. hv takes no other bit from the
/// MSR, whose writes it intercepts (`run_msrs`).
pub open spec fn keeps_debugctl(e: Run, a: Option<Armed>, g: Guest) -> bool {
    let (d, x) = (e.guest.reg(Reg::DebugCtl), (e.left)(HwReg::Msr(IA32_DEBUGCTL)) as u64);
    g.reg(Reg::DebugCtl) == if a is Some {
        d
    } else {
        d & (x | !DEBUGCTL_BTF)
    }
}

/// hv enters the guest of run `e`, on processor `on`, again with view `h`, or has it exit so: hv
/// took what the guest left, and did at most one thing for it (`followed`). That it's what the
/// run's exit asks for, `exit::spec::taken_back` says.
pub open spec fn continues(on: On, e: Run, h: Guest) -> bool {
    exists|g: Guest| takes(on, e, g) && #[trigger] followed(fault_of(e), g, h)
}

/// Processor `on`, which had made the runs `before`, made one more, which gives `runs`, in which hv
/// entered the guest with view `t` (`Runner::enter_once`): the guest found what it was due
/// (`finds`, `finds_composed`), and hv took what it left into view `x`, if the exit defines that.
#[verifier::opaque]
pub open spec fn ran_once(
    on: On,
    before: Seq<Run>,
    runs: Seq<Run>,
    t: Guest,
    x: Option<Guest>,
) -> bool {
    &&& runs == before.push(runs.last())
    &&& runs.last().guest == t
    &&& finds(on, runs.last(), t) && finds_composed(runs.last())
    &&& x matches Some(x) ==> takes(on, runs.last(), x)
}

/// An `enter` that started with view `g0` made run `e`, on processor `on`: hv entered the guest
/// with a view of its block whose controls are the ones that `enter` started with, since only what
/// the guest's runs change differs (hv-virt's `ran`), and the event that hv plans for each entry;
/// and the guest found in each register what was due to it by that view, and in the ones that hv-svm
/// changes itself, what hv composed the VMRUN with (`finds_composed`).
pub open spec fn ran_own(on: On, g0: Guest, e: Run) -> bool {
    &&& ran(g0, Guest { injection: None, ..e.guest })
    &&& finds(on, e, e.guest) && finds_composed(e)
}

/// The guest that one `enter` started with view `g0`, where the processor had made the runs
/// `before`, ran on its own registers, and with its own controls, in each of the runs that the
/// processor made since, which gives `runs` (`ran_own`), on processor `on`:
/// hv entered the first with `g0` itself, but for the registers that it takes for itself
/// (`adjusts`), and each later one with what the one before it left (`continues`).
#[verifier::opaque]
pub open spec fn linked(on: On, before: Seq<Run>, runs: Seq<Run>, g0: Guest) -> bool {
    let n = before.len();
    &&& before.is_prefix_of(runs)
    &&& forall|k: int| n <= k < runs.len() ==> #[trigger] ran_own(on, g0, runs[k])
    &&& n < runs.len() ==> adjusts(g0, runs[n as int].guest)
    &&& forall|k: int| n < k < runs.len() ==> #[trigger] continues(on, runs[k - 1], runs[k].guest)
}

/// At an entry of an `enter` (`linked`), view `g` follows from what its last run left (`continues`),
/// or from `g0`, with which it started, if none ran yet.
#[verifier::opaque]
pub open spec fn carried(on: On, before: Seq<Run>, runs: Seq<Run>, g0: Guest, g: Guest) -> bool {
    &&& linked(on, before, runs, g0)
    &&& if runs.len() == before.len() {
        adjusts(g0, g)
    } else {
        continues(on, runs.last(), g)
    }
}

/// After a run of an `enter` (`linked`), its last so far: the guest entered it with view `t`, and hv
/// took what it left into view `x`, if the exit defines that (`ran_once`).
#[verifier::opaque]
pub open spec fn ran_last(
    on: On,
    before: Seq<Run>,
    runs: Seq<Run>,
    g0: Guest,
    t: Guest,
    x: Option<Guest>,
) -> bool {
    &&& linked(on, before, runs, g0)
    &&& before.len() < runs.len()
    &&& runs.last().guest == t
    &&& x matches Some(x) ==> takes(on, runs.last(), x)
}

/// An `enter` (`linked`) returned exit `exit`, and left view `g`:
/// - if it made no run, the same is due to the guest as before, and the exit is no run's;
/// - if it did, what the last one left is due to the guest next, as `carried` has it, and exactly
///   that if hv sees the last run's exit with what the guest left (`reported`), and completed no
///   instruction since;
/// - or nothing that the last one left is kept, since its exit, a shutdown, doesn't define it, or
///   since hv gave up on the exit. The `enter` then ends with a triple fault or an unsupported
///   exit, and hv put the block back as that run entered it, so that what that run found is due to
///   the guest again.
#[verifier::opaque]
pub open spec fn ended(
    on: On,
    before: Seq<Run>,
    runs: Seq<Run>,
    g0: Guest,
    g: Guest,
    exit: Exit,
    reported: bool,
) -> bool {
    &&& linked(on, before, runs, g0)
    &&& if runs.len() == before.len() {
        !reported && adjusts(g0, g)
    } else {
        ||| continues(on, runs.last(), g) && (reported ==> takes(on, runs.last(), g))
        ||| !reported && (exit is TripleFault || exit is Unsupported) && adjusts(
            runs.last().guest,
            g,
        )
    }
}

} // verus!
