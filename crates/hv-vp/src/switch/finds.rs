// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child runs on its own registers, and they're the ones that hv-spec's model of its VP has (T6,
//! #3026).
//!
//! `child::runs` says in hv's terms what a child's runs find in the CPU's registers, and what they
//! leave there: what hv's record of the VP has, and what the CPU held. This module says it in
//! hv-spec's terms, of every register that a child reaches without an exit (`spec::reachable`), but
//! for the few that hv-virt's interface leaves out (`told`, `lemma_told`). `own` is what the CPU
//! must hold in a register for a VP that has given registers in hv-spec's model.
//!
//! The first run of an entry finds that for the registers of the VP's record as hv enters it
//! (`finds`), and at the exit, the record has what the last run left (`leaves`). At an exit that hv
//! may have made itself, such as an NMI's, it has that, or what hv made of it (`ends`), and an
//! entry that made no run leaves the record's as they were (`stays`). A later run of the same
//! entry, which only hv-svm makes, goes on from the one before it (`goes_on`). `lemma_runs` proves
//! it of an entry, given that the record has what the CPU holds of the VP before the entry and
//! after it. `run` takes it along a dispatch's run, where that's so at each entry, and where
//! hv-spec's VP has the registers that the record does.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::regs::{IA32_DEBUGCTL, Reg as HwReg};
use hv_spec::abi::apic::vlapic_names;
use hv_spec::abi::reg_value;
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use hv_virt::guest::Reg;
use hv_virt::guest::proofs::{lemma_regs, lemma_regs_wf};
use hv_virt::guest::spec::{Guest, SyscallMsrs, regs as guest_regs};
use hv_virt::held::{Held, software};
use hv_virt::processor::{Processor, kept};

use super::held::{component, due, recorded, stands, syscalls};
use super::proofs::{lemma_disjoint, lemma_switched, lemma_switched_msrs};
use super::spec::{reachable, software_msr, software_switched};
use super::view::{hw, lemma_held, lemma_loaded, msr_name, msr_slot};
use super::{IA32_CSTAR, IA32_FMASK, IA32_KERNEL_GS_BASE, IA32_LSTAR, IA32_STAR};
use crate::child::runs;
use crate::record::Record;
use crate::record::proofs::lemma_reg_of;
use crate::record::spec::{determined, reg_of};
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{held, loc, name_of, plain, segment_index};

pub mod run;

verus! {

/// hv's view of the guest of a child's VP whose registers hv-spec's model has as `regs`, as far as
/// a backend `B` switches them: its registers as hv holds them (`record::spec::reg_of`), the
/// SYSCALL MSRs and IA32_KERNEL_GS_BASE, where `B` switches those, and `spec_ctrl` in
/// IA32_SPEC_CTRL, which the model doesn't hold.
pub open spec fn guest_of<B: ControlBlock>(regs: Regs, spec_ctrl: u64) -> Guest {
    let msr = |index: u32| reg_value(regs, msr_name(index)) as u64;
    Guest {
        regs: Map::new(guest_regs(), |r: Reg| reg_of(regs, r, B::spec_fixed())),
        syscall: if B::switches_syscall() {
            Some(
                SyscallMsrs {
                    star: msr(IA32_STAR),
                    lstar: msr(IA32_LSTAR),
                    cstar: msr(IA32_CSTAR),
                    fmask: msr(IA32_FMASK),
                    kernel_gs_base: msr(IA32_KERNEL_GS_BASE),
                },
            )
        } else {
            None
        },
        spec_ctrl,
        ..arbitrary()
    }
}

/// What the CPU must hold in register `r`, one that a child reaches without an exit, for a VP to
/// run on its own registers, which hv-spec's model has as `regs`. It's a number in the form in
/// which hv says what a guest finds (`Processor::found`):
/// - in one that hv switches itself (`software_switched`), the model's value, or, for an XSAVE
///   component, what XRSTOR loads of the model's XSAVE state (`held::component`);
/// - in one that the backend switches, what an entry loads for the VP's guest (`guest_of`): in CR0
///   and CR4, with the bits that hv owns as hv sets them (`reg_of`).
///
/// Three things aren't in the model's registers. Two are from hv's record `rec` of the VP: which
/// XSAVE components its CPUID enables, and its IA32_SPEC_CTRL. And IA32_DEBUGCTL is 0 for every child
/// (`reg_of`).
pub open spec fn own<B: ControlBlock>(regs: Regs, rec: Record<B>, r: HwReg) -> int {
    if software_switched::<B>(r) {
        let values = hw(regs, r, B::spec_fixed());
        match r {
            HwReg::Xstate(i) => component(rec.limits.features, values, i),
            _ => values[0],
        }
    } else {
        B::held(guest_of::<B>(regs, rec.block.guest().spec_ctrl), r)
    }
}

/// Registers `regs` of hv-spec's model are the ones that hv's record `rec` of the VP holds, but for
/// those that no register of the CPU has: a stage B VP's vLAPIC, which its APIC side has, and the
/// VP's pending interruption, which hv injects.
pub open spec fn same_regs<B: ControlBlock>(regs: Regs, rec: Record<B>) -> bool {
    forall|n: nat|
        !vlapic_names().contains(n) && n != name::PENDING_INTERRUPTION.0 && n
            != name::PENDING_INTERRUPTION_ORIGIN.0 ==> #[trigger] reg_value(regs, n) == reg_value(
            held(rec, rec.limits.features),
            n,
        )
}

/// hv's proofs tell of register `r` of the VP of record `rec` on a CPU `on`: of one that hv
/// switches itself, but for an XSAVE component that the VP's CPUID doesn't enable
/// (`held::recorded`), and of one that the backend switches, where hv-virt's interface does
/// (`Processor::exact`).
pub open spec fn told<P: Processor>(on: P::On, rec: Record<P::Block>, r: HwReg) -> bool {
    if software_switched::<P::Block>(r) {
        recorded(rec, r)
    } else {
        P::exact(on, r)
    }
}

/// The guest of run `e` on a CPU `on` found its own registers, those of record `rec` and of
/// hv-spec's VP (`same_regs`), in each that hv tells of (`told`), if an entry loads it
/// (`Processor::loads`).
pub open spec fn finds<P: Processor>(on: P::On, e: P::Run, rec: Record<P::Block>) -> bool {
    forall|regs: Regs, r: HwReg|
        #![trigger same_regs(regs, rec), P::found(e, r)]
        same_regs(regs, rec) && told::<P>(on, rec, r) && (software_switched::<P::Block>(r)
            || P::loads(on, rec.block.guest(), r)) ==> P::found(e, r) == own(regs, rec, r)
}

/// The guest of run `e` on a CPU `on` left its own registers as record `rec` has them, and
/// hv-spec's VP (`same_regs`), in each that hv tells of (`told`), but for the bits of CR0 and CR4
/// that hv owns, which stay hv's (hv-virt's `kept`).
pub open spec fn leaves<P: Processor>(on: P::On, e: P::Run, rec: Record<P::Block>) -> bool {
    forall|regs: Regs, r: HwReg|
        #![trigger same_regs(regs, rec), P::left(e, r)]
        same_regs(regs, rec) && told::<P>(on, rec, r) ==> kept(
            rec.block.guest(),
            r,
            P::left(e, r),
            own(regs, rec, r),
        )
}

/// Record `rec` has the VP's own registers as run `e`, the last one of an entry on a CPU `on`, left
/// them, at the entry's exit `exit`, whichever it is:
/// - in each register that hv switches itself, what the run left;
/// - in the ones that the backend switches, what the run left, or what hv made of it
///   (`Processor::takes`), such as an instruction of the guest's completed;
/// - or, where hv gave up on the run, with an unsupported exit or a triple fault, what the run
///   found in these.
///
/// `leaves` says more of an exit that hv can't make itself (`Exit::may_be_made`).
pub open spec fn ends<P: Processor>(
    on: P::On,
    e: P::Run,
    rec: Record<P::Block>,
    exit: Exit,
) -> bool {
    &&& forall|regs: Regs, r: HwReg|
        #![trigger same_regs(regs, rec), P::left(e, r)]
        same_regs(regs, rec) && software_switched::<P::Block>(r) && recorded(rec, r) ==> P::left(
            e,
            r,
        ) == own(regs, rec, r)
    &&& P::takes(on, e, rec.block.guest()) || {
        &&& exit is Unsupported || exit is TripleFault
        &&& forall|regs: Regs, r: HwReg|
            #![trigger same_regs(regs, rec), P::found(e, r)]
            same_regs(regs, rec) && !software_switched::<P::Block>(r) && P::exact(on, r)
                && P::loads(on, rec.block.guest(), r) ==> P::found(e, r) == own(regs, rec, r)
    }
}

/// Record `b` has the same registers for the VP's runs on a CPU `on` as record `a` does, in each
/// that hv tells of (`told`).
pub open spec fn stays<P: Processor>(on: P::On, a: Record<P::Block>, b: Record<P::Block>) -> bool {
    forall|x: Regs, y: Regs, r: HwReg|
        #![trigger same_regs(x, a), same_regs(y, b), told::<P>(on, b, r)]
        same_regs(x, a) && same_regs(y, b) && told::<P>(on, a, r) && told::<P>(on, b, r) ==> own(
            y,
            b,
            r,
        ) == own(x, a, r)
}

/// The guest of run `f`, which a CPU `on` made right after run `e` in the same entry, went on from
/// what it had left there: with that, in each register that hv switches itself, and in the ones
/// that the backend switches, with what the backend made of it (`Processor::goes_on`).
pub open spec fn goes_on<P: Processor>(on: P::On, e: P::Run, f: P::Run) -> bool {
    &&& P::goes_on(on, e, f)
    &&& forall|r: HwReg|
        software_switched::<P::Block>(r) ==> #[trigger] P::found(f, r) == P::left(e, r)
}

/// Of the registers that a child reaches without an exit, hv tells of each (`told`) but an XSAVE
/// component that the VP's CPUID doesn't enable, and DR6, RIP, RFLAGS, and IA32_DEBUGCTL, of which
/// hv-virt's interface doesn't say whether a backend's `Processor::exact` has them (`lemma_exact`):
/// hv-vmx's has all but DR6, and hv-svm's none. And an entry loads each that hv tells of, but, as
/// far as the APM says, an LSTAR, a CSTAR, and an IA32_KERNEL_GS_BASE that SVM's VMLOAD finds in
/// the block, unless the address is canonical.
pub proof fn lemma_told<P: Processor>(on: P::On, rec: Record<P::Block>, r: HwReg)
    requires
        reachable(r, P::switches_spec_ctrl(on)),
        recorded(rec, r),
        !(r is Rip || r is Rflags || r == HwReg::Dr(6) || r == HwReg::Msr(IA32_DEBUGCTL)),
    ensures
        told::<P>(on, rec, r),
        r == HwReg::Msr(IA32_LSTAR) || r == HwReg::Msr(IA32_CSTAR) || r == HwReg::Msr(
            IA32_KERNEL_GS_BASE,
        ) || P::loads(on, rec.block.guest(), r),
{
    lemma_switched::<P::Block>(r, P::switches_spec_ctrl(on));
    P::lemma_exact(on, rec.block.guest(), r);
}

/// Registers that are a record's but for the ones that no register of the CPU has (`same_regs`)
/// have the record's value of each name that `own` reads: none is one of the vLAPIC's.
proof fn lemma_names<B: ControlBlock>(regs: Regs, rec: Record<B>, n: nat)
    requires
        same_regs(regs, rec),
        n < 0x8_0003 || 0x8_0004 <= n < 0x8_000c || n == name::TSC_AUX.0 || n == name::XSS.0 || n
            == XSAVE_REST,
        n != name::PENDING_INTERRUPTION.0,
    ensures
        reg_value(regs, n) == reg_value(held(rec, rec.limits.features), n),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert(!vlapic_names().contains(n));
}

/// hv's view of the guest whose registers hv-spec's model has as `regs` (`guest_of`) has the
/// registers of record `rec`'s guest, if the record has `regs`, too (`same_regs`), and its control
/// block has the record's SYSCALL MSRs, where the backend switches those.
proof fn lemma_guest<B: ControlBlock>(regs: Regs, rec: Record<B>)
    requires
        same_regs(regs, rec),
        determined(rec.block.guest(), B::spec_fixed()),
        B::switches_syscall() ==> rec.block.guest().syscall == Some(syscalls(rec)),
    ensures
        ({
            let (g, h) = (guest_of::<B>(regs, rec.block.guest().spec_ctrl), rec.block.guest());
            &&& forall|x: Reg| #[trigger] g.reg(x) == h.reg(x)
            &&& g.syscall == h.syscall
        }),
{
    let (g, h) = (guest_of::<B>(regs, rec.block.guest().spec_ctrl), rec.block.guest());
    let now = held(rec, rec.limits.features);
    assert forall|x: Reg| #[trigger] g.reg(x) == h.reg(x) by {
        if x.wf() {
            lemma_regs(x);
            lemma_reg_of(rec, x);
            match x {
                Reg::Cr0 => lemma_names(regs, rec, name::CR0.0 as nat),
                Reg::Cr4 => lemma_names(regs, rec, name::CR4.0 as nat),
                Reg::Base(s) | Reg::Limit(s) | Reg::Selector(s) | Reg::Attributes(s) => {
                    lemma_names(regs, rec, (name::ES.0 + segment_index(s)) as nat);
                },
                Reg::GdtrBase | Reg::GdtrLimit => lemma_names(regs, rec, name::GDTR.0 as nat),
                Reg::IdtrBase | Reg::IdtrLimit => lemma_names(regs, rec, name::IDTR.0 as nat),
                _ => if plain(x) {
                    lemma_names(regs, rec, name_of(Loc::Block(x)));
                },
            }
        } else {
            if guest_regs().contains(x) {
                lemma_regs_wf(x);
            }
            rec.block.lemma_absent();
        }
    }
    rec.block.lemma_syscall();
    assert forall|index: u32| software_msr(index) implies reg_value(
        regs,
        #[trigger] msr_name(index),
    ) == rec.msrs[msr_slot(index)] by {
        lemma_names(regs, rec, msr_name(index));
        lemma_held(rec, Set::empty(), msr_name(index));
        assert(loc(msr_name(index)) == Loc::Msr(msr_slot(index) as usize));
    }
}

/// What the CPU must hold for the VP to run on its own registers, by hv-spec's model of it (`own`),
/// is what hv's record of the VP has for it, `held::due` or its control block's
/// `ControlBlock::held`.
proof fn lemma_own<P: Processor>(on: P::On, regs: Regs, rec: Record<P::Block>, r: HwReg)
    requires
        same_regs(regs, rec),
        determined(rec.block.guest(), P::Block::spec_fixed()),
        P::Block::switches_syscall() ==> rec.block.guest().syscall == Some(syscalls(rec)),
    ensures
        own(regs, rec, r) == if software_switched::<P::Block>(r) {
            due(rec, r)
        } else {
            P::Block::held(rec.block.guest(), r)
        },
{
    if software_switched::<P::Block>(r) {
        let fixed = P::Block::spec_fixed();
        let now = held(rec, rec.limits.features);
        lemma_switched_msrs();
        lemma_loaded(rec, Set::empty(), r);
        assert(rec.view(Set::empty()).regs == now);
        match r {
            HwReg::Xcr0 => lemma_names(regs, rec, name::XFEM.0 as nat),
            HwReg::Xstate(_) => {
                lemma_names(regs, rec, XSAVE_REST);
                assert forall|k: int| 0 <= k < 16 implies #[trigger] reg_value(
                    regs,
                    (name::XMM0.0 + k) as nat,
                ) == reg_value(now, (name::XMM0.0 + k) as nat) by {
                    lemma_names(regs, rec, (name::XMM0.0 + k) as nat);
                }
                assert(hw(regs, r, fixed) =~= hw(now, r, fixed));
            },
            HwReg::Msr(index) => lemma_names(regs, rec, msr_name(index)),
            _ => {},
        }
    } else {
        lemma_guest(regs, rec);
        let g = guest_of::<P::Block>(regs, rec.block.guest().spec_ctrl);
        P::lemma_held(on, g, rec.block.guest(), r);
    }
}

/// `lemma_runs`, for what the record has at an entry's exit, whichever it is (`ends`).
proof fn lemma_ends<P: Processor>(
    on: P::On,
    n: int,
    runs: Seq<P::Run>,
    had: (Held, Held),
    a: Record<P::Block>,
    b: Record<P::Block>,
    exit: Exit,
)
    requires
        0 <= n < runs.len(),
        runs::on_own::<P>(on, n, runs, had, a.block.guest(), b.block.guest(), exit),
        stands(b, had.1),
    ensures
        ends::<P>(on, runs.last(), b, exit),
{
    reveal(runs::on_own);
    let e = runs.last();
    assert forall|regs: Regs, r: HwReg|
        #![trigger same_regs(regs, b), P::left(e, r)]
        same_regs(regs, b) && software_switched::<P::Block>(r) && recorded(b, r) implies P::left(
        e,
        r,
    ) == own(regs, b, r) by {
        lemma_own::<P>(on, regs, b, r);
        lemma_disjoint::<P::Block>(r, true);
        assert(had.1.at(r) == P::left(e, r));
    }
    if !P::takes(on, e, b.block.guest()) {
        assert forall|regs: Regs, r: HwReg|
            #![trigger same_regs(regs, b), P::found(e, r)]
            same_regs(regs, b) && !software_switched::<P::Block>(r) && P::exact(on, r) && P::loads(
                on,
                b.block.guest(),
                r,
            ) implies P::found(e, r) == own(regs, b, r) by {
            lemma_own::<P>(on, regs, b, r);
        }
    }
}

/// An entry in which the child ran on its own registers, as `child::runs` has it, is one on
/// hv-spec's VP's: its first run found what record `a` has, if the CPU held that before the entry
/// (`stands`), and its last one left what record `b` has, if the CPU held that after it, as `ends`
/// and `leaves` say. The CPU made `runs`, and the entry the ones from `n` on. If it made none, `b`
/// has what `a` did.
pub proof fn lemma_runs<P: Processor>(
    on: P::On,
    n: int,
    runs: Seq<P::Run>,
    had: (Held, Held),
    a: Record<P::Block>,
    b: Record<P::Block>,
    exit: Exit,
)
    requires
        0 <= n,
        runs::on_own::<P>(on, n, runs, had, a.block.guest(), b.block.guest(), exit),
        stands(a, had.0),
        stands(b, had.1),
    ensures
        runs.len() > n ==> finds::<P>(on, runs[n], a) && ends::<P>(on, runs.last(), b, exit),
        runs.len() == n ==> stays::<P>(on, a, b),
        forall|k: int| n < k < runs.len() ==> goes_on::<P>(on, runs[k - 1], #[trigger] runs[k]),
        !exit.may_be_made() ==> runs.len() > n && leaves::<P>(on, runs.last(), b),
{
    reveal(runs::on_own);
    assert forall|r: HwReg| #[trigger] software_switched::<P::Block>(r) implies software(r)
        && P::Block::untouched(r) by {
        lemma_disjoint::<P::Block>(r, true);
    }
    if runs.len() > n {
        assert forall|regs: Regs, r: HwReg|
            #![trigger same_regs(regs, a), P::found(runs[n], r)]
            same_regs(regs, a) && told::<P>(on, a, r) && (software_switched::<P::Block>(r)
                || P::loads(on, a.block.guest(), r)) implies P::found(runs[n], r) == own(
            regs,
            a,
            r,
        ) by {
            lemma_own::<P>(on, regs, a, r);
            if software_switched::<P::Block>(r) {
                assert(P::found(runs[n], r) == had.0.at(r));
            }
        }
    }
    if runs.len() == n {
        assert forall|x: Regs, y: Regs, r: HwReg|
            #![trigger same_regs(x, a), same_regs(y, b), told::<P>(on, b, r)]
            same_regs(x, a) && same_regs(y, b) && told::<P>(on, a, r) && told::<P>(
                on,
                b,
                r,
            ) implies own(y, b, r) == own(x, a, r) by {
            lemma_own::<P>(on, x, a, r);
            lemma_own::<P>(on, y, b, r);
            if software_switched::<P::Block>(r) {
                assert(had.1.at(r) == had.0.at(r));
            }
        }
    } else {
        lemma_ends::<P>(on, n, runs, had, a, b, exit);
    }
    if !exit.may_be_made() {
        assert forall|regs: Regs, r: HwReg|
            #![trigger same_regs(regs, b), P::left(runs.last(), r)]
            same_regs(regs, b) && told::<P>(on, b, r) implies kept(
            b.block.guest(),
            r,
            P::left(runs.last(), r),
            own(regs, b, r),
        ) by {
            lemma_own::<P>(on, regs, b, r);
            if software_switched::<P::Block>(r) {
                assert(had.1.at(r) == P::left(runs.last(), r));
            }
        }
    }
}

} // verus!
