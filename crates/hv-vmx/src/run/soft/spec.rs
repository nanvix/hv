// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a guest must find at each of its entries in the registers that hv-vmx's code switches (T6,
//! `due`), the soft ones and the general ones (`covered`), and what one entry did with them: the
//! guest ran, found that, and is due next what it left (`ran`); or hv put its block back, so that
//! the same is due to it again, but for the root's soft registers (`put_back`); or it didn't run,
//! and the same still is (`waits`). And what a guest ran with (`ran_as`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::regs::{Mode, Reg, entry_loads, exit_overwrites, gpr_held};
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::exits::msr_access_exits;
use hv_intrinsics::vmx::Switch;
use hv_virt::held::{Held, software};
use vstd::prelude::*;

use super::{RegFile, Run, SoftSwitch};
use crate::filter::Filter;
use crate::run::{Exit, NotRun};
use crate::vmcs::spec::code_switches;
use crate::vmcs::{SOFT_CR2, SOFT_DR0, SOFT_DR1, SOFT_DR2, SOFT_DR3, SOFT_DR6, Soft, Vmcs};

verus! {

/// IA32_SPEC_CTRL, which the entry and exit code switches between the guest's value and hv's
/// (`vmx::Switch`).
pub spec const SPEC_CTRL: Reg = Reg::Msr(0x48);

/// Run `run` was of shadow `v`'s guest, a child's if `child`, as hv has to prepare one
/// (`Prepared::ok`), with `before` as the entry and exit code's switch, which the run left as
/// `after`. If hv switches IA32_SPEC_CTRL, the guest found there the value that `before` has for
/// it, and left the one that `after` has.
pub open spec fn ran_as(run: Run, v: Vmcs, child: bool, before: Switch, after: Switch) -> bool {
    &&& run.prepared.ok(v.launched)
    &&& run.prepared.vmcs == v
    &&& run.prepared.child == child
    &&& run.prepared.switch == before
    &&& before.spec_ctrl ==> {
        &&& (run.found)(SPEC_CTRL) == before.guest_spec_ctrl
        &&& (run.left)(SPEC_CTRL) == after.guest_spec_ctrl
    }
}

/// Register `r` is a soft one (`vmcs::Soft`): CR2, DR0 to DR3, or DR6.
pub open spec fn soft(r: Reg) -> bool {
    match r {
        Reg::Cr2 => true,
        Reg::Dr(n) => n < 4 || n == 6,
        _ => false,
    }
}

/// Register `r` is a general one that the entry and exit stubs switch: any but RSP, number 4, which
/// the VM transitions do.
pub open spec fn general(r: Reg) -> bool {
    match r {
        Reg::Gpr(n) => n < 16 && n != 4,
        _ => false,
    }
}

/// Register `r` is one that this module speaks of: hv-vmx's code switches it, as a soft or a
/// general one (`vmcs::spec::code_switches`). IA32_SPEC_CTRL, which the stubs switch too, isn't:
/// `ran_as` speaks of it.
pub open spec fn covered(r: Reg) -> bool {
    code_switches(r, false)
}

/// General register `r` of `gprs`, a guest's in the order of their numbers.
pub open spec fn gpr(gprs: [u64; 16], r: Reg) -> u64 {
    match r {
        Reg::Gpr(n) => gprs@[n as int],
        _ => 0,
    }
}

/// The part of `x`, which register `r` holds, that a guest in mode `m` has: of a general register,
/// what hv-hwspec's `gpr_held` gives, since the rest is undefined in that mode, and of a soft one,
/// all of it.
pub open spec fn in_mode(m: Mode, r: Reg, x: int) -> int {
    match r {
        Reg::Gpr(n) => gpr_held(m, n, x as u64) as int,
        _ => x,
    }
}

/// No VM transition changes register `r`, whatever the VMCS's controls: in hv-hwspec's model, no
/// VM entry loads it, and no VM exit overwrites it.
pub open spec fn unswitched(r: Reg) -> bool {
    forall|c: VmcsControls|
        #![trigger entry_loads(c, r)]
        #![trigger exit_overwrites(c, r)]
        !entry_loads(c, r) && !exit_overwrites(c, r)
}

/// In the registers that hv switches itself (`held::software`), run `run`'s guest found what the
/// processor held, `before`, and what it left there is what the processor holds, `after`.
pub open spec fn passed_on(run: Run, before: Held, after: Held) -> bool {
    &&& forall|r: Reg| software(r) ==> #[trigger] (run.found)(r) == before.at(r)
    &&& forall|r: Reg| software(r) ==> #[trigger] after.at(r) == (run.left)(r)
}

/// An entry of a processor that had made the runs `was` made one more, which gives `runs`, to whose
/// guest it passed what the processor held (`passed_on`), or none, and then the processor holds the
/// same as before.
#[verifier::opaque]
pub open spec fn passes(was: Seq<Run>, runs: Seq<Run>, before: Held, after: Held) -> bool {
    if runs == was {
        after == before
    } else {
        runs == was.push(runs.last()) && passed_on(runs.last(), before, after)
    }
}

/// Soft register `r` of `s`.
pub open spec fn at(s: Soft, r: Reg) -> u64 {
    match r {
        Reg::Dr(n) => if n == 6 {
            s.dr6
        } else {
            s.dr@[n as int]
        },
        _ => s.cr2,
    }
}

/// The bit of soft register `r` in `Vmcs::soft_set`.
pub open spec fn bit(r: Reg) -> u8 {
    match r {
        Reg::Dr(n) => if n == 0 {
            SOFT_DR0
        } else if n == 1 {
            SOFT_DR1
        } else if n == 2 {
            SOFT_DR2
        } else if n == 3 {
            SOFT_DR3
        } else {
            SOFT_DR6
        },
        _ => SOFT_CR2,
    }
}

/// What processor `regs` holds in soft register `r` once hv has loaded `v` into it: `v`, but for
/// DR6, of which hv writes the low 32 bits, and of those the processor fixes some (`RegFile::dr6`).
pub open spec fn loaded<R: RegFile>(regs: R, r: Reg, v: u64) -> u64 {
    if r == Reg::Dr(6) {
        regs.dr6(v & 0xffff_ffff)
    } else {
        v
    }
}

/// A guest that runs with controls `c` and filter `f` exits at each of its writes of MSR `msr`, by
/// hv-hwspec's model (`vmx::exits`, T3), in any physical memory that holds the filter's MSR bitmap,
/// as the processor's does (`Filter::msr_in_memory`).
pub open spec fn writes_exit(c: VmcsControls, f: Filter, msr: u32) -> bool {
    forall|pm: PhysMem| #[trigger] f.msr_in_memory(pm) ==> msr_access_exits(pm, c, msr, true)
}

/// Processor `b` fixes the same of DR6's bits as `a` does, as one processor always does.
pub open spec fn same_dr6<R: RegFile>(a: R, b: R) -> bool {
    forall|v: u64| #[trigger] b.dr6(v) == a.dr6(v)
}

/// What a guest's shadow says of the registers that hv-vmx's code switches: the values of the soft
/// ones (`Vmcs::soft`), and which of them hv set since the guest last ran (`Vmcs::soft_set`); the
/// values of the general ones (`Vmcs::gprs`); and whether the guest is a child.
pub ghost struct Own {
    pub soft: Soft,
    pub set: u8,
    pub gprs: [u64; 16],
    pub child: bool,
}

/// `Own` of shadow `v`, a child's if `child`.
pub open spec fn own(v: Vmcs, child: bool) -> Own {
    Own { soft: v.soft, set: v.soft_set, gprs: v.gprs, child }
}

/// What guest `g` must find in register `r`, one that hv-vmx's code switches (`covered`), at its
/// next entry on the processor whose switch is `s`, unless hv sets the register before then (T6),
/// always its own value:
/// - in a general register, the one that its shadow holds, of which it finds the part that its mode
///   has then (`in_mode`);
/// - in a soft register, for a child, the one that its shadow holds too;
/// - in a soft register, for the root, the one that hv set since the root last ran, which its
///   shadow holds, or else the one that the root left (`SoftSwitch::roots`).
pub open spec fn due<R: RegFile>(s: SoftSwitch<R>, g: Own, r: Reg) -> int {
    if general(r) {
        gpr(g.gprs, r) as int
    } else if g.child || g.set & bit(r) != 0 {
        s.loaded(r, at(g.soft, r)) as int
    } else {
        s.roots(r)
    }
}

/// From switch `s` to switch `t`, an entry of guest `g` left what's due to every other guest as it
/// was: to each child, and, if `g` is a child, to the root.
pub open spec fn others_keep<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>) -> bool {
    forall|o: Own, r: Reg|
        covered(r) && (o.child || g.child) ==> #[trigger] due(t, o, r) == due(s, o, r)
}

/// From switch `s` and guest `g` to switch `t` and guest `h`, the guest ran once: it found what was
/// due to it in each register, and what it left there is due to it next, each on the bits that its
/// mode has then (`in_mode`). In the other bits of the general registers, too, hv handed over what
/// was due to it, and what hv got back is due to it next. Its shadow holds that for the general
/// registers, and a child's for the soft ones too. Every other guest keeps its own.
#[verifier::opaque]
pub open spec fn ran<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>, h: Own) -> bool {
    let run = t.runs().last();
    &&& t.runs() == s.runs().push(run)
    &&& h.child == g.child && h.set == 0
    &&& forall|r: Reg|
        covered(r) ==> #[trigger] (run.found)(r) == in_mode(run.entered_in(), r, due(s, g, r))
    &&& forall|r: Reg|
        covered(r) ==> in_mode(run.exited_in, r, due(t, h, r)) == #[trigger] (run.left)(r)
    &&& forall|r: Reg| general(r) ==> #[trigger] gpr(run.given, r) == due(s, g, r)
    &&& forall|r: Reg| general(r) ==> due(t, h, r) == #[trigger] gpr(run.taken, r)
    &&& g.child ==> forall|r: Reg| soft(r) ==> at(h.soft, r) == #[trigger] (run.left)(r)
    &&& others_keep(s, g, t)
}

/// As `ran`, but hv put back what the guest's shadow held before the run, so that is due to it
/// again: a child's in every register, and the root's in the general ones. The root's soft
/// registers stay in the processor as it left them.
#[verifier::opaque]
pub open spec fn put_back<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>, h: Own) -> bool {
    let run = t.runs().last();
    &&& t.runs() == s.runs().push(run)
    &&& h.child == g.child && h.soft == g.soft && h.gprs == g.gprs
    &&& forall|r: Reg|
        covered(r) ==> #[trigger] (run.found)(r) == in_mode(run.entered_in(), r, due(s, g, r))
    &&& forall|r: Reg| general(r) ==> #[trigger] gpr(run.given, r) == due(s, g, r)
    &&& !g.child ==> forall|r: Reg| soft(r) ==> due(t, h, r) == #[trigger] (run.left)(r)
    &&& others_keep(s, g, t)
}

/// From switch `s` and guest `g` to switch `t` and guest `h`, the guest didn't run: what was due to
/// it still is, and every other guest keeps its own.
#[verifier::opaque]
pub open spec fn waits<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>, h: Own) -> bool {
    &&& t.runs() == s.runs()
    &&& h.child == g.child && h.soft == g.soft && h.gprs == g.gprs
    &&& forall|r: Reg| covered(r) ==> #[trigger] due(t, h, r) == due(s, g, r)
    &&& others_keep(s, g, t)
}

/// From switch `s` and guest `g` to switch `t` and guest `h`, the guest had one entry, however it
/// ended.
pub open spec fn one_entry<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>, h: Own) -> bool {
    waits(s, g, t, h) || ran(s, g, t, h) || put_back(s, g, t, h)
}

/// What `run` does with the registers that hv-vmx's code switches when it returns `r`, from switch
/// `s` and guest `g` to switch `t` and guest `h` (T6): the guest of an exit ran, and one that `run`
/// refused, or that the gate held back, waits. A VMX instruction that fails may come before the run
/// or after it.
#[verifier::opaque]
pub open spec fn switched<R: RegFile>(
    r: Result<Exit, NotRun>,
    s: SoftSwitch<R>,
    g: Own,
    t: SoftSwitch<R>,
    h: Own,
) -> bool {
    match r {
        Ok(_) => ran(s, g, t, h),
        Err(NotRun::Failed(_)) => ran(s, g, t, h) || waits(s, g, t, h),
        Err(_) => waits(s, g, t, h),
    }
}

} // verus!
