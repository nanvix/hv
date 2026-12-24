// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a guest must find in the soft registers at each of its entries (T6, `due`), and what one
//! entry did with them: the guest ran, found that, and is due next what it left (`ran`); or hv put
//! its block back, so that the same is due to it again (`put_back`); or it didn't run, and the same
//! still is (`waits`).

use hv_hwspec::regs::{Reg, entry_loads, exit_overwrites};
use hv_hwspec::vmx::controls::VmcsControls;
use vstd::prelude::*;

use super::{RegFile, SoftSwitch};
use crate::run::{Exit, NotRun};
use crate::vmcs::{SOFT_CR2, SOFT_DR0, SOFT_DR1, SOFT_DR2, SOFT_DR3, SOFT_DR6, Soft, Vmcs};

verus! {

/// Register `r` is a soft one (`vmcs::Soft`): CR2, DR0 to DR3, or DR6.
pub open spec fn soft(r: Reg) -> bool {
    match r {
        Reg::Cr2 => true,
        Reg::Dr(n) => n < 4 || n == 6,
        _ => false,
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

/// Processor `b` fixes the same of DR6's bits as `a` does, as one processor always does.
pub open spec fn same_dr6<R: RegFile>(a: R, b: R) -> bool {
    forall|v: u64| #[trigger] b.dr6(v) == a.dr6(v)
}

/// What a guest's shadow says of its soft registers: their values (`Vmcs::soft`), which of them hv
/// set since the guest last ran (`Vmcs::soft_set`), and whether the guest is a child.
pub ghost struct Own {
    pub soft: Soft,
    pub set: u8,
    pub child: bool,
}

/// `Own` of shadow `v`, a child's if `child`.
pub open spec fn own(v: Vmcs, child: bool) -> Own {
    Own { soft: v.soft, set: v.soft_set, child }
}

/// What guest `g` must find in soft register `r` at its next entry on the processor whose switch is
/// `s`, unless hv sets the register before then (T6):
/// - a child, its own value, which its shadow holds;
/// - the root, its own too: the one that hv set since the root last ran, which its shadow holds, or
///   else the one that the root left (`SoftSwitch::roots`).
pub open spec fn due<R: RegFile>(s: SoftSwitch<R>, g: Own, r: Reg) -> int {
    if g.child || g.set & bit(r) != 0 {
        s.loaded(r, at(g.soft, r)) as int
    } else {
        s.roots(r)
    }
}

/// From switch `s` to switch `t`, an entry of guest `g` left what's due to every other guest as it
/// was: to each child, and, if `g` is a child, to the root.
pub open spec fn others_keep<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>) -> bool {
    forall|o: Own, r: Reg|
        soft(r) && (o.child || g.child) ==> #[trigger] due(t, o, r) == due(s, o, r)
}

/// From switch `s` and guest `g` to switch `t` and guest `h`, the guest ran once: it found what was
/// due to it in each soft register, and what it left there, which a child's shadow holds then, is
/// due to it next. Every other guest keeps its own.
#[verifier::opaque]
pub open spec fn ran<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>, h: Own) -> bool {
    let run = t.runs().last();
    &&& t.runs() == s.runs().push(run)
    &&& h.child == g.child && h.set == 0
    &&& forall|r: Reg| soft(r) ==> #[trigger] (run.found)(r) == due(s, g, r)
    &&& forall|r: Reg| soft(r) ==> due(t, h, r) == #[trigger] (run.left)(r)
    &&& g.child ==> forall|r: Reg| soft(r) ==> at(h.soft, r) == #[trigger] (run.left)(r)
    &&& others_keep(s, g, t)
}

/// As `ran`, but hv put back what the child's shadow held before the run, so that is due to the
/// child again. The root's stay in the processor as it left them, so no run of the root ends so.
#[verifier::opaque]
pub open spec fn put_back<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>, h: Own) -> bool {
    let run = t.runs().last();
    &&& t.runs() == s.runs().push(run)
    &&& g.child && h.child && h.soft == g.soft
    &&& forall|r: Reg| soft(r) ==> #[trigger] (run.found)(r) == due(s, g, r)
    &&& others_keep(s, g, t)
}

/// From switch `s` and guest `g` to switch `t` and guest `h`, the guest didn't run: what was due to
/// it still is, and every other guest keeps its own.
#[verifier::opaque]
pub open spec fn waits<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>, h: Own) -> bool {
    &&& t.runs() == s.runs()
    &&& h.child == g.child && h.soft == g.soft
    &&& forall|r: Reg| soft(r) ==> #[trigger] due(t, h, r) == due(s, g, r)
    &&& others_keep(s, g, t)
}

/// From switch `s` and guest `g` to switch `t` and guest `h`, the guest had one entry, however it
/// ended.
pub open spec fn one_entry<R: RegFile>(s: SoftSwitch<R>, g: Own, t: SoftSwitch<R>, h: Own) -> bool {
    waits(s, g, t, h) || ran(s, g, t, h) || put_back(s, g, t, h)
}

/// What `run` does with the soft registers when it returns `r`, from switch `s` and guest `g` to
/// switch `t` and guest `h` (T6): the guest of an exit ran, and one that `run` refused, or that the
/// gate held back, waits. A VMX instruction that fails may come before the run or after it.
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
