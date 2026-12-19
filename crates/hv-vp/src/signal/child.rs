// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's INIT and SIPI in its record (docs/architecture/vlapic.md, "INIT and SIPI"; hv-spec's
//! `hypercall::vp::init_applied` and `sipi_applied`). INIT gives the VP hv-spec's INIT state
//! (`exit::child_init_state`), and a SIPI starts a VP that waits for one in real mode, at the
//! vector's page (`exit::sipi_state`). Each register goes through `vps::regs::write`, as
//! SetVpRegisters writes it, so the record's view reads the state by the registers' TLFS names
//! (`vps::regs::spec::held`). Unlike a root vCPU's (`super::apply`), a child's CR0 and CR4 bits
//! that hv owns are in their shadows, and its delivery to redo and its pending event 0 in its
//! record, so INIT clears the delivery's PIC origin with it (`Record::redo_pic`). A dispatch saves
//! what the latches replace first (`save`), so that it can put it back (`restore`) if the state
//! that they give fails the entry checks (hv-spec's `hypercall::vp::latched_valid`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
#[cfg(verus_only)]
use hv_virt::guest::Segment;
use hv_virt::guest::{Owned, Reg};

use super::CR0_CACHE;
use crate::directory::Records;
#[cfg(verus_only)]
use crate::inputs::lemma_kept_trans;
use crate::record::Record;
#[cfg(verus_only)]
use crate::vps::regs::Loc;
#[cfg(verus_only)]
use crate::vps::regs::spec::{at, kept, loc, placed};
use crate::vps::regs::{read, write};
#[cfg(verus_only)]
use crate::vps::xsave::spec::xstate_ok;
#[cfg(verus_only)]
use spec::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// How many registers INIT writes in a child's record (`spec::init_name`).
pub const INITS: usize = 44;

/// How many of them `restore` writes back by name (`spec::NAMED`).
pub const NAMED: usize = 39;

/// What INIT and a SIPI replace in a child's record, as `save` read it: the values of the
/// registers that INIT writes, but CR0, CR4, CR8, the pending interruption and pending event 0,
/// which it keeps as the record holds them. So it keeps CR0 and CR4 as the control block holds
/// them, with hv's ownership of their bits, since a value that a child reads for CR4 needn't be
/// one that a register write takes (`vps::regs::spec::fits`), and the delivery to redo with its
/// PIC origin.
pub struct Saved {
    olds: [u128; NAMED],
    cr0: u64,
    cr4: u64,
    owned: (Owned, Owned),
    cr8: u8,
    redo: Option<Injection>,
    redo_pic: bool,
    event0: u128,
}

impl Saved {
    /// `self` holds what record `before` holds in the places of the registers that INIT writes.
    pub closed spec fn of<B: ControlBlock>(self, before: Record<B>) -> bool {
        let g = before.block.guest();
        &&& forall|j: int|
            0 <= j < spec::NAMED ==> #[trigger] self.olds@[j] as int == at(
                before,
                loc(spec::init_name(j) as nat),
            )
        &&& self.cr0 == g.reg(Reg::Cr0) && self.cr4 == g.reg(Reg::Cr4)
        &&& self.owned == (g.cr0_owned, g.cr4_owned)
        &&& self.cr8 == before.cr8 && self.redo == before.redo && self.redo_pic == before.redo_pic
        &&& self.event0 == before.event0
    }
}

/// The `k`th register that INIT writes, by its TLFS name (`spec::init_name`).
fn init_name(k: usize) -> (n: u32)
    requires
        k < INITS,
    ensures
        n == spec::init_name(k as int),
{
    if k < 18 {
        name::RAX.0 + k as u32
    } else if k < 26 {
        name::ES.0 + (k - 18) as u32
    } else if k == 26 {
        name::GDTR.0
    } else if k == 27 {
        name::IDTR.0
    } else if k == 28 {
        name::CR2.0
    } else if k == 29 {
        name::CR3.0
    } else if k < 34 {
        name::DR0.0 + (k - 30) as u32
    } else if k == 34 {
        name::DR6.0
    } else if k == 35 {
        name::DR7.0
    } else if k == 36 {
        name::EFER.0
    } else if k == 37 {
        name::INTERRUPT_STATE.0
    } else if k == 38 {
        name::PENDING_DEBUG_EXCEPTION.0
    } else if k == 39 {
        name::CR0.0
    } else if k == 40 {
        name::CR4.0
    } else if k == 41 {
        name::CR8.0
    } else if k == 42 {
        name::PENDING_INTERRUPTION.0
    } else {
        name::PENDING_EVENT0.0
    }
}

/// The value that INIT gives register `n` of a child whose signature is `signature` and whose CR0
/// reads `cr0` (`spec::init_value`), in the TLFS format.
fn init_value(n: u32, signature: u32, cr0: u64) -> (v: u128)
    ensures
        v as int == spec::init_value(n as nat, signature as nat, cr0 as nat),
{
    if n == name::RDX.0 {
        signature as u128
    } else if n == name::RIP.0 {
        0xfff0
    } else if n == name::RFLAGS.0 {
        2
    } else if n == name::CR0.0 {
        proof {
            proofs::lemma_init_cr0(cr0);
        }
        (0x10 | (cr0 & CR0_CACHE)) as u128
    } else if n == name::DR6.0 {
        0xffff_0ff0
    } else if n == name::DR7.0 {
        0x400
    } else if n == name::CS.0 {
        0x009b_f000_0000_ffff_0000_0000_ffff_0000
    } else if (name::ES.0..=name::GS.0).contains(&n) {
        0x0093_0000_0000_ffff_0000_0000_0000_0000
    } else if n == name::LDTR.0 {
        0x0082_0000_0000_ffff_0000_0000_0000_0000
    } else if n == name::TR.0 {
        0x008b_0000_0000_ffff_0000_0000_0000_0000
    } else if n == name::GDTR.0 || n == name::IDTR.0 {
        0xffff_0000_0000_0000
    } else {
        0
    }
}

/// Gives the child of record `rec`, whose signature (CPUID.01H:EAX) is `signature`, the state
/// after INIT (`spec::inited`), one register at a time: the record's view then reads hv-spec's
/// `exit::child_init_state` (`proofs::lemma_init_held`). INIT clears the delivery to redo, and with
/// it its PIC origin. The VP's activity is its APIC side's, which the caller sets.
pub fn init<B: ControlBlock, M: Records<Record<B>>>(rec: &mut Record<B>, signature: u32)
    requires
        old(rec).areas::<M>(),
    ensures
        final(rec).areas::<M>(),
        kept(*old(rec), *final(rec)),
        inited(*old(rec), *final(rec), signature as nat, at(*old(rec), Loc::Cr0) as nat),
        !final(rec).redo_pic,
        xstate_ok(*old(rec)) ==> xstate_ok(*final(rec)),
{
    let ghost before = *rec;
    let cr0 = read::<B, M>(rec, name::CR0.0) as u64;
    let mut k: usize = 0;
    while k < INITS
        invariant
            k <= INITS,
            rec.areas::<M>(),
            kept(before, *rec),
            cr0 as int == at(before, Loc::Cr0),
            forall|j: int|
                0 <= j < k ==> at(*rec, loc(#[trigger] spec::init_name(j) as nat))
                    == spec::init_value(spec::init_name(j) as nat, signature as nat, cr0 as nat),
            untouched(*rec, before, 0, k as int),
            k > 42 ==> !rec.redo_pic,
            xstate_ok(before) ==> xstate_ok(*rec),
        decreases INITS - k,
    {
        let n = init_name(k);
        let v = init_value(n, signature, cr0);
        proof {
            proofs::lemma_init_name(k as int, signature as nat, cr0 as nat);
        }
        let ghost mid = *rec;
        write::<B, M>(rec, n, v);
        proof {
            lemma_kept_trans(before, mid, *rec);
            assert forall|m: Loc|
                #![trigger at(*rec, m)]
                placed(m) && none_init(m, 0, k + 1) implies at(*rec, m) == at(before, m) by {
                assert(m != loc(spec::init_name(k as int) as nat));
                assert(at(mid, m) == at(before, m));
            }
            assert forall|j: int| 0 <= j < k + 1 implies at(
                *rec,
                loc(#[trigger] spec::init_name(j) as nat),
            ) == spec::init_value(spec::init_name(j) as nat, signature as nat, cr0 as nat) by {
                if j < k {
                    proofs::lemma_init_apart(j, k as int);
                    assert(at(mid, loc(spec::init_name(j) as nat)) == spec::init_value(
                        spec::init_name(j) as nat,
                        signature as nat,
                        cr0 as nat,
                    ));
                }
            }
        }
        k += 1;
    }
}

/// Starts the child of record `rec`, which waits for a SIPI, at the SIPI's `vector`: in real mode,
/// with CS's selector `vector << 8` and base `vector << 12`, and IP 0 (`spec::sipi_cs`). The record's
/// view then reads hv-spec's `exit::sipi_state` (`proofs::lemma_start_held`).
pub fn start<B: ControlBlock, M: Records<Record<B>>>(rec: &mut Record<B>, vector: u8)
    requires
        old(rec).areas::<M>(),
    ensures
        final(rec).areas::<M>(),
        kept(*old(rec), *final(rec)),
        at(*final(rec), Loc::Segment(Segment::Cs)) == sipi_cs(vector as nat),
        at(*final(rec), Loc::Block(Reg::Rip)) == 0,
        forall|m: Loc|
            #![trigger at(*final(rec), m)]
            placed(m) && m != Loc::Segment(Segment::Cs) && m != Loc::Block(Reg::Rip) ==> at(
                *final(rec),
                m,
            ) == at(*old(rec), m),
        final(rec).redo_pic == old(rec).redo_pic,
        xstate_ok(*old(rec)) ==> xstate_ok(*final(rec)),
{
    let ghost before = *rec;
    let v = vector as u128;
    let cs = v * 0x1000 + 0xffff_0000_0000_0000_0000 + v * 0x100_0000_0000_0000_0000_0000_0000
        + 0x009b_0000_0000_0000_0000_0000_0000_0000;
    proof {
        proofs::lemma_start_names();
    }
    write::<B, M>(rec, name::CS.0, cs);
    let ghost mid = *rec;
    write::<B, M>(rec, name::RIP.0, 0);
    proof {
        lemma_kept_trans(before, mid, *rec);
    }
}

/// What INIT and a SIPI would replace in record `rec` (`Saved::of`).
pub fn save<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>) -> (s: Saved)
    requires
        rec.areas::<M>(),
    ensures
        s.of(*rec),
{
    let mut olds = [0u128;NAMED];
    let mut k: usize = 0;
    while k < NAMED
        invariant
            k <= NAMED,
            rec.areas::<M>(),
            forall|j: int|
                0 <= j < k ==> #[trigger] olds@[j] as int == at(
                    *rec,
                    loc(spec::init_name(j) as nat),
                ),
        decreases NAMED - k,
    {
        olds[k] = read::<B, M>(rec, init_name(k));
        k += 1;
    }
    let owned = rec.block.cr_ownership();
    Saved {
        olds,
        cr0: rec.block.reg(Reg::Cr0),
        cr4: rec.block.reg(Reg::Cr4),
        owned,
        cr8: rec.cr8,
        redo: rec.redo,
        redo_pic: rec.redo_pic,
        event0: rec.event0,
    }
}

/// Puts back into record `rec`, which holds `before`'s value in every place but those that INIT
/// writes (`spec::untouched`), what `saved` holds of `before` (`Saved::of`): every place of the
/// record then holds `before`'s value again, and its delivery to redo has its PIC origin again. So
/// a dispatch that refuses the state that the latches give leaves the VP's view as it was
/// (`inputs::lemma_restored_view`).
pub fn restore<B: ControlBlock, M: Records<Record<B>>>(
    rec: &mut Record<B>,
    saved: &Saved,
    Ghost(before): Ghost<Record<B>>,
)
    requires
        old(rec).areas::<M>(),
        kept(before, *old(rec)),
        untouched(*old(rec), before, 0, spec::INITS),
        saved.of(before),
    ensures
        final(rec).areas::<M>(),
        kept(before, *final(rec)),
        forall|m: Loc|
            #![trigger at(*final(rec), m)]
            placed(m) ==> at(*final(rec), m) == at(before, m),
        final(rec).redo_pic == before.redo_pic,
        xstate_ok(*old(rec)) ==> xstate_ok(*final(rec)),
{
    let ghost after = *rec;
    let mut k: usize = 0;
    while k < NAMED
        invariant
            k <= NAMED,
            rec.areas::<M>(),
            kept(before, *rec),
            saved.of(before),
            untouched(*rec, before, k as int, spec::INITS),
            rec.redo_pic == after.redo_pic,
            xstate_ok(after) ==> xstate_ok(*rec),
        decreases NAMED - k,
    {
        let n = init_name(k);
        proof {
            proofs::lemma_init_name(k as int, 0, 0);
            proofs::lemma_saved_fits(before, k as int);
        }
        let ghost mid = *rec;
        write::<B, M>(rec, n, saved.olds[k]);
        proof {
            lemma_kept_trans(before, mid, *rec);
            assert forall|m: Loc|
                #![trigger at(*rec, m)]
                placed(m) && none_init(m, k + 1, spec::INITS) implies at(*rec, m) == at(
                before,
                m,
            ) by {
                if m != loc(spec::init_name(k as int) as nat) {
                    assert forall|j: int| k <= j < spec::INITS implies m != loc(
                        #[trigger] spec::init_name(j) as nat,
                    ) by {
                        if j > k {
                            assert(none_init(m, k + 1, spec::INITS));
                        }
                    }
                    assert(at(mid, m) == at(before, m));
                }
            }
        }
        k += 1;
    }
    let ghost named = *rec;
    rec.block.set_reg(Reg::Cr0, saved.cr0);
    rec.block.set_reg(Reg::Cr4, saved.cr4);
    rec.block.set_cr_ownership(saved.owned.0, saved.owned.1);
    rec.cr8 = saved.cr8;
    rec.redo = saved.redo;
    rec.redo_pic = saved.redo_pic;
    rec.event0 = saved.event0;
    proof {
        // CR0, CR4, CR8, the pending interruption and pending event 0 are as `before` held them,
        // and every other place as `named` holds it.
        proofs::lemma_tail_places();
        assert forall|m: Loc| #![trigger at(*rec, m)] placed(m) implies at(*rec, m) == at(
            before,
            m,
        ) by {
            if none_init(m, spec::NAMED, spec::INITS) {
                assert(at(named, m) == at(before, m));
            }
        }
        assert forall|r: Reg| !r.wf() implies #[trigger] rec.block.guest().reg(r)
            == before.block.guest().reg(r) by {
            assert(named.block.guest().reg(r) == before.block.guest().reg(r));
        }
    }
}

} // verus!
