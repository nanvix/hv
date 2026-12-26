// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's completion of a stage B VP's MOV at its xAPIC page, which the vLAPIC served
//! (`child::spec::vlapic_access`), is hv-spec's (#2784), over the registers that the VP's record
//! holds (`vps::regs::spec::held`) and over its model (`Record::view_b`):
//! - a load whose value hv writes to the MOV's general register, and then completes
//!   (`child::spec::gpr_answered`), is `exit::page_loaded` (`lemma_page_loaded`);
//! - a store that hv completes (`hlt::completes`) is `exit::page_stored` (`lemma_page_stored`).
//!
//! The exit doesn't report the MOV's length, so both complete it past the length that hv decoded.
//! hv serves no such access that cut a delivery short (`child::vlapic_access`), so neither redoes
//! one, and unlike `switch::handled::lemma_completed`, they need no `switch::exited::cut_held`.

use vstd::arithmetic::power2::lemma2_to64;
use vstd::prelude::*;

use hv_hwspec::insn::mov::Mov;
use hv_spec::abi::apic::{apic_names, vlapic_names};
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::exit::handled::cr::gpr as gpr_name;
use hv_spec::exit::{dword, page_loaded, page_stored};
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;

use super::hlt::{completes, lemma_completed_held, lemma_past_written};
use crate::apic::history::LocalView;
use crate::child::spec::gpr_answered;
use crate::record::Record;
use crate::switch::msr_exit::lemma_side_insert;
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, names};

verus! {

/// hv's answer `v`, below 2^32, to a stage B VP's load `mov` from its xAPIC page into general
/// register `gpr`, `len` bytes long, from record `before` to `after`, with `v` in the register
/// (`mid`) and then the instruction completed (`gpr_answered`), with IA32_DEBUGCTL at 0, as a
/// child's always is, is hv-spec's `page_loaded` of `v`: of the registers that `before` holds, and
/// of its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_page_loaded<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    mov: Mov,
    gpr: u8,
    v: u64,
    len: u8,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        mid == (Record { block: mid.block, ..before }),
        after == (Record { block: after.block, ..before }),
        gpr_answered(before.block, mid.block, after.block, gpr, v, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        mov matches Mov::Load { dst, .. } && dst.index == gpr,
        gpr < 16,
        v <= 0xffff_ffff,
    ensures
        held(after, after.limits.features) == page_loaded(
            held(before, before.limits.features),
            mov,
            len as nat,
            v as nat,
        ),
        after.view_b(l, pic).regs == page_loaded(
            before.view_b(l, pic).regs,
            mov,
            len as nat,
            v as nat,
        ),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (f, regs) = (before.limits.features, held(before, before.limits.features));
    let r = gpr_name(gpr as nat);
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != r implies held(mid, f)[i] == regs[i] by {
        if i != XSAVE_REST {
            lemma_loc(i);
        }
    }
    assert(names().contains(r));
    lemma_loc(r);
    assert(held(mid, f) =~= regs.insert(r, v as int));
    lemma2_to64();
    assert(dword(v as nat) == v as int);
    assert(completes(mid, after, len));
    lemma_completed_held(mid, after, len);
    lemma_past_written(regs.insert(r, v as int), l, len as nat);
    assert(!vlapic_names().contains(r) && !apic_names().contains(r));
    lemma_side_insert(regs, l, r, v as int);
    reveal(page_loaded);
}

/// hv's completion of a stage B VP's store to its xAPIC page, `len` bytes long, from record
/// `before` to `after` (`hlt::completes`), with IA32_DEBUGCTL at 0, is hv-spec's `page_stored`: of
/// the registers that `before` holds, and of its stage B model with any APIC side `l` and the PIC's
/// vector `pic`.
pub proof fn lemma_page_stored<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    len: u8,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        completes(before, after, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
    ensures
        held(after, after.limits.features) == page_stored(
            held(before, before.limits.features),
            len as nat,
        ),
        after.view_b(l, pic).regs == page_stored(before.view_b(l, pic).regs, len as nat),
{
    lemma_completed_held(before, after, len);
    lemma_past_written(held(before, before.limits.features), l, len as nat);
    reveal(page_stored);
}

} // verus!
