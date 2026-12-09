// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the registers that a stage B VP's APIC side holds: GetVpRegisters reads them of
//! the VP's model as `spec::read` says.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::timer::timer_mode;
use hv_spec::abi::apic::{APIC_LVT_TIMER, APIC_TPR, apic_names};
use hv_spec::hypercall::vp::read_regs;
use hv_spec::prim::{RegId, Regs, VpRef};
use hv_spec::state::State;
use hv_virt::block::ControlBlock;
use hv_vlapic::registers::proofs::lemma_timer_mode;

use super::spec::{held, read};
use crate::apic::history::LocalView;
use crate::record::Record;

verus! {

/// GetVpRegisters reads register `n`, one that the APIC side holds, of a stage B VP whose model is
/// its record's with APIC side `l` and the PIC's vector `pic` (`Record::view_b`) as `spec::read`
/// says, whatever the register page's dirty fields `dirty`, which don't name it: hv-spec's
/// `read_regs` takes IA32_APIC_BASE and `InitialApicId` from the registers that `view_b` stores,
/// and CR8, IA32_TSC_DEADLINE, and the internal activity state from `abi::apic::derived`, which
/// reads the TPR and the LVT timer entry that `view_b` stores.
pub proof fn lemma_read<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
    ids: Set<RegId>,
    dirty: Regs,
    n: nat,
)
    requires
        s.partitions[v.partition].apic,
        s.vp(v) == rec.view_b(l, pic),
        held(n),
        ids.contains(n),
        !dirty.contains_key(n),
    ensures
        read_regs(s, v, ids, dirty).contains_key(n),
        read_regs(s, v, ids, dirty)[n] == read(l, n),
{
    broadcast use vstd::set_lib::range_set_properties;

    let regs = rec.view_b(l, pic).regs;
    assert(apic_names().contains(APIC_TPR) && apic_names().contains(APIC_LVT_TIMER));
    assert(regs.contains_key(APIC_TPR) && regs[APIC_TPR] == l.apic.ints.tpr as int);
    assert(regs.contains_key(APIC_LVT_TIMER) && regs[APIC_LVT_TIMER] == l.apic.lvt[1] as int);
    let (tpr, timer) = (l.apic.ints.tpr, l.apic.lvt[1]);
    assert(tpr >> 4u8 == tpr / 16u8) by (bit_vector);
    lemma_timer_mode(timer);
    assert(((timer >> 17u32) & 3u32) as u64 == (timer as u64 >> 17u64) & 3u64) by (bit_vector);
    assert(timer_mode(l.apic) == (timer as u64 >> 17u64) & 3u64);
    assert(n != name::HYPERCALL.0 && n != name::GUEST_OS_ID.0);
}

} // verus!
