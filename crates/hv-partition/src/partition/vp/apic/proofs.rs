// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{apic_id, derived, ids_unique};
use hv_spec::abi::reg;
use hv_spec::state::{Partition, Vp};
use vstd::prelude::*;

use super::*;
use crate::ports::spec::{apic_held, apic_read, stage_b};
use crate::ports::vps::ApicRegs;

verus! {

/// The `InitialApicId` that `Vps::get_apic` read of stage B VP `vp`, which holds one, is the VP's
/// APIC ID (hv-spec's `abi::apic::apic_id`): no derived register of a stage B VP is the ID.
pub(super) proof fn lemma_id_read(vp: Vp, r: ApicRegs)
    requires
        stage_b(vp),
        forall|n: nat| #[trigger] apic_held(n) ==> r.value(n) == apic_read(vp, n),
    ensures
        r.initial_apic_id as u32 == apic_id(vp.regs),
{
    assert(apic_held(name::INITIAL_APIC_ID.0 as nat));
    assert(!derived(vp).contains_key(reg(name::INITIAL_APIC_ID)));
}

/// IDs `ids` of the slots that `present` marks, which are partition `part`'s VPs and their APIC
/// IDs, differ pairwise exactly when the VPs' IDs do (hv-spec's `abi::apic::ids_unique`), for a
/// stage B partition, whose VPs' indices are below `MAX_VPS`.
pub(super) proof fn lemma_ids(part: Partition, ids: Seq<u32>, present: Seq<bool>)
    requires
        part.apic,
        ids.len() == SLOTS,
        present.len() == SLOTS,
        forall|j: int| 0 <= j < SLOTS ==> #[trigger] present[j] == part.vps.contains_key(j as nat),
        forall|j: int|
            0 <= j < SLOTS && #[trigger] present[j] ==> ids[j] == apic_id(part.vps[j as nat].regs),
        forall|i: nat| #[trigger] part.vps.contains_key(i) ==> i < SLOTS,
    ensures
        (forall|i: int, j: int|
            #![trigger ids[i], ids[j]]
            0 <= i < SLOTS && 0 <= j < SLOTS && i != j && present[i] && present[j] ==> ids[i]
                != ids[j]) == ids_unique(part),
{
    if forall|i: int, j: int|
        #![trigger ids[i], ids[j]]
        0 <= i < SLOTS && 0 <= j < SLOTS && i != j && present[i] && present[j] ==> ids[i]
            != ids[j] {
        assert forall|i: nat, j: nat|
            #![trigger part.vps[i], part.vps[j]]
            part.vps.contains_key(i) && part.vps.contains_key(j) && i != j implies apic_id(
            part.vps[i].regs,
        ) != apic_id(part.vps[j].regs) by {
            assert(present[i as int] && present[j as int]);
            assert(ids[i as int] != ids[j as int]);
        }
    }
    if ids_unique(part) {
        assert forall|i: int, j: int|
            #![trigger ids[i], ids[j]]
            0 <= i < SLOTS && 0 <= j < SLOTS && i != j && present[i] && present[j] implies ids[i]
            != ids[j] by {
            assert(part.vps.contains_key(i as nat) && part.vps.contains_key(j as nat));
            assert(apic_id(part.vps[i as nat].regs) != apic_id(part.vps[j as nat].regs));
        }
    }
}

} // verus!
