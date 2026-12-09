// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! FinalizePartition's check of a stage B child's VPs: no two may share an APIC ID (docs/abi.md,
//! "Stage B"), by which IPIs address them.

use super::*;
#[cfg(verus_only)]
use hv_spec::abi::apic::{apic_id, ids_unique};

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// The VPs that a child may have, as an array length.
const SLOTS: usize = MAX_VPS as usize;

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Whether the VPs of stage B child `p`, which is in setup, have distinct APIC IDs (hv-spec's
    /// `abi::apic::ids_unique`), as their APIC sides hold them in their records (`Vps::get_apic`).
    /// It reads each VP's ID once, then compares them. Nothing that hv-spec sees changes, so the
    /// table still refines `_pre`.
    pub(in crate::partition) fn apic_ids_unique(&mut self, p: usize, _pre: Ghost<State>) -> (r:
        bool)
        requires
            old(self).refines(_pre@),
            old(self).live(p as nat),
            old(self).child(p as nat).apic,
            old(self).child(p as nat).phase == Phase::Setup,
        ensures
            *final(self) == (Partitions { vps: final(self).vps, ..*old(self) }),
            final(self).refines(_pre@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            r == ids_unique(_pre@.partitions[p as nat]),
    {
        let ghost before = *self;
        let ghost vps = before.vps.vps(p as nat);
        let slot = p as u16;
        proof {
            assert(_pre@.partitions[p as nat] == before.child_view(p as nat));
            assert(before.vps.phase(p as nat) == before.phase(p as nat));
        }
        let mut ids = [0u32;SLOTS];
        let mut present = [false;SLOTS];
        let mut k: u32 = 0;
        while k < MAX_VPS
            invariant
                *self == (Partitions { vps: self.vps, ..before }),
                super::spec::only_vps(before.vps, self.vps, p as nat),
                self.vps.vps(p as nat) == vps,
                before.wf(),
                before.live(p as nat),
                before.child(p as nat).apic,
                before.vps.phase(p as nat) == Some(hv_spec::state::Phase::Setup),
                vps == before.vps.vps(p as nat),
                slot as nat == p as nat,
                k <= MAX_VPS,
                ids@.len() == SLOTS && present@.len() == SLOTS,
                forall|j: int| 0 <= j < k ==> #[trigger] present@[j] == vps.contains_key(j as nat),
                forall|j: int| k <= j < SLOTS ==> !#[trigger] present@[j],
                forall|j: int|
                    0 <= j < k && #[trigger] present@[j] ==> ids@[j] == apic_id(vps[j as nat].regs),
            decreases MAX_VPS - k,
        {
            if self.vps.exists(slot, k) {
                proof {
                    // The table's invariant marks a stage B child's VPs as stage B ones.
                    assert(crate::ports::spec::stage_b(before.vps.vps(p as nat)[k as nat]));
                }
                let regs = self.vps.get_apic(slot, k);
                proof {
                    proofs::lemma_id_read(vps[k as nat], regs);
                }
                ids[k as usize] = regs.initial_apic_id as u32;
                present[k as usize] = true;
            }
            k += 1;
        }
        proof {
            super::proofs::lemma_kept(before, *self, _pre@);
            assert forall|i: nat| #[trigger] vps.contains_key(i) implies i < SLOTS by {
                assert(before.vps.vps(p as nat)[i] == vps[i]);
            }
            proofs::lemma_ids(_pre@.partitions[p as nat], ids@, present@);
        }
        distinct(&ids, &present)
    }
}

/// Whether the IDs `ids` of the slots that `present` marks differ pairwise.
fn distinct(ids: &[u32; SLOTS], present: &[bool; SLOTS]) -> (r: bool)
    ensures
        r == (forall|i: int, j: int|
            #![trigger ids@[i], ids@[j]]
            0 <= i < SLOTS && 0 <= j < SLOTS && i != j && present@[i] && present@[j] ==> ids@[i]
                != ids@[j]),
{
    let mut a: usize = 0;
    while a < SLOTS
        invariant
            a <= SLOTS,
            forall|i: int, j: int|
                #![trigger ids@[i], ids@[j]]
                0 <= i < a && 0 <= j < SLOTS && i != j && present@[i] && present@[j] ==> ids@[i]
                    != ids@[j],
        decreases SLOTS - a,
    {
        if present[a] {
            let mut b: usize = a + 1;
            while b < SLOTS
                invariant
                    a < b <= SLOTS,
                    present@[a as int],
                    forall|i: int, j: int|
                        #![trigger ids@[i], ids@[j]]
                        0 <= i < a && 0 <= j < SLOTS && i != j && present@[i] && present@[j]
                            ==> ids@[i] != ids@[j],
                    forall|j: int|
                        #![trigger ids@[j]]
                        a < j < b && present@[j] ==> ids@[a as int] != ids@[j],
                decreases SLOTS - b,
            {
                if present[b] && ids[a] == ids[b] {
                    proof {
                        assert(present@[a as int] && present@[b as int] && ids@[a as int]
                            == ids@[b as int]);
                    }
                    return false;
                }
                b += 1;
            }
        }
        a += 1;
    }
    true
}

} // verus!
