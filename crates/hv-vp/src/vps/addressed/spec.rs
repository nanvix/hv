// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::from_child;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::env::{fixed_receipt, shut_run};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Receipt, Vp};
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::{Blocks, Children, Entries, Record, Records};
use crate::directory::slot::addressed::spec::at;

verus! {

pub open spec fn received(hit: (Vp, Receipt), target: VpRef, vector: u8) -> Vp {
    let e = Event { source: IrqSource::Vmm, vector: vector as nat };
    hv_spec::env::received(hit.0, target, e, hit.1)
}

pub open spec fn delivered(prior: Vp, hit: (Vp, Receipt), target: VpRef, vector: u8) -> bool {
    let (x, t) = hit;
    &&& x == Vp { regs: x.regs, events: x.events, ..prior }
    &&& x.regs.remove_keys(vlapic_names()) == prior.regs.remove_keys(vlapic_names())
    &&& stage_b(x) && stage_b(received(hit, target, vector))
    &&& forall|e: Event| #[trigger] x.events.contains(e) ==> from_child(e, target.partition)
    &&& prior.activity is Shutdown ==> shut_run(true, prior, x)
    &&& if vector == 2 {
        t is Pend
    } else {
        fixed_receipt(x, vector, false, t)
    }
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    pub open(super) spec fn observed_addressed(
        &self,
        target: VpRef,
        prior: Vp,
        hit: (Vp, Receipt),
        entries: Entries,
        post: Vp,
    ) -> bool {
        let (b, a) = entries;
        let id = self.entry(target.partition, target.index).slot.apic_id();
        &&& b.instance_id() == id && a.instance_id() == id
        &&& b.value() is Some && a.value() is Some
        &&& hit.0 == at(prior, b.value()->Some_0) && post == at(prior, a.value()->Some_0)
        &&& if hit.1 is Dropped {
            a == b
        } else {
            a.key() == b.key() + 1
        }
    }
}

} // verus!
