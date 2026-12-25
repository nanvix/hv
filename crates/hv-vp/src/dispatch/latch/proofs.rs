// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What INIT and a SIPI leave of a stage B VP's record, for the dispatch's hold.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::xsave::{area_size, table_result};
use hv_spec::state::Event;
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};

use super::spec::latched_regs;
use crate::child::both_pending;
use crate::dispatch::model::lemma_redo_some;
use crate::inputs::lemma_kept_trans;
use crate::record::Record;
use crate::signal::child::proofs::{
    lemma_init_held, lemma_init_name, lemma_start_held, lemma_start_names,
};
use crate::signal::child::spec::{INITS, init_name, inited, none_init, sipi_cs, untouched};
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{area, at, kept, loc, placed};

verus! {

/// INIT, if `inits`, with the signature that `taken`'s CPUID table gives, and then the SIPI of
/// vector `starts`, if any, took record `taken` to `mid` and then to `after`, as
/// `signal::child::init` and `start` ensure, and `taken`'s XSAVE area is large enough for its
/// components, as `vps::xsave::spec::xstate_ok` says. So the registers are hv-spec's
/// (`latched_regs`), and `after` keeps what a register write keeps (`kept`) and every place that
/// INIT doesn't write. It has both a delivery to redo and a pending exception event only if `taken`
/// has: INIT clears the delivery, and a SIPI keeps the two.
pub(super) proof fn lemma_latched_record<B: ControlBlock>(
    taken: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    inits: bool,
    starts: Option<u8>,
)
    requires
        inits ==> {
            let signature = table_result(taken.view(Set::<Event>::empty()).cpuid, 1, 0).0;
            &&& kept(taken, mid)
            &&& signature < 0x1_0000_0000
            &&& inited(taken, mid, signature, at(taken, Loc::Cr0) as nat)
        },
        !inits ==> mid == taken,
        starts matches Some(vector) ==> {
            &&& kept(mid, after)
            &&& after.redo_pic == mid.redo_pic
            &&& at(after, Loc::Segment(Segment::Cs)) == sipi_cs(vector as nat)
            &&& at(after, Loc::Block(Reg::Rip)) == 0
            &&& forall|m: Loc|
                #![trigger at(after, m)]
                placed(m) && m != Loc::Segment(Segment::Cs) && m != Loc::Block(Reg::Rip) ==> at(
                    after,
                    m,
                ) == at(mid, m)
        },
        starts is None ==> after == mid,
        area_size(taken.limits.features) <= area(taken).len(),
    ensures
        latched_regs(taken, mid, after, inits, starts),
        kept(taken, after),
        untouched(after, taken, 0, INITS),
        both_pending(after) ==> both_pending(taken),
{
    reveal(latched_regs);
    if inits {
        lemma_init_held(taken, mid, table_result(taken.view(Set::<Event>::empty()).cpuid, 1, 0).0);
        lemma_init_name(42, 0, 0);
        assert(init_name(42) == name::PENDING_INTERRUPTION.0);
        assert(at(mid, loc(init_name(42) as nat)) == 0);
        lemma_redo_some(mid.redo);
        assert(0u64 & 1 == 0) by (bit_vector);
    }
    if starts is Some {
        lemma_start_held(mid, after, starts->Some_0 as nat);
        lemma_kept_trans(taken, mid, after);
        // A SIPI writes CS and RIP, which INIT writes too.
        lemma_start_names();
        assert forall|m: Loc|
            #![trigger at(after, m)]
            placed(m) && none_init(m, 0, INITS) implies at(after, m) == at(taken, m) by {
            assert(m != loc(init_name(19) as nat) && m != loc(init_name(16) as nat));
        }
        assert(at(after, Loc::Pending) == at(mid, Loc::Pending));
        assert(at(after, Loc::Event) == at(mid, Loc::Event));
        lemma_redo_some(mid.redo);
        lemma_redo_some(after.redo);
    }
}

} // verus!
