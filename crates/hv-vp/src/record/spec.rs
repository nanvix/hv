// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_partition::ports::spec::cpuid_of;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::reg_value;
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::state::{Event, RunState, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;

use super::*;
use crate::directory::Records;
use crate::dispatch::CHILD_VPID;
use crate::vps::regs::spec::{agrees, held, lemma_agrees, names, value};

verus! {

impl<B: ControlBlock> Record<B> {
    /// The record can be an idle VP's: its control block is active on no CPU and clear, so any
    /// CPU may load it.
    pub open spec fn parked(&self) -> bool {
        &&& self.block.placement().cpu is None
        &&& !self.block.placement().launched
    }

    /// The record reaches its XSAVE area and its CPUID table where hv reaches the frames of its
    /// pool, as `M` says, and its table's entries in use fit the table.
    pub open spec fn areas<M: Records<Self>>(&self) -> bool {
        &&& self.xsave_perm@.ptr() == M::page::<XsaveArea>(self.xsave as nat)
        &&& self.xsave_perm@.is_init()
        &&& self.cpuid_perm@.ptr() == M::page::<CpuidTable>(self.cpuid as nat)
        &&& self.cpuid_perm@.is_init()
        &&& self.cpuid_len <= CPUID_ENTRIES
    }

    /// The record reaches the same areas as `old`, whatever they hold now.
    pub open spec fn keeps_areas(&self, old: Self) -> bool {
        &&& self.xsave == old.xsave
        &&& self.xsave_perm@.ptr() == old.xsave_perm@.ptr()
        &&& self.xsave_perm@.is_init() == old.xsave_perm@.is_init()
        &&& self.cpuid == old.cpuid
        &&& self.cpuid_len == old.cpuid_len
        &&& self.cpuid_perm@.ptr() == old.cpuid_perm@.ptr()
        &&& self.cpuid_perm@.is_init() == old.cpuid_perm@.is_init()
    }

    /// The record holds a child's VP, which runs only with the intercepts that a child can't turn
    /// off, with hv owning the child's bits of CR0 and CR4, and under the children's VP tag, which
    /// a dispatch flushes on its CPU (`dispatch::CHILD_VPID`); and its task priority fits CR8.
    pub open spec fn wf(&self) -> bool {
        &&& self.block.placement().child
        &&& self.block.guest().intercepts.child_safe()
        &&& self.block.guest().child_owned()
        &&& self.block.guest().vp_tag == CHILD_VPID
        &&& self.cr8 < 16
    }

    /// The record is an idle VP's that CPUs with capabilities `caps` can run: what the directory
    /// says of every parked record.
    pub open spec fn idle(&self, caps: Caps) -> bool {
        &&& self.parked()
        &&& self.wf()
        &&& caps.allows(self.block.guest().intercepts)
    }

    /// The VP that this record holds while it's parked, as hv-spec's model has it, with the
    /// pending events `events`, which the VP's slot keeps rather than its record:
    /// - idle: a running VP's registers are the CPU's, and DispatchVp's refinement relates the two
    ///   at its entries and exits;
    /// - its activity, as hv-virt shows it to the model: a halted VP is active there, and HLT
    ///   stays in its registers;
    /// - every register of v0's but the TSC, whose value is its partition's, and the rest of the
    ///   XSAVE state, by their TLFS names, as GetVpRegisters and GetVpState read them from the
    ///   record (`vps::regs::spec::held`), with the XSAVE components that its limits give. So the
    ///   registers' domain is always `vps::regs::spec::names()`, and CR0 and CR4 read as the VP
    ///   sees them, through hv's shadows;
    /// - the CPUID results of the first `cpuid_len` entries of its table;
    /// - the two root frames of its run page.
    pub open spec fn view(&self, events: Set<Event>) -> Vp {
        Vp {
            run: RunState::Idle,
            activity: self.block.guest().activity@,
            regs: held(*self, self.limits.features),
            events,
            cpuid: cpuid_of(self.cpuid_perm@.value()@.take(self.cpuid_len as int)),
            run_page: set![self.run_page[0] as nat, self.run_page[1] as nat],
        }
    }
}

/// A record's view agrees with the record as the VP port's views do (`vps::regs::spec::agrees`):
/// each register of v0's but the TSC reads from the record as the view has it, and the record's
/// activity is the view's.
pub proof fn lemma_view<B: ControlBlock>(rec: Record<B>, events: Set<Event>)
    ensures
        agrees(rec.view(events), rec.limits.features, rec),
{
    let (v, features) = (rec.view(events), rec.limits.features);
    lemma_agrees(v, features, rec);
    assert forall|n: nat| #[trigger] known_register(n) && n != TSC implies value(rec, n)
        == reg_value(v.regs, n) by {
        assert(names().contains(n));
    }
    assert(names().contains(XSAVE_REST));
}

} // verus!
