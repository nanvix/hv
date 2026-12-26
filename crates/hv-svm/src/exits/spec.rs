// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The contract of the exit layer's hooks.

use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::guest::spec::ran;
use vstd::prelude::*;

use super::Handled;
use crate::block::Block;

verus! {

/// What a hook does to block `old`, giving `new`, by its result `h`: it never moves the block or
/// breaks its canonical form, and leaves its filter as usable as it was; when it completes the
/// instruction, the view changes only as a run of the guest could (hv-virt's `ran`), with NMIs as
/// blocked as they were, since only an IRET, which hv steps over, ends their blocking; otherwise
/// the view stays as the exit left it, for hv's handlers, for the backend's delivery of the fault,
/// or for the put-back of a refusal. An exit that it reports is well formed (hv-virt's
/// `Exit::wf`), and an access to CR0 or CR4 exits only as the interface says
/// (`Guest::cr_exit_ok`, one to CR0 only at CPL 0), as `Processor::enter` promises of every exit.
pub open spec fn handled(old: Block, new: Block, h: Handled) -> bool {
    &&& new.placement() == old.placement()
    &&& old.canonical() ==> new.canonical()
    &&& forall|c: Caps| #[trigger] new.filter_ok(c) == old.filter_ok(c)
    &&& h matches Handled::Exit(e) ==> e.wf() && old.guest().cr_exit_ok(e)
    &&& if h is Completed {
        &&& ran(old.guest(), new.guest())
        &&& new.guest().nmi_blocked == old.guest().nmi_blocked
    } else {
        new.guest() == old.guest()
    }
}

} // verus!
