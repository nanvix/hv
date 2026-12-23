// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's call that hv serves in the run rather than the VMM (hv-spec's `Exit::FastCall`): a
//! remote TLB flush (fast path 1, docs/abi.md, "Flushes"), once the partition's hypercall policy
//! lists its code (`Host::fast_call`), which a policy does where the partition uses fast path 1.

use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_abi_verus::policy::{MSR_GUEST_OS_ID, MSR_HYPERCALL};
#[cfg(verus_keep_ghost)]
use hv_spec::abi::child;
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;
use hv_virt::exit::Exit;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;

use super::call::flush::{Call, decode, span};
#[cfg(verus_only)]
use super::call::proofs::lemma_model;
#[cfg(verus_only)]
use super::call::spec::bounded;
#[cfg(verus_keep_ghost)]
use super::call::spec::{model, models, of_guest, returns};
use super::call::{CallRegs, call_code, call_regs, returned};
#[cfg(verus_keep_ghost)]
use super::spec::call_answered;
use super::{Handled, HeldBus, Host};
use crate::directory::VP_WORDS;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::spec::ready;

verus! {

/// `r` are the registers of the child's VMCALL with guest state `g`, with the XMM0 to XMM5 that
/// the CPU holds (`call::spec::of_guest`).
pub(super) closed spec fn of_vmcall(r: CallRegs, g: Guest) -> bool {
    r == of_guest(g, r.xmm)
}

/// A child's call that registers `r` pass, from a VMCALL in block `before`, returned with block
/// `after`, its VMCALL `len` bytes: the call is hv-spec's `child_call` of the VP's registers for
/// some input (`models`), and returns its status and reps as `fast_return` has it, past the
/// VMCALL, through a block that holds the result (`spec::call_answered`).
pub(super) closed spec fn returned_from<B: ControlBlock>(
    r: CallRegs,
    before: B,
    after: B,
    len: u8,
) -> bool {
    exists|c: Call, input: Option<Seq<u8>>, mid: B|
        #![trigger models(c, child::call(model(r), input)), call_answered(before, mid, after, returns(c).0, returns(c).1, len)]
        {
            &&& models(c, child::call(model(r), input))
            &&& call_answered(before, mid, after, returns(c).0, returns(c).1, len)
        }
}

/// A call that returned (`returned_from`) keeps the guest's activity, hv's ownership of CR0's and
/// CR4's bits, and its filter.
pub(super) proof fn lemma_returned_activity<B: ControlBlock>(
    r: CallRegs,
    before: B,
    after: B,
    len: u8,
)
    requires
        returned_from(r, before, after, len),
    ensures
        after.guest().activity == before.guest().activity,
        after.guest().cr0_owned == before.guest().cr0_owned,
        after.guest().cr4_owned == before.guest().cr4_owned,
        after.guest().filter == before.guest().filter,
{
}

/// The registers of the child's VMCALL in `block`, XMM0 to XMM5 included (`Host::xmm`), if hv
/// serves its call, which exit `exit` is: if hv keeps the partition's hypercall page, by the
/// partition's MSR policy, the TLFS doesn't refuse the VMCALL (`refused`), and the partition's
/// hypercall policy lists its code (`Host::fast_call`).
pub(super) fn served<B: ControlBlock, H: Host<B>>(
    block: &B,
    host: &H,
    exit: Exit,
    refused: bool,
) -> (r: Option<CallRegs>)
    ensures
        r matches Some(c) ==> exit is Hypercall && of_vmcall(c, block.guest()),
{
    if !matches!(exit, Exit::Hypercall) || refused || !host.covered(MSR_GUEST_OS_ID)
        || !host.covered(MSR_HYPERCALL) {
        return None;
    }
    // The code is the control word's, which XMM0 to XMM5 don't hold.

    let control = call_regs(block, [0u128;6]);
    if host.fast_call(call_code(&control, Ghost(model(control)))) {
        Some(call_regs(block, host.xmm()))
    } else {
        None
    }
}

/// Serves the child's flush call that registers `r` pass, from its VMCALL of `len` bytes in
/// `block`, for the VP of `bus`: reads its input from its input page (`Host::read_input`), unless
/// it passes it in registers; decodes it (`call::flush::decode`); flushes its targets, every VP of
/// the partition with `HV_FLUSH_ALL_PROCESSORS` (`HeldBus::flush`), and ends the flush
/// (`HeldBus::finish_flush`), as hv-spec's `fast_call` and `flush_done` do; and returns from the
/// call (`call::returned`, `returned_from`). Paging if the VP drops its translations before it
/// resumes, its own invalidation, and Done otherwise. A ready block stays ready.
pub(super) fn flush_call<B: ControlBlock, H: Host<B>>(
    block: &mut B,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    r: CallRegs,
    len: u8,
) -> (h: Handled)
    requires
        of_vmcall(r, old(block).guest()),
    ensures
        h is Done || h is Paging,
        final(block).placement() == old(block).placement(),
        final(block).guest().intercepts == old(block).guest().intercepts,
        final(block).guest().vp_tag == old(block).guest().vp_tag,
        old(block).guest().child_owned() ==> final(block).guest().child_owned(),
        returned_from(r, *old(block), *final(block), len),
        forall|caps: Caps| ready(*old(block), caps) ==> #[trigger] ready(*final(block), caps),
{
    let ghost regs = model(r);
    proof {
        lemma_model(r);
    }
    let ghost mut input: Option<Seq<u8>> = None;
    let c = match span(&r, Ghost(regs)) {
        Err(c) => c,
        Ok(None) => {
            let none: [u8; 0] = [];
            proof {
                input = Some(none@);
            }
            decode(&r, none.as_slice(), Ghost(regs))
        },
        Ok(Some((gpa, n))) => {
            let mut page = [0u8;4096];
            if host.read_input(gpa, n, &mut page) {
                let read = vstd::slice::slice_subrange(page.as_slice(), 0, n as usize);
                proof {
                    input = Some(read@);
                }
                decode(&r, read, Ghost(regs))
            } else {
                Call::Failed { status: status::INVALID_HYPERCALL_INPUT.0, reps: 0 }
            }
        },
    };
    assert(models(c, child::call(regs, input)) && bounded(c));
    let mut paging = false;
    let (st, reps) = match c {
        Call::Flush { targets, all, reps } => {
            let targets = if all {
                [u64::MAX;VP_WORDS]
            } else {
                targets
            };
            bus.flush(&targets);
            paging = bus.finish_flush();
            (status::SUCCESS.0, reps)
        },
        Call::Failed { status: st, reps } => (st, reps),
    };
    returned(block, st, reps, len);
    if paging {
        Handled::Paging
    } else {
        Handled::Done
    }
}

} // verus!
