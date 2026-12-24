// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The successful AssertVirtualInterrupt output, for both setup and finalized delivery.
//!
//! The table's AssertVirtualInterrupt (0303h) runs here too (`Partitions::virtual_interrupt_call`).

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::hypercall::status;
use hv_hypercall::handler::VpCallResult;
use hv_hypercall::page::Page;
#[cfg(verus_only)]
use hv_spec::abi::decode::event::virtual_interrupt;
#[cfg(verus_only)]
use hv_spec::abi::encode::wake_set;
#[cfg(verus_only)]
use hv_spec::env::proofs::lemma_runs_settle_refl;
#[cfg(verus_only)]
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::proofs::flags;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::scan::spec::wakes;
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::VpIndex;
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::system::lock::runs_settle;
use vstd::prelude::*;

use crate::partition::Partitions;
use crate::partition::vp::interrupt::input::Start;
#[cfg(verus_only)]
use crate::partition::vp::interrupt::walk::{lemma_finalized, scan_end};
#[cfg(verus_only)]
use crate::ports::interrupt::finalized;
#[cfg(verus_only)]
use crate::ports::interrupt::spec::bits;
use crate::ports::interrupt::{FinalizedInterrupts, Outcome, SetupInterrupts};
#[cfg(verus_only)]
use crate::ports::vps::MAX_VPS;
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl Outcome {
    /// Only the receiver bitmap goes on the wire, even for an empty destination. Copy the
    /// bytes that delivery produced, without consulting the VPs or touching the page tail.
    pub fn write_wake(&self, page: &mut Page) -> (len: usize)
        ensures
            len == 32,
            final(page)@ == self.wake.0@ + old(page)@.skip(len as int),
            forall|vps: Set<VpIndex>|
                bits(self.wake) == flags(vps, MAX_VPS as nat) ==> final(page)@.take(len as int)
                    == #[trigger] wake_set(vps),
    {
        let ghost before = page@;
        let mut i = 0usize;
        while i < self.wake.0.len()
            invariant
                i <= self.wake.0.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] page@[j] == self.wake.0@[j],
                forall|j: int| i <= j < PAGE_SIZE ==> #[trigger] page@[j] == before[j],
            decreases self.wake.0.len() - i,
        {
            page[i] = self.wake.0[i];
            i += 1;
        }
        proof {
            proofs::lemma_written(self.wake, before, page@);
        }
        i
    }
}

impl<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: SetupInterrupts + FinalizedInterrupts,
> Partitions<A, S, E, I, V> {
    /// AssertVirtualInterrupt (0303h) from CPU `cpu`, with hv's copy of its input page `input`, into
    /// hv's output buffer `output`, as a VP call runs, with the call that the page decodes to
    /// (`spec::asserted_ran`). A refusal, and a child in setup, take one hypercall step
    /// (`Partitions::start_virtual_interrupt`). A finalized child's scan is hv-spec's execution of
    /// the call, whose output is the scan's wake set, and whose receivers' holds it returns. It
    /// returns as `VpCalls::vp_call` does: the status, the output's length, the state that hv holds
    /// after the call, its output, the state that it ran in, the state after it (for a finalized
    /// child, the scan's end, before the root's return), and the holds. The dispatcher calls it for
    /// 0303h (`VpCalls::vp_call`).
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn virtual_interrupt_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpCallResult)
        requires
            old(self).refines(pre@),
            inv(pre@),
            pre@.cpus.contains_key(cpu as nat),
        ensures
            final(self).refines(r.2@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            r.1 <= PAGE_SIZE,
            runs_settle(pre@, r.4@, cpu as nat),
            spec::asserted_ran(cpu as nat, input@, final(output)@, r),
    {
        let ghost before = *self;
        let start = self.start_virtual_interrupt(input, output, cpu as u64, pre);
        proof {
            lemma_runs_settle_refl(pre@, cpu as nat);
        }
        match start {
            Start::Refused(st) => {
                proof {
                    proofs::lemma_refused(pre@, cpu as nat, input@, output@, st);
                }
                (st, 0, pre, Ghost(Output::None), pre, pre, Ghost(Map::empty()))
            },
            Start::Setup { written, post, answer } => {
                proof {
                    let (p, q) = virtual_interrupt(input@)->Some_0;
                    proofs::lemma_setup(
                        pre@,
                        post@,
                        answer@,
                        cpu as nat,
                        input@,
                        output@,
                        written,
                        p,
                        q,
                    );
                }
                (status::SUCCESS, written, post, answer, pre, post, Ghost(Map::empty()))
            },
            Start::Scanned { partition, request, out, scan } => {
                let ghost after = *self;
                let ghost p = partition as nat;
                let written = out.write_wake(output);
                let ghost h = finalized::model(scan@.holds);
                let ghost answer = Output::Interrupts {
                    took: scan@.took,
                    wake: wakes(h, scan@.took),
                    empty_destination: request@.empty_destination(h),
                };
                let ghost post = after.scanned_post(pre@, p);
                let ghost end = scan_end(pre@, cpu as nat, p, request, scan@);
                proof {
                    lemma_finalized(before, after, pre@, cpu as nat, p, request, scan@, out);
                    assert(output@.take(32) == wake_set(wakes(h, scan@.took)));
                    proofs::lemma_scanned(
                        pre@,
                        end,
                        post,
                        cpu as nat,
                        p,
                        request,
                        scan@,
                        input@,
                        output@,
                    );
                }
                (
                    status::SUCCESS,
                    written,
                    Ghost(post),
                    Ghost(answer),
                    pre,
                    Ghost(end),
                    Ghost(spec::call_holds(scan@.holds)),
                )
            },
        }
    }
}

} // verus!
