// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The state calls as hv's dispatcher hands them over: GET_VP_STATE and SET_VP_STATE, whose XSAVE
//! state is in root pages that the input lists, after a 24-byte header, besides the VP's register
//! page, which the decoding reads as `Inputs::registers`, and the state's copy, which it reads as
//! `Inputs::state`. Each checks its header and its pages before the table sees the call; the
//! table checks the pages' size once it holds the VP. GET_VP_STATE reports the state's size in its
//! output page, also when the pages can't hold the state, so that a VMM asks for the size with no
//! pages (docs/abi.md).

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::hypercall::{Status, status as code};
#[cfg(verus_only)]
use hv_abi_verus::vp::call_code::{GET_VP_STATE, SET_VP_STATE};
use hv_abi_verus::vp::{VP_STATE_MAX_PAGES, state_type};
#[cfg(verus_only)]
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
#[cfg(verus_only)]
use hv_hypercall::handler::Model;
use hv_hypercall::page::{Page, read_u32, read_u64, write_u64};
#[cfg(verus_only)]
use hv_spec::abi::code as call_code;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{known_register, xsave_call, xsave_ids, xsave_regs};
#[cfg(verus_only)]
use hv_spec::abi::decode::{self, Inputs, le_u32, le_u64, malformed, root_ram, value};
#[cfg(verus_only)]
use hv_spec::abi::encode::failure_output_page;
#[cfg(verus_only)]
use hv_spec::abi::reset_value;
#[cfg(verus_only)]
use hv_spec::env::proofs::lemma_runs_settle_refl;
#[cfg(verus_only)]
use hv_spec::env::runs_settle;
#[cfg(verus_only)]
use hv_spec::hypercall::Call;
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{idle_child_vp, tsc_register, values_valid};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::{Regs, VpRef};
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::state::Vp;
use vstd::prelude::*;

use super::super::status;
#[cfg(verus_keep_ghost)]
use super::proofs as vp_proofs;
#[cfg(verus_only)]
use crate::partition::vp::spec::valid_all;
use crate::partition::{Error, Partitions, Reason};
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// What a state call returns: what a register call does (`registers::Ran`), and the copy of the
/// state that SET_VP_STATE's decoding reads, or the bytes that GET_VP_STATE writes into its pages.
pub type StateRan = (
    Status,
    usize,
    Ghost<State>,
    Ghost<Output>,
    Ghost<State>,
    Ghost<State>,
    Ghost<Seq<u8>>,
    Ghost<Seq<u8>>,
);

/// Output buffer `output`, of which hv copies `length` bytes to the root's output page, starts
/// with what the failure with status `st` of the VMCALL with inputs `i`, decoded in `s`, writes
/// (hv-spec's `failure_output_page`): the state's size for a GET_VP_STATE whose pages are too
/// small, and nothing for any other failure.
pub open spec fn failure_wrote(
    s: State,
    i: Inputs,
    st: Status,
    output: Seq<u8>,
    length: nat,
) -> bool {
    let bytes = failure_output_page(s, i, st.0 as nat);
    bytes.len() <= length && output.take(bytes.len() as int) =~= bytes
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The pages of a state call's input page `input` in `pre`, which the table refines: their
    /// number and the first one's frame, or zero if there's none, if the header has a zero
    /// reserved field, no more pages than `VP_STATE_MAX_PAGES`, and the XSAVE state's type, and
    /// each page is the root's RAM. Otherwise, the status of the first check that fails, which
    /// the decoding gives whatever else the VMCALL reads.
    fn state_pages(&self, pre: Ghost<State>, input: &Page) -> (r: Result<(u32, u64), Status>)
        requires
            self.refines(pre@),
        ensures
            match r {
                Ok((count, first)) => {
                    &&& count == le_u32(input@, 16)
                    &&& count <= VP_STATE_MAX_PAGES
                    &&& le_u32(input@, 20) == 0
                    &&& le_u32(input@, 12) == state_type::XSAVE.0
                    &&& forall|k: int|
                        0 <= k < count ==> root_ram(
                            pre@,
                            #[trigger] le_u64(input@, 24 + 8 * k) as nat,
                        )
                    &&& count > 0 ==> first == le_u64(input@, 24) && root_ram(pre@, first as nat)
                },
                Err(st) => {
                    &&& st != code::SUCCESS && st != code::INSUFFICIENT_MEMORY
                    &&& st != code::INSUFFICIENT_BUFFER
                    &&& forall|i: Inputs|
                        i.page == input@ ==> #[trigger] xsave_call(pre@, i) == malformed(i.rcx, st)
                },
            },
    {
        let (kind, count) = (read_u32(input, 12), read_u32(input, 16));
        if read_u32(input, 20) != 0 || count > VP_STATE_MAX_PAGES || (kind != state_type::XSAVE.0
            && kind != state_type::APIC.0) {
            return Err(code::INVALID_PARAMETER);
        }
        if kind == state_type::APIC.0 {
            return Err(code::FEATURE_UNAVAILABLE);
        }
        let (mut k, mut first): (u32, u64) = (0, 0);
        while k < count
            invariant
                self.refines(pre@),
                count == le_u32(input@, 16),
                count <= VP_STATE_MAX_PAGES,
                kind == le_u32(input@, 12),
                kind == state_type::XSAVE.0,
                le_u32(input@, 20) == 0,
                k <= count,
                k > 0 ==> first == le_u64(input@, 24) && root_ram(pre@, first as nat),
                forall|j: int|
                    0 <= j < k ==> root_ram(pre@, #[trigger] le_u64(input@, 24 + 8 * j) as nat),
            decreases count - k,
        {
            let page = read_u64(input, 24 + 8 * k as usize);
            if !self.root_page(page, pre) {
                proof {
                    assert forall|i: Inputs| i.page == input@ implies #[trigger] xsave_call(pre@, i)
                        == malformed(i.rcx, code::ACCESS_DENIED) by {
                        assert(0 <= k < le_u32(i.page, 16));
                        assert(!root_ram(pre@, le_u64(i.page, 24 + 8 * k) as nat));
                    }
                }
                return Err(code::ACCESS_DENIED);
            }
            if k == 0 {
                first = page;
            }
            k += 1;
        }
        Ok((count, first))
    }

    /// GET_VP_STATE from input page `input`, from CPU `me`, into `output`: the XSAVE state of the
    /// VP that the header names, into the root pages that the input lists, and its size in the
    /// output page, which the call also reports when the pages are too small. It returns what
    /// GET_VP_REGISTERS does, and the bytes that it wrote into the pages, from the start of the
    /// first.
    pub fn get_vp_state_call(
        &mut self,
        pre: Ghost<State>,
        me: u32,
        input: &Page,
        output: &mut Page,
    ) -> (r: StateRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            r.1 <= PAGE_SIZE,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_settle(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && i.state == r.7@ && call_code(i.rcx)
                    == value(GET_VP_STATE) ==> {
                    &&& simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@)
                    &&& simple_wrote(
                        r.4@,
                        i,
                        decode::vp::decode(r.4@, i),
                        r.0,
                        r.3@,
                        final(output)@,
                        r.1 as nat,
                    )
                    &&& decode::vp::decode(r.4@, i) is Malformed ==> failure_wrote(
                        r.4@,
                        i,
                        r.0,
                        final(output)@,
                        r.1 as nat,
                    )
                },
    {
        hide(decode::vp::decode);
        hide(xsave_call);
        let mut page = [0u8;4096];
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            vp_proofs::lemma_zero_page(page@);
        }
        let (count, first) = match self.state_pages(pre, input) {
            Ok(pages) => pages,
            Err(st) => {
                proof {
                    assert forall|i: Inputs|
                        i.page == input@ && call_code(i.rcx) == value(
                            GET_VP_STATE,
                        ) implies #[trigger] decode::vp::decode(pre@, i) == malformed(
                        i.rcx,
                        st,
                    ) by {
                        proofs::lemma_xsave_decode(pre@, i);
                    }
                }
                return (
                    st,
                    0,
                    pre,
                    Ghost(Output::None),
                    pre,
                    pre,
                    Ghost(page@),
                    Ghost(Seq::empty()),
                );
            },
        };
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let (r, size, post, lin, _out, bytes) = self.get_vp_state(
            p,
            index,
            count,
            first,
            &mut page,
            me,
            pre,
        );
        proof {
            assert forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(
                    GET_VP_STATE,
                ) implies #[trigger] decode::vp::decode(lin@, i) == proofs::state_call(lin@, i) by {
                proofs::lemma_state_call(pre@, lin@, i);
            }
        }
        let ghost call = Call::GetVpState {
            vp: v,
            ids: xsave_ids(lin@.vp(v)),
            dirty: if decode::vp::has_run_page(lin@, v) {
                decode::vp::dirty(page@)
            } else {
                Map::empty()
            },
        };
        match r {
            Ok(()) => {
                write_u64(output, 0, size);
                proof {
                    hv_hypercall::page::proofs::lemma_le_bytes(size);
                    hv_spec::env::proofs::lemma_pool_moves_refl(lin@);
                    assert(lin@.has_vp(v));
                }
                (
                    code::SUCCESS,
                    8,
                    post,
                    Ghost(Output::State { regs: _out@ }),
                    lin,
                    post,
                    Ghost(page@),
                    bytes,
                )
            },
            Err(Error::Invalid(Reason::Buffer)) => {
                write_u64(output, 0, size);
                proof {
                    hv_hypercall::page::proofs::lemma_le_bytes(size);
                }
                (
                    code::INSUFFICIENT_BUFFER,
                    8,
                    post,
                    Ghost(Output::None),
                    lin,
                    lin,
                    Ghost(page@),
                    Ghost(Seq::empty()),
                )
            },
            Err(e) => {
                let ghost failed = e == Error::Invalid(Reason::VpState);
                let ghost malformed = e == Error::Invalid(Reason::Parameter);
                proof {
                    if failed {
                        assert(lin@.has_vp(v) && decode::vp::dirty_wf(page@));
                        vp_proofs::lemma_ran(lin@, lin@, call, Err(e));
                    } else if !malformed {
                        vp_proofs::lemma_ran(pre@, post@, call, Err(e));
                    }
                }
                let ghost after = if failed {
                    lin@
                } else {
                    post@
                };
                (
                    status(e),
                    0,
                    post,
                    Ghost(Output::None),
                    lin,
                    Ghost(after),
                    Ghost(page@),
                    Ghost(Seq::empty()),
                )
            },
        }
    }

    /// SET_VP_STATE from input page `input`, from CPU `me`: the XSAVE state of the VP that the
    /// header names, from the root pages that the input lists, over what it takes from the VP's
    /// register page. It returns what GET_VP_STATE does, with no output, and the state copy that
    /// it decoded, the first page's: the decoding reads it only for an idle VP of a child.
    pub fn set_vp_state_call(&mut self, pre: Ghost<State>, me: u32, input: &Page) -> (r: StateRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            r.1 == 0,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_settle(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && i.state == r.7@ && call_code(i.rcx)
                    == value(SET_VP_STATE) ==> simple_ran(
                    r.4@,
                    r.5@,
                    #[trigger] decode::vp::decode(r.4@, i),
                    r.0,
                    r.3@,
                ),
    {
        hide(decode::vp::decode);
        hide(xsave_call);
        let (mut page, mut state) = ([0u8;4096], [0u8;4096]);
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            vp_proofs::lemma_zero_page(page@);
            reveal(tsc_register);
            self.lemma_stage_a(pre@);
        }
        let (count, first) = match self.state_pages(pre, input) {
            Ok(pages) => pages,
            Err(st) => {
                proof {
                    assert forall|i: Inputs|
                        i.page == input@ && call_code(i.rcx) == value(
                            SET_VP_STATE,
                        ) implies #[trigger] decode::vp::decode(pre@, i) == malformed(
                        i.rcx,
                        st,
                    ) by {
                        proofs::lemma_xsave_decode(pre@, i);
                    }
                }
                return (st, 0, pre, Ghost(Output::None), pre, pre, Ghost(page@), Ghost(state@));
            },
        };
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let (r, post, lin) = self.set_vp_state(
            p,
            index,
            count,
            first,
            &mut page,
            &mut state,
            me,
            pre,
        );
        let ghost copy = state@;
        proof {
            vp_proofs::lemma_vp_stage_a(pre@, lin@, v, me as nat);
            assert forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(
                    SET_VP_STATE,
                ) implies #[trigger] decode::vp::decode(lin@, i) == proofs::state_call(lin@, i) by {
                proofs::lemma_state_call(pre@, lin@, i);
            }
        }
        let ghost xregs = xsave_regs(lin@.vp(v), copy)->Some_0;
        let ghost low = if decode::vp::has_run_page(lin@, v) {
            decode::vp::taken(page@, lin@.vp(v))
        } else {
            Map::empty()
        };
        let ghost call = if idle_child_vp(lin@, v) {
            Call::SetVpState {
                vp: v,
                regs: decode::vp::merged(lin@.vp(v), low, xregs),
                activity: lin@.vp(v).activity,
            }
        } else {
            Call::SetVpState { vp: v, regs: low, activity: lin@.vp(v).activity }
        };
        proof {
            decode::vp::lemma_merged(lin@.vp(v), low, xregs);
        }
        match r {
            Ok(()) => {
                proof {
                    assert(lin@.has_vp(v));
                    assert(low == crate::partition::vp::spec::taken::<V>(
                        decode::vp::dirty(page@),
                        lin@.vp(v),
                    ));
                    assert(call->regs == low.union_prefer_right(xregs));
                    hv_spec::env::proofs::lemma_pool_moves_refl(post@);
                }
                (code::SUCCESS, 0, post, Ghost(Output::None), lin, post, Ghost(page@), Ghost(copy))
            },
            Err(e) => {
                let ghost failed = e == Error::Invalid(Reason::VpState);
                let ghost decoded = e == Error::Invalid(Reason::Parameter) || e == Error::Invalid(
                    Reason::Buffer,
                );
                let ghost held = e == Error::Invalid(Reason::RegisterValue);
                proof {
                    if failed {
                        assert(lin@.has_vp(v) && decode::vp::dirty_wf(page@));
                        vp_proofs::lemma_ran(lin@, lin@, call, Err(e));
                    } else if held {
                        assert(low == crate::partition::vp::spec::taken::<V>(
                            decode::vp::dirty(page@),
                            lin@.vp(v),
                        ));
                        vp_proofs::lemma_ran(lin@, lin@, call, Err(e));
                    } else if !decoded {
                        vp_proofs::lemma_ran(pre@, post@, call, Err(e));
                    }
                }
                let ghost after = if failed || held || decoded {
                    lin@
                } else {
                    post@
                };
                (
                    status(e),
                    0,
                    post,
                    Ghost(Output::None),
                    lin,
                    Ghost(after),
                    Ghost(page@),
                    Ghost(copy),
                )
            },
        }
    }
}

} // verus!
