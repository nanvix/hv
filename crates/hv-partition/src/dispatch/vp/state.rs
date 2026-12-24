// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The state calls as hv's dispatcher hands them over: GET_VP_STATE and SET_VP_STATE, whose XSAVE
//! state, or a stage B child's VP's `APIC` state, is in root pages that the input lists, after a
//! 24-byte header, besides the VP's register page, which the decoding reads as
//! `Inputs::registers`, and the state's copy, which it reads as `Inputs::state`. Each checks its
//! header and its pages before the table sees the call; the table checks the pages' size once it
//! holds the VP. GET_VP_STATE reports the state's size in its output page, also when the pages
//! can't hold the state, so that a VMM asks for the size with no pages (docs/abi.md).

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
use hv_spec::abi::apic::state::state_of;
#[cfg(verus_only)]
use hv_spec::abi::code as call_code;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{apic_partition, known_register, xsave_call};
#[cfg(verus_only)]
use hv_spec::abi::decode::{self, Inputs, le_u32, le_u64, malformed, root_ram, value};
#[cfg(verus_only)]
use hv_spec::abi::encode::{dwords, state_pages};
#[cfg(verus_only)]
use hv_spec::abi::reset_value;
#[cfg(verus_only)]
use hv_spec::env::proofs::lemma_runs_settle_refl;
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::tsc_offset_property;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{tsc_register, values_valid};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::Regs;
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::state::Vp;
#[cfg(verus_only)]
use hv_spec::system::lock::{runs_lag, runs_settle};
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

/// What a state call returns: what a register call does (`registers::Ran`), the copy of the state
/// that SET_VP_STATE's decoding reads, or the bytes that GET_VP_STATE writes into its pages, and
/// the host's TSC by which a VP's `APIC` state holds what's left of the timer's count, 0 for a call
/// that read none.
pub type StateRan = (
    Status,
    usize,
    Ghost<State>,
    Ghost<Output>,
    Ghost<State>,
    Ghost<State>,
    Ghost<Seq<u8>>,
    Ghost<Seq<u8>>,
    Ghost<u64>,
);

/// GET_VP_STATE from input page `input` ran as `r`, which `get_vp_state_call` returns, says, and
/// left `output` in the output buffer: as its decoding says, from any inputs with that page, the
/// registers that `r` read, and the bytes that it wrote into the pages.
pub open spec fn got(input: Seq<u8>, output: Seq<u8>, r: StateRan) -> bool {
    forall|i: Inputs|
        i.page == input && i.registers == r.6@ && i.state == r.7@ && call_code(i.rcx) == value(
            GET_VP_STATE,
        ) ==> {
            &&& simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@)
            &&& simple_wrote(r.4@, i, decode::vp::decode(r.4@, i), r.0, r.3@, output, r.1 as nat)
        }
}

/// GET_VP_STATE from input page `input`, which ran as `r` says (`got`), wrote `r.7` into the root
/// pages that the input lists, from the start of the first: if it succeeded, hv-spec's encoding of
/// the state that it read there (`abi::encode::state_pages`), as its decoding says, from any
/// inputs with that page and the registers and the TSC that `r` read, and nothing if it failed.
/// It's closed, so that the encoding stays out of the queries of the modules that only pass it on.
pub closed spec fn got_pages(input: Seq<u8>, r: StateRan) -> bool {
    if r.0 == code::SUCCESS {
        forall|i: Inputs|
            i.page == input && i.registers == r.6@ && i.tsc == r.8@ && call_code(i.rcx) == value(
                GET_VP_STATE,
            ) ==> {
                &&& #[trigger] decode::vp::decode(r.4@, i) is Simple
                &&& r.7@ == state_pages(r.4@, i, decode::vp::decode(r.4@, i)->call, r.3@)
            }
    } else {
        r.7@ == Seq::<u8>::empty()
    }
}

/// SET_VP_STATE from input page `input` ran as `r`, which `set_vp_state_call` returns, says: as
/// its decoding says, from any inputs with that page, the registers and the TSC that `r` read, and
/// the state copy that it decoded.
pub open spec fn set_ran(input: Seq<u8>, r: StateRan) -> bool {
    forall|i: Inputs|
        i.page == input && i.registers == r.6@ && i.state == r.7@ && i.tsc == r.8@ && call_code(
            i.rcx,
        ) == value(SET_VP_STATE) ==> simple_ran(
            r.4@,
            r.5@,
            #[trigger] decode::vp::decode(r.4@, i),
            r.0,
            r.3@,
        )
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The pages of a state call's input page `input` in `pre`, which the table refines: their
    /// number and the first one's frame, or zero if there's none, if the header has a zero
    /// reserved field, no more pages than `VP_STATE_MAX_PAGES`, and the XSAVE state's type, or the
    /// `APIC` state's for a VP of a stage B child, and each page is the root's RAM. Otherwise, the
    /// status of the first check that fails, which the decoding gives whatever else the VMCALL
    /// reads: the `APIC` state's type fails with `FEATURE_UNAVAILABLE` for any other VP.
    fn state_pages(&self, pre: Ghost<State>, input: &Page) -> (r: Result<(u32, u64), Status>)
        requires
            self.refines(pre@),
            inv(pre@),
        ensures
            match r {
                Ok((count, first)) => {
                    &&& count == le_u32(input@, 16)
                    &&& count <= VP_STATE_MAX_PAGES
                    &&& le_u32(input@, 20) == 0
                    &&& le_u32(input@, 12) == state_type::XSAVE.0 || (le_u32(input@, 12)
                        == state_type::APIC.0 && apic_partition(pre@, decode::header_vp(input@)))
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
            let apic = self.apic_partition(read_u64(input, 0), pre);
            proof {
                proofs::lemma_apic_partition(pre@, input@);
            }
            if !apic {
                return Err(code::FEATURE_UNAVAILABLE);
            }
        }
        let (mut k, mut first): (u32, u64) = (0, 0);
        while k < count
            invariant
                self.refines(pre@),
                count == le_u32(input@, 16),
                count <= VP_STATE_MAX_PAGES,
                kind == le_u32(input@, 12),
                kind == state_type::XSAVE.0 || (kind == state_type::APIC.0 && apic_partition(
                    pre@,
                    decode::header_vp(input@),
                )),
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
    /// VP that the header names, or a stage B child's VP's `APIC` state (`get_apic_state_call`),
    /// into the root pages that the input lists, and its size in the output page, which the call
    /// also reports when the pages are too small. It returns what GET_VP_REGISTERS does, and the
    /// bytes that it wrote into the pages, from the start of the first (`got_pages`).
    #[verifier::spinoff_prover]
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
            r.5@ == r.2@ || runs_lag(r.2@, r.5@, me as nat),
            got(input@, final(output)@, r),
            got_pages(input@, r),
    {
        let mut page = [0u8;4096];
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            vp_proofs::lemma_zero_page(page@);
        }
        let (count, first) = match self.state_pages(pre, input) {
            Ok(pages) => pages,
            Err(st) => {
                let ran = (
                    st,
                    0,
                    pre,
                    Ghost(Output::None),
                    pre,
                    pre,
                    Ghost(page@),
                    Ghost(Seq::empty()),
                    Ghost(0),
                );
                proof {
                    proofs::lemma_got_refused(pre@, input@, output@, ran);
                    proofs::lemma_got_no_pages(input@, ran);
                }
                return ran;
            },
        };
        if read_u32(input, 12) == state_type::APIC.0 {
            return self.get_apic_state_call(pre, me, input, output, count, first);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (r, size, post, lin, _out, bytes) = self.get_vp_state(
            p,
            index,
            count,
            first,
            &mut page,
            me,
            pre,
        );
        let ghost before = output@;
        proof {
            proofs::lemma_state_decode(pre@, lin@, me as nat, input@, value(GET_VP_STATE));
        }
        match r {
            Ok(()) => {
                write_u64(output, 0, size);
                let ran = (
                    code::SUCCESS,
                    8,
                    post,
                    Ghost(Output::State { regs: _out@ }),
                    lin,
                    post,
                    Ghost(page@),
                    bytes,
                    Ghost(0),
                );
                proof {
                    proofs::lemma_got_read(
                        pre@,
                        lin@,
                        input@,
                        page@,
                        _out@,
                        size,
                        before,
                        output@,
                        ran,
                    );
                }
                ran
            },
            Err(Error::Invalid(Reason::Buffer)) => {
                write_u64(output, 0, size);
                let ran = (
                    code::INSUFFICIENT_BUFFER,
                    8,
                    post,
                    Ghost(Output::None),
                    lin,
                    lin,
                    Ghost(page@),
                    Ghost(Seq::empty()),
                    Ghost(0),
                );
                proof {
                    proofs::lemma_got_short(lin@, input@, size, before, output@, ran);
                    proofs::lemma_got_no_pages(input@, ran);
                }
                ran
            },
            Err(e) => {
                let ghost after = if e == Error::Invalid(Reason::VpState) {
                    lin@
                } else {
                    post@
                };
                let ran = (
                    status(e),
                    0,
                    post,
                    Ghost(Output::None),
                    lin,
                    Ghost(after),
                    Ghost(page@),
                    Ghost(Seq::empty()),
                    Ghost(0),
                );
                proof {
                    proofs::lemma_got_failed(
                        pre@,
                        lin@,
                        post@,
                        me as nat,
                        e,
                        input@,
                        page@,
                        output@,
                        ran,
                    );
                    proofs::lemma_got_no_pages(input@, ran);
                }
                ran
            },
        }
    }

    /// SET_VP_STATE from input page `input`, from CPU `me`: the XSAVE state of the VP that the
    /// header names, or a stage B child's VP's `APIC` state (`set_apic_state_call`), from the root
    /// pages that the input lists, over what it takes from the VP's register page. It returns what
    /// GET_VP_STATE does, with no output, and the state copy that it decoded, the first page's:
    /// the decoding reads it only for an idle VP of a child.
    #[verifier::spinoff_prover]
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
            r.5@ == r.2@ || runs_lag(r.2@, r.5@, me as nat),
            set_ran(input@, r),
    {
        let (mut page, mut state) = ([0u8;4096], [0u8;4096]);
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            vp_proofs::lemma_zero_page(page@);
            reveal(tsc_register);
        }
        let (count, first) = match self.state_pages(pre, input) {
            Ok(pages) => pages,
            Err(st) => {
                let ran = (
                    st,
                    0,
                    pre,
                    Ghost(Output::None),
                    pre,
                    pre,
                    Ghost(page@),
                    Ghost(state@),
                    Ghost(0),
                );
                proof {
                    proofs::lemma_set_refused(input@, ran);
                }
                return ran;
            },
        };
        if read_u32(input, 12) == state_type::APIC.0 {
            return self.set_apic_state_call(pre, me, input, count, first);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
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
        proof {
            proofs::lemma_state_decode(pre@, lin@, me as nat, input@, value(SET_VP_STATE));
        }
        match r {
            Ok(()) => {
                let ran = (
                    code::SUCCESS,
                    0,
                    post,
                    Ghost(Output::None),
                    lin,
                    post,
                    Ghost(page@),
                    Ghost(state@),
                    Ghost(0),
                );
                proof {
                    proofs::lemma_set_ok::<V>(input@, ran);
                }
                ran
            },
            Err(e) => {
                let ghost after = if e == Error::Invalid(Reason::VpState) {
                    lin@
                } else {
                    post@
                };
                let ran = (
                    status(e),
                    0,
                    post,
                    Ghost(Output::None),
                    lin,
                    Ghost(after),
                    Ghost(page@),
                    Ghost(state@),
                    Ghost(0),
                );
                proof {
                    match e {
                        Error::Invalid(Reason::RegisterValue) => {
                            proofs::lemma_set_value::<V>(input@, ran);
                        },
                        Error::Invalid(Reason::Parameter) => proofs::lemma_set_malformed(
                            input@,
                            ran,
                        ),
                        Error::Invalid(Reason::Buffer) => proofs::lemma_set_short(input@, ran),
                        _ => proofs::lemma_set_failed(e, input@, ran),
                    }
                }
                ran
            },
        }
    }

    /// GET_VP_STATE of the `APIC` state of a stage B child's VP, from input page `input`, from CPU
    /// `me`, into `output`, once `get_vp_state_call` found that the header and the pages, `count`
    /// of them from root frame `first`, pass their checks (`state_pages`): the table's
    /// `get_vp_apic_state`, which writes the state at the start of the first page, and its size in
    /// the output page, which the call also reports when there are no pages.
    #[verifier::spinoff_prover]
    fn get_apic_state_call(
        &mut self,
        pre: Ghost<State>,
        me: u32,
        input: &Page,
        output: &mut Page,
        count: u32,
        first: u64,
    ) -> (r: StateRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            count == le_u32(input@, 16),
            count <= VP_STATE_MAX_PAGES,
            le_u32(input@, 20) == 0,
            le_u32(input@, 12) == state_type::APIC.0,
            apic_partition(pre@, decode::header_vp(input@)),
            forall|k: int|
                0 <= k < count ==> root_ram(pre@, #[trigger] le_u64(input@, 24 + 8 * k) as nat),
            count > 0 ==> first == le_u64(input@, 24) && root_ram(pre@, first as nat),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            r.1 <= PAGE_SIZE,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_lag(r.2@, r.5@, me as nat),
            got(input@, final(output)@, r),
            got_pages(input@, r),
    {
        let mut page = [0u8;4096];
        proof {
            vp_proofs::lemma_zero_page(page@);
            proofs::lemma_apic_partition(pre@, input@);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (r, size, post, lin, _out, bytes) = self.get_vp_apic_state(
            p,
            index,
            count,
            first,
            &mut page,
            me,
            pre,
        );
        let ghost before = output@;
        let ghost tsc = choose|tsc: u64|
            bytes@ == dwords(#[trigger] state_of(lin@.vp(decode::header_vp(input@)), tsc));
        proof {
            proofs::lemma_apic_decode(pre@, lin@, me as nat, input@, value(GET_VP_STATE));
        }
        match r {
            Ok(()) => {
                write_u64(output, 0, size);
                let ran = (
                    code::SUCCESS,
                    8,
                    post,
                    Ghost(Output::State { regs: _out@ }),
                    lin,
                    post,
                    Ghost(page@),
                    bytes,
                    Ghost(tsc),
                );
                proof {
                    proofs::lemma_apic_got_read(
                        lin@,
                        input@,
                        page@,
                        _out@,
                        size,
                        before,
                        output@,
                        ran,
                    );
                }
                ran
            },
            Err(Error::Invalid(Reason::Buffer)) => {
                write_u64(output, 0, size);
                let ran = (
                    code::INSUFFICIENT_BUFFER,
                    8,
                    post,
                    Ghost(Output::None),
                    lin,
                    lin,
                    Ghost(page@),
                    Ghost(Seq::empty()),
                    Ghost(0),
                );
                proof {
                    proofs::lemma_apic_got_short(lin@, input@, size, before, output@, ran);
                    proofs::lemma_got_no_pages(input@, ran);
                }
                ran
            },
            Err(e) => {
                let ghost after = if e == Error::Invalid(Reason::VpState) {
                    lin@
                } else {
                    post@
                };
                let ran = (
                    status(e),
                    0,
                    post,
                    Ghost(Output::None),
                    lin,
                    Ghost(after),
                    Ghost(page@),
                    Ghost(Seq::empty()),
                    Ghost(0),
                );
                proof {
                    proofs::lemma_apic_got_failed(
                        pre@,
                        lin@,
                        post@,
                        me as nat,
                        e,
                        input@,
                        page@,
                        output@,
                        ran,
                    );
                    proofs::lemma_got_no_pages(input@, ran);
                }
                ran
            },
        }
    }

    /// SET_VP_STATE of the `APIC` state of a stage B child's VP, from input page `input`, from CPU
    /// `me`, once `set_vp_state_call` found that the header and the pages, `count` of them from
    /// root frame `first`, pass their checks (`state_pages`): the table's `set_vp_apic_state`,
    /// which reads the state from the start of the first page, over what it takes from the VP's
    /// register page.
    #[verifier::spinoff_prover]
    fn set_apic_state_call(
        &mut self,
        pre: Ghost<State>,
        me: u32,
        input: &Page,
        count: u32,
        first: u64,
    ) -> (r: StateRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            count == le_u32(input@, 16),
            count <= VP_STATE_MAX_PAGES,
            le_u32(input@, 20) == 0,
            le_u32(input@, 12) == state_type::APIC.0,
            apic_partition(pre@, decode::header_vp(input@)),
            forall|k: int|
                0 <= k < count ==> root_ram(pre@, #[trigger] le_u64(input@, 24 + 8 * k) as nat),
            count > 0 ==> first == le_u64(input@, 24) && root_ram(pre@, first as nat),
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            r.1 == 0,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_lag(r.2@, r.5@, me as nat),
            set_ran(input@, r),
    {
        let (mut page, mut state) = ([0u8;4096], [0u8;4096]);
        proof {
            vp_proofs::lemma_zero_page(page@);
            proofs::lemma_apic_partition(pre@, input@);
            reveal(tsc_register);
            reveal(tsc_offset_property);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (r, post, lin, tsc) = self.set_vp_apic_state(
            p,
            index,
            count,
            first,
            &mut page,
            &mut state,
            me,
            pre,
        );
        proof {
            proofs::lemma_apic_decode(pre@, lin@, me as nat, input@, value(SET_VP_STATE));
        }
        match r {
            Ok(()) => {
                let ran = (
                    code::SUCCESS,
                    0,
                    post,
                    Ghost(Output::None),
                    lin,
                    post,
                    Ghost(page@),
                    Ghost(state@),
                    tsc,
                );
                proof {
                    proofs::lemma_apic_set_ok::<V>(input@, ran);
                }
                ran
            },
            Err(e) => {
                let ghost after = if e == Error::Invalid(Reason::VpState) {
                    lin@
                } else {
                    post@
                };
                let ran = (
                    status(e),
                    0,
                    post,
                    Ghost(Output::None),
                    lin,
                    Ghost(after),
                    Ghost(page@),
                    Ghost(state@),
                    tsc,
                );
                proof {
                    match e {
                        Error::Invalid(Reason::RegisterValue) => {
                            proofs::lemma_apic_set_value::<V>(input@, ran);
                        },
                        Error::Invalid(Reason::Parameter) => proofs::lemma_apic_set_malformed(
                            input@,
                            ran,
                        ),
                        Error::Invalid(Reason::Buffer) => proofs::lemma_apic_set_short(input@, ran),
                        _ => proofs::lemma_apic_set_failed(e, input@, ran),
                    }
                }
                ran
            },
        }
    }
}

} // verus!
