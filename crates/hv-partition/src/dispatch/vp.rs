// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP calls but DispatchVp, and the translation, event, and policy calls (classes 2 to 4), as
//! hv's dispatcher hands them over (hv-hypercall's `VpCalls`). Each decodes its input page as
//! hv-spec's decoding does, and refuses an invalid field with `INVALID_PARAMETER` before the table
//! sees the call; the table's failures take the statuses of their reasons, as the other classes'
//! do. `vp_call` picks the call by its code.

use hv_abi_verus::event::{interrupt_type, translate_flags};
#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::hypercall::{Status, status as code};
#[cfg(verus_only)]
use hv_abi_verus::policy::call_code::SET_HYPERCALL_POLICY;
use hv_abi_verus::policy::{
    HYPERCALL_POLICY_MAX, MSR_POLICY_MAX, SET_CPUID_MAX, SUPPORTED_CPUID_MAX, cpuid_entry,
};
#[cfg(verus_only)]
use hv_abi_verus::{event::call_code::ASSERT_INTERRUPT, vp::call_code::SET_VP_STATE};
use hv_abi_verus::{
    event::call_code::TRANSLATE_GVA,
    policy::call_code::{GET_SUPPORTED_CPUID, SET_MSR_POLICY, SET_VP_CPUID},
    vp::call_code::{CREATE_VP, DELETE_VP, GET_VP_REGISTERS, GET_VP_STATE, SET_VP_REGISTERS},
};
#[cfg(verus_only)]
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
use hv_hypercall::control;
#[cfg(verus_only)]
use hv_hypercall::handler::Model;
use hv_hypercall::handler::VpCalls;
use hv_hypercall::page::{Page, read_u16, read_u32, read_u64, write_u64};
use hv_hypercall::vmcall::VmcallRegs;
#[cfg(verus_only)]
use hv_spec::abi::code as call_code;
#[cfg(verus_only)]
use hv_spec::abi::decode::policy::{cpuid_entry_wf, cpuid_key};
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::abi::decode::{self, Inputs, le_u16, le_u32, le_u64, value};
#[cfg(verus_only)]
use hv_spec::abi::encode::{cpuid_results, le_bytes};
#[cfg(verus_only)]
use hv_spec::abi::reset_value;
#[cfg(verus_only)]
use hv_spec::env::proofs::lemma_runs_settle_refl;
#[cfg(verus_only)]
use hv_spec::env::runs_settle;
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::handleable_msrs;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{cpuid_allowed, values_valid};
#[cfg(verus_only)]
use hv_spec::hypercall::{Call, supported_cpuid};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::{Regs, VpRef};
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::state::{CpuidKey, Vp};
use vstd::prelude::*;

#[cfg(verus_only)]
use super::spec::{entry_at, query_at, range_at, result_bytes, result_status, vp_checked, vp_ran};
use super::status;
#[cfg(verus_only)]
use crate::partition::Reason;
#[cfg(verus_only)]
use crate::partition::vp::spec::{addressed_at, valid_all};
use crate::partition::{Error, Partitions};
#[cfg(verus_only)]
use crate::ports::spec::cpuid_of;
use crate::ports::vps::CpuidEntry;
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};

mod interrupt;
#[cfg(verus_keep_ghost)]
mod proofs;
mod registers;
mod state;

verus! {

/// The ABI status of result `r` of a call without an output.
fn status_of(r: Result<(), Error>) -> (st: Status)
    ensures
        st == result_status(r),
{
    match r {
        Ok(()) => code::SUCCESS,
        Err(e) => status(e),
    }
}

/// The CPUID entry at index `k` of a SET_VP_CPUID input page `input`, or `None` if it sets a
/// reserved field or flag, or a subleaf that isn't significant.
fn read_entry(input: &Page, k: usize) -> (r: Option<CpuidEntry>)
    requires
        k < SET_CPUID_MAX,
    ensures
        r is Some == cpuid_entry_wf(input@, 16 + 32 * k),
        r matches Some(e) ==> e@ == entry_at(input@, k as int) && (e.significant || e.subleaf == 0),
{
    let off = 16 + 32 * k;
    let (subleaf, flags) = (read_u32(input, off + 4), read_u32(input, off + 8));
    let significant = flags & cpuid_entry::SUBLEAF_SIGNIFICANT != 0;
    if read_u32(input, off + 28) != 0 || flags & cpuid_entry::RESERVED != 0 || !significant
        && subleaf != 0 {
        return None;
    }
    let result = [
        read_u32(input, off + 12),
        read_u32(input, off + 16),
        read_u32(input, off + 20),
        read_u32(input, off + 24),
    ];
    Some(CpuidEntry { leaf: read_u32(input, off), subleaf, significant, result })
}

/// CPUID entries `a` and `b`, which set no subleaf that isn't significant, have the same key.
fn same_key(a: &CpuidEntry, b: &CpuidEntry) -> (r: bool)
    requires
        a.significant || a.subleaf == 0,
        b.significant || b.subleaf == 0,
    ensures
        r == (a@.0 == b@.0),
{
    a.leaf == b.leaf && a.significant == b.significant && a.subleaf == b.subleaf
}

/// One of the first `k` entries of `entries`, which set no subleaf that isn't significant, has the
/// key of `entry`.
fn has_key(entries: &[CpuidEntry; SET_CPUID_MAX as usize], k: usize, entry: &CpuidEntry) -> (r:
    bool)
    requires
        k <= SET_CPUID_MAX,
        entry.significant || entry.subleaf == 0,
        forall|a: int|
            #![trigger entries@[a]]
            0 <= a < k ==> entries@[a].significant || entries@[a].subleaf == 0,
    ensures
        r == exists|a: int| #![trigger entries@[a]] 0 <= a < k && entries@[a]@.0 == entry@.0,
{
    let mut j: usize = 0;
    while j < k
        invariant
            j <= k <= SET_CPUID_MAX,
            entry.significant || entry.subleaf == 0,
            forall|a: int|
                #![trigger entries@[a]]
                0 <= a < k ==> entries@[a].significant || entries@[a].subleaf == 0,
            forall|a: int| #![trigger entries@[a]] 0 <= a < j ==> entries@[a]@.0 != entry@.0,
        decreases k - j,
    {
        if same_key(&entries[j], entry) {
            return true;
        }
        j += 1;
    }
    false
}

/// The first `count` CPUID entries of a SET_VP_CPUID input page `input`, if none sets a reserved
/// field or flag, or a subleaf that isn't significant, and no two have the same key.
fn read_entries(input: &Page, count: usize) -> (r: Option<[CpuidEntry; SET_CPUID_MAX as usize]>)
    requires
        count <= SET_CPUID_MAX,
    ensures
        r is Some == {
            &&& forall|k: int| 0 <= k < count ==> #[trigger] cpuid_entry_wf(input@, 16 + 32 * k)
            &&& forall|a: int, b: int|
                0 <= a < b < count ==> #[trigger] cpuid_key(input@, 16 + 32 * a)
                    != #[trigger] cpuid_key(input@, 16 + 32 * b)
        },
        r matches Some(entries) ==> forall|j: int|
            0 <= j < count ==> #[trigger] entries@[j]@ == entry_at(input@, j),
{
    let empty = CpuidEntry { leaf: 0, subleaf: 0, significant: false, result: [0;4] };
    let mut entries = [empty;SET_CPUID_MAX as usize];
    let mut k: usize = 0;
    // The invariants keep the entries' keys apart through the input page's, whose terms stay the
    // same from one iteration to the next, unlike the array's.
    while k < count
        invariant
            k <= count <= SET_CPUID_MAX,
            entries@.len() == SET_CPUID_MAX,
            forall|j: int| 0 <= j < k ==> #[trigger] entries@[j]@ == entry_at(input@, j),
            forall|j: int|
                #![trigger entries@[j]]
                0 <= j < k ==> entries@[j].significant || entries@[j].subleaf == 0,
            forall|j: int| 0 <= j < k ==> #[trigger] cpuid_entry_wf(input@, 16 + 32 * j),
            forall|a: int, b: int|
                0 <= a < b < k ==> #[trigger] cpuid_key(input@, 16 + 32 * a)
                    != #[trigger] cpuid_key(input@, 16 + 32 * b),
        decreases count - k,
    {
        let entry = match read_entry(input, k) {
            Some(entry) => entry,
            None => {
                proof {
                    assert(!cpuid_entry_wf(input@, 16 + 32 * k));
                }
                return None;
            },
        };
        if has_key(&entries, k, &entry) {
            proof {
                let a = choose|a: int|
                    #![trigger entries@[a]]
                    0 <= a < k && entries@[a]@.0 == entry@.0;
                assert(entries@[a]@ == entry_at(input@, a));
                assert(cpuid_key(input@, 16 + 32 * a) == cpuid_key(input@, 16 + 32 * k));
            }
            return None;
        }
        let ghost before = entries@;
        entries[k] = entry;
        proof {
            assert forall|a: int| 0 <= a < k implies #[trigger] cpuid_key(input@, 16 + 32 * a)
                != cpuid_key(input@, 16 + 32 * k) by {
                assert(before[a]@ == entry_at(input@, a));
            }
            assert(entries@ == before.update(k as int, entry));
        }
        k += 1;
    }
    Some(entries)
}

/// Writes `v`, little-endian, to `page[off..off + 4]`.
fn write_u32(page: &mut Page, off: usize, v: u32)
    requires
        off + 4 <= PAGE_SIZE,
    ensures
        final(page)@ == old(page)@.take(off as int) + le_bytes(v as nat, 4) + old(page)@.skip(
            off + 4,
        ),
{
    page[off] = v as u8;
    page[off + 1] = (v >> 8u32) as u8;
    page[off + 2] = (v >> 16u32) as u8;
    page[off + 3] = (v >> 24u32) as u8;
    proof {
        proofs::lemma_le_u32_bytes(v);
        assert(page@ =~= old(page)@.take(off as int) + le_bytes(v as nat, 4) + old(page)@.skip(
            off + 4,
        ));
    }
}

/// Writes CPUID results `r` to `page[off..off + 16]`: EAX, EBX, ECX, and EDX.
fn write_result(page: &mut Page, off: usize, r: [u32; 4])
    requires
        off + 16 <= PAGE_SIZE,
    ensures
        final(page)@ == old(page)@.take(off as int) + result_bytes(r) + old(page)@.skip(off + 16),
{
    let ghost before = page@;
    write_u32(page, off, r[0]);
    write_u32(page, off + 4, r[1]);
    write_u32(page, off + 8, r[2]);
    write_u32(page, off + 12, r[3]);
    proof {
        assert(page@ =~= before.take(off as int) + result_bytes(r) + before.skip(off + 16));
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// CREATE_VP from input page `input`: the VP that the header names, and its run page's frames
    /// at offsets 16 and 24, which must differ; the flags at 12 must be zero.
    pub fn create_vp_call(&mut self, pre: Ghost<State>, input: &Page) -> (r: (Status, Ghost<State>))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(CREATE_VP) ==> simple_ran(
                    pre@,
                    r.1@,
                    #[trigger] decode::vp::decode(pre@, i),
                    r.0,
                    Output::None,
                ),
    {
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let run_page = [read_u64(input, 16), read_u64(input, 24)];
        if read_u32(input, 12) != 0 || run_page[0] == run_page[1] {
            return (code::INVALID_PARAMETER, pre);
        }
        proof {
            proofs::lemma_max_vps();
        }
        let (r, post) = self.create_vp(p, index, run_page, pre);
        proof {
            let v = VpRef { partition: p as nat, index: index as nat };
            let pages = set![run_page[0] as nat, run_page[1] as nat];
            proofs::lemma_create_refused(pre@, v, pages, r);
            proofs::lemma_ran(pre@, post@, Call::CreateVp { vp: v, run_page: pages }, r);
        }
        (status_of(r), post)
    }

    /// ASSERT_INTERRUPT from input page `input`: the VP that the header names, and the event's type
    /// at offset 12 and vector at 16: a fixed interrupt's vector, 16 to 255, or zero for an NMI,
    /// which the model calls vector 2; the reserved field at 20 must be zero.
    pub fn assert_interrupt_call(&mut self, pre: Ghost<State>, me: u32, input: &Page) -> (r: (
        Status,
        Ghost<State>,
        Ghost<State>,
        Ghost<Output>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            runs_settle(pre@, r.2@, me as nat),
            ({
                let (st, post, lin, out) = r;
                if st.0 == code::SUCCESS.0 {
                    addressed_at(pre@, lin@, decode::header_vp(input@))
                } else {
                    post@ == pre@ && lin@ == pre@ && out@ is None
                }
            }),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(ASSERT_INTERRUPT) ==> simple_ran(
                    r.2@,
                    r.1@,
                    #[trigger] decode::event::decode(r.2@, i),
                    r.0,
                    r.3@,
                ),
    {
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (kind, vector) = (read_u32(input, 12), read_u32(input, 16));
        let fixed = kind == interrupt_type::FIXED.0 && (16..=255).contains(&vector);
        let nmi = kind == interrupt_type::NMI.0 && vector == 0;
        if read_u32(input, 20) != 0 || !(fixed || nmi) {
            proof {
                lemma_runs_settle_refl(pre@, me as nat);
            }
            return (code::INVALID_PARAMETER, pre, pre, Ghost(Output::None));
        }
        let vector = if nmi {
            2
        } else {
            vector
        };
        let (r, post, lin, out) = self.assert_interrupt(p, index, vector, me, pre);
        proof {
            let v = VpRef { partition: p as nat, index: index as nat };
            if r is Ok {
                hv_spec::env::proofs::lemma_pool_moves_refl(post@);
            } else {
                let call = Call::AssertInterrupt { vp: v, vector: vector as nat, level: false };
                proofs::lemma_ran(lin@, post@, call, r);
            }
        }
        (status_of(r), post, lin, out)
    }

    /// SET_MSR_POLICY from input page `input`: the child at offset 0, and as many MSR ranges after
    /// the header as the count at 8 says, up to `MSR_POLICY_MAX`, each from its first MSR to its
    /// last, which can't be below the first; the reserved field at 12 must be zero.
    pub fn msr_policy_call(&mut self, pre: Ghost<State>, input: &Page) -> (r: (
        Status,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
            V::handleable() == handleable_msrs(),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(SET_MSR_POLICY) ==> simple_ran(
                    pre@,
                    r.1@,
                    #[trigger] decode::policy::decode(i),
                    r.0,
                    Output::None,
                ),
    {
        let count = read_u32(input, 8);
        if read_u32(input, 12) != 0 || count > MSR_POLICY_MAX {
            return (code::INVALID_PARAMETER, pre);
        }
        let mut ranges = [(0u32, 0u32);MSR_POLICY_MAX as usize];
        let mut k: usize = 0;
        while k < count as usize
            invariant
                self.refines(pre@),
                count == le_u32(input@, 8),
                le_u32(input@, 12) == 0,
                count <= MSR_POLICY_MAX,
                k <= count,
                ranges@.len() == MSR_POLICY_MAX,
                forall|j: int|
                    0 <= j < k ==> #[trigger] ranges@[j] == range_at(input@, j) && ranges@[j].0
                        <= ranges@[j].1,
            decreases count - k,
        {
            let (first, last) = (read_u32(input, 16 + 8 * k), read_u32(input, 16 + 8 * k + 4));
            if last < first {
                proof {
                    assert(le_u32(input@, 16 + 8 * k + 4) < le_u32(input@, 16 + 8 * k));
                }
                return (code::INVALID_PARAMETER, pre);
            }
            ranges[k] = (first, last);
            k += 1;
        }
        let all: &[(u32, u32)] = &ranges;
        let ranges = &all[..count as usize];
        proof {
            proofs::lemma_msr_ranges(input@, all@, count as nat);
            assert forall|k: int| 0 <= k < count implies !(#[trigger] le_u32(input@, 16 + 8 * k + 4)
                < le_u32(input@, 16 + 8 * k)) by {
                assert(all@[k] == range_at(input@, k));
            }
        }
        let (r, post) = self.set_msr_policy(read_u64(input, 0), ranges, pre);
        proof {
            let msrs = decode::policy::msr_ranges(input@, count as nat);
            let call = Call::SetMsrPolicy { partition: le_u64(input@, 0) as nat, msrs };
            proofs::lemma_ran(pre@, post@, call, r);
        }
        (status_of(r), post)
    }

    /// SET_HYPERCALL_POLICY from input page `input`: the child at offset 0, and as many TLFS call
    /// codes after the header, two bytes each, as the count at 8 says, up to
    /// `HYPERCALL_POLICY_MAX`; the reserved field at 12 must be zero.
    pub fn hypercall_policy_call(&mut self, pre: Ghost<State>, input: &Page) -> (r: (
        Status,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(SET_HYPERCALL_POLICY) ==> simple_ran(
                    pre@,
                    r.1@,
                    #[trigger] decode::policy::decode(i),
                    r.0,
                    Output::None,
                ),
    {
        let count = read_u32(input, 8);
        if read_u32(input, 12) != 0 || count > HYPERCALL_POLICY_MAX {
            return (code::INVALID_PARAMETER, pre);
        }
        let mut codes = [0u16;HYPERCALL_POLICY_MAX as usize];
        let mut k: usize = 0;
        while k < count as usize
            invariant
                self.refines(pre@),
                count == le_u32(input@, 8),
                le_u32(input@, 12) == 0,
                count <= HYPERCALL_POLICY_MAX,
                k <= count,
                codes@.len() == HYPERCALL_POLICY_MAX,
                forall|j: int| 0 <= j < k ==> #[trigger] codes@[j] == le_u16(input@, 16 + 2 * j),
            decreases count - k,
        {
            codes[k] = read_u16(input, 16 + 2 * k);
            k += 1;
        }
        let all: &[u16] = &codes;
        let codes = &all[..count as usize];
        proof {
            proofs::lemma_tlfs_codes(input@, all@, count as nat);
        }
        let (r, post) = self.set_hypercall_policy(read_u64(input, 0), codes, pre);
        proof {
            let codes = decode::policy::tlfs_codes(input@, count as nat);
            let call = Call::SetHypercallPolicy { partition: le_u64(input@, 0) as nat, codes };
            proofs::lemma_ran(pre@, post@, call, r);
        }
        (status_of(r), post)
    }

    /// SET_VP_CPUID from input page `input`: the VP that the header names, and as many CPUID
    /// entries after the header as the count at 12 says, up to `SET_CPUID_MAX`. An entry sets no
    /// reserved field or flag, and no subleaf that isn't significant, and no two entries have the
    /// same key.
    pub fn cpuid_call(&mut self, pre: Ghost<State>, input: &Page) -> (r: (Status, Ghost<State>))
        requires
            old(self).refines(pre@),
            inv(pre@),
            forall|key: CpuidKey, result: (nat, nat, nat, nat)| #[trigger]
                cpuid_allowed(key, result) == V::cpuid_allowed(key, result),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(SET_VP_CPUID) ==> simple_ran(
                    pre@,
                    r.1@,
                    #[trigger] decode::policy::decode(i),
                    r.0,
                    Output::None,
                ),
    {
        let count = read_u32(input, 12);
        if count > SET_CPUID_MAX {
            return (code::INVALID_PARAMETER, pre);
        }
        let entries = match read_entries(input, count as usize) {
            Some(entries) => entries,
            None => {
                proof {
                    proofs::lemma_cpuid_invalid(input@, count as nat);
                }
                return (code::INVALID_PARAMETER, pre);
            },
        };
        let all: &[CpuidEntry] = &entries;
        let entries = &all[..count as usize];
        proof {
            proofs::lemma_cpuid_entries(input@, all@, count as nat);
        }
        let (r, post) = self.set_vp_cpuid(read_u64(input, 0), read_u32(input, 8), entries, pre);
        proof {
            let v = decode::header_vp(input@);
            let table = cpuid_of(entries@);
            assert(entries@ == all@.take(count as int));
            proofs::lemma_cpuid_refused(pre@, v, table, r);
            proofs::lemma_ran(pre@, post@, Call::SetVpCpuid { vp: v, entries: table }, r);
        }
        (status_of(r), post)
    }

    /// GET_SUPPORTED_CPUID from input page `input`, into `output`: what hv can virtualize for as
    /// many queries after the header as the count at 0 says, up to `SUPPORTED_CPUID_MAX`, each a
    /// leaf and a subleaf; the reserved field at 4 must be zero. The output holds the results, 16
    /// bytes each, in order.
    pub fn supported_cpuid_call(&self, _pre: Ghost<State>, input: &Page, output: &mut Page) -> (r: (
        Status,
        usize,
        Ghost<Output>,
    ))
        requires
            forall|q: (nat, nat)| #[trigger] V::supported(q) == supported_cpuid(q),
        ensures
            r.1 <= PAGE_SIZE,
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(GET_SUPPORTED_CPUID) ==> {
                    &&& simple_ran(_pre@, _pre@, #[trigger] decode::policy::decode(i), r.0, r.2@)
                    &&& simple_wrote(
                        _pre@,
                        i,
                        decode::policy::decode(i),
                        r.0,
                        r.2@,
                        final(output)@,
                        r.1 as nat,
                    )
                },
    {
        let count = read_u32(input, 0);
        if read_u32(input, 4) != 0 || count > SUPPORTED_CPUID_MAX {
            return (code::INVALID_PARAMETER, 0, Ghost(Output::None));
        }
        let ghost queries = Seq::new(count as nat, |k: int| query_at(input@, k));
        let ghost results = Seq::new(count as nat, |k: int| supported_cpuid(queries[k]));
        let mut k: usize = 0;
        while k < count as usize
            invariant
                k <= count <= SUPPORTED_CPUID_MAX,
                queries == Seq::new(count as nat, |k: int| query_at(input@, k)),
                results == Seq::new(count as nat, |k: int| supported_cpuid(queries[k])),
                forall|q: (nat, nat)| #[trigger] V::supported(q) == supported_cpuid(q),
                output@.take(16 * k) == cpuid_results(results.take(k as int)),
            decreases count - k,
        {
            let mut result = [[0u32;4];1];
            self.get_supported_cpuid(
                &[(read_u32(input, 8 + 8 * k), read_u32(input, 12 + 8 * k))],
                &mut result,
            );
            let ghost before = output@;
            write_result(output, 16 * k, result[0]);
            proof {
                proofs::lemma_cpuid_results_step(results, k as int, before, output@, result[0]);
            }
            k += 1;
        }
        proof {
            proofs::lemma_cpuid_results_len(results);
            assert(results.take(count as int) =~= results);
            assert(queries =~= Seq::new(
                count as nat,
                |k: int| (le_u32(input@, 8 + 8 * k) as nat, le_u32(input@, 12 + 8 * k) as nat),
            ));
            hv_spec::env::proofs::lemma_pool_moves_refl(_pre@);
        }
        (code::SUCCESS, 16 * count as usize, Ghost(Output::Cpuid { results }))
    }

    /// DELETE_VP, a fast call from CPU `me`: VP `r8` of child `rdx`. It returns its status, the
    /// lock holder's view after it, the state that it ran in, and the state after it, which is the
    /// view but where a dispatch ran the VP and the call failed.
    pub fn delete_vp_call(&mut self, pre: Ghost<State>, me: u32, rdx: u64, r8: u64) -> (r: (
        Status,
        Ghost<State>,
        Ghost<State>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            final(self).kept(old(self)),
            runs_settle(pre@, r.2@, me as nat),
            r.3@ == r.1@ || runs_settle(r.1@, r.3@, me as nat),
            forall|i: Inputs|
                i.rdx == rdx && i.r8 == r8 && call_code(i.rcx) == value(DELETE_VP) ==> simple_ran(
                    r.2@,
                    r.3@,
                    #[trigger] decode::vp::decode(r.2@, i),
                    r.0,
                    Output::None,
                ),
    {
        let (r, post, lin) = self.delete_vp(rdx, r8, me, pre);
        let ghost failed = r == Err::<(), Error>(Error::Invalid(Reason::VpState));
        proof {
            let call = Call::DeleteVp { vp: VpRef { partition: rdx as nat, index: r8 as nat } };
            if failed {
                proofs::lemma_ran(lin@, lin@, call, r);
            } else {
                proofs::lemma_ran(pre@, post@, call, r);
            }
        }
        let ghost after = if failed {
            lin@
        } else {
            post@
        };
        (status_of(r), post, lin, Ghost(after))
    }

    /// TRANSLATE_GVA from input page `input`, from CPU `me`, into `output`: the VP that the header
    /// names, the checks at offset 16, which set no reserved flag, and the guest-virtual page at
    /// 24; the reserved field at 12 must be zero. On success, the output is hv-abi's
    /// `TranslateGvaOutput`: the walk's result, a zero reserved field, and the guest-physical
    /// page. It returns its status, the output's length, the lock holder's view after it, its
    /// output, the state that it ran in, and the state after it, as DELETE_VP's, and what the
    /// decoding reads beyond the input page: the VP's register page, the table's copy or a zeroed
    /// page if the call made none (`Inputs::registers`), and the child's memory as the walk read it
    /// (`Inputs::guest`).
    #[verifier::spinoff_prover]
    pub fn translate_gva_call(
        &mut self,
        pre: Ghost<State>,
        me: u32,
        input: &Page,
        output: &mut Page,
    ) -> (r: Translated)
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
                i.page == input@ && i.registers == r.6@ && i.guest == r.7@ && call_code(i.rcx)
                    == value(TRANSLATE_GVA) ==> {
                    &&& simple_ran(r.4@, r.5@, #[trigger] decode::event::decode(r.4@, i), r.0, r.3@)
                    &&& simple_wrote(
                        r.4@,
                        i,
                        decode::event::decode(r.4@, i),
                        r.0,
                        r.3@,
                        final(output)@,
                        r.1 as nat,
                    )
                },
    {
        hide(decode::event::decode);
        // The table's contract gives the invariant and the runs' settling whole, and each
        // outcome's lemma proves its run.
        hide(runs_settle);
        hide(inv);
        hide(simple_ran);
        hide(simple_wrote);
        let mut page = [0u8;4096];
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            proofs::lemma_zero_page(page@);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let flags = read_u64(input, 16);
        if read_u32(input, 12) != 0 || flags & translate_flags::RESERVED != 0 {
            proof {
                proofs::lemma_translate_malformed(pre@, input@, output@);
            }
            return (
                code::INVALID_PARAMETER,
                0,
                pre,
                Ghost(Output::None),
                pre,
                pre,
                Ghost(page@),
                Ghost(Map::empty()),
            );
        }
        proof {
            proofs::lemma_translate_flags(flags);
        }
        let gva_page = read_u64(input, 24);
        let (r, post, lin, memory) = self.translate_gva(
            p,
            index,
            gva_page,
            flags,
            &mut page,
            me,
            pre,
        );
        match r {
            Ok((result, gpa_page)) => {
                let ghost blank = output@;
                write_u32(output, 0, result);
                let ghost first = output@;
                write_u32(output, 4, 0);
                let ghost second = output@;
                write_u64(output, 8, gpa_page);
                proof {
                    proofs::lemma_translation_bytes(
                        result,
                        gpa_page,
                        blank,
                        first,
                        second,
                        output@,
                    );
                    proofs::lemma_translated(
                        lin@,
                        input@,
                        page@,
                        memory@,
                        result,
                        gpa_page,
                        output@,
                    );
                }
                (
                    code::SUCCESS,
                    16,
                    post,
                    Ghost(Output::Translation { result: result as nat, page: gpa_page as nat }),
                    lin,
                    post,
                    Ghost(page@),
                    memory,
                )
            },
            Err(e) => {
                let ghost after = if e == Error::Invalid(Reason::VpState) {
                    lin@
                } else {
                    post@
                };
                proof {
                    proofs::lemma_translate_failed(
                        pre@,
                        lin@,
                        post@,
                        me as nat,
                        e,
                        input@,
                        page@,
                        memory@,
                        output@,
                    );
                }
                (status(e), 0, post, Ghost(Output::None), lin, Ghost(after), Ghost(page@), memory)
            },
        }
    }
}

/// What TRANSLATE_GVA returns to the dispatcher: its status, the output's length, the lock
/// holder's view after it, its output, the state that it ran in, the state after it, the register
/// page that the decoding reads, and the child's memory as the walk read it.
pub type Translated = (
    Status,
    usize,
    Ghost<State>,
    Ghost<Output>,
    Ghost<State>,
    Ghost<State>,
    Ghost<Seq<u8>>,
    Ghost<Map<nat, nat>>,
);

/// What the VP calls return to the dispatcher (`VpCalls::vp_call`): the status, the output's
/// length, the lock holder's view after the call, its output, the state that it ran in, and the
/// state after it.
type VpRan = (Status, usize, Ghost<State>, Ghost<Output>, Ghost<State>, Ghost<State>);

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The VP calls (class 2) but DispatchVp, which `vp_call` hands over, by call code: CreateVp
    /// and DeleteVp (`create_vp_ran`, `delete_vp_ran`), and the register and state calls in
    /// `state_call`. Each call's proof is a function of its own, which keeps each within the
    /// rlimit.
    #[verifier::spinoff_prover]
    fn object_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) / 0x100 == 2,
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, cpu as nat, regs, input@, final(output)@, r),
    {
        let code = control::code(regs.rcx);
        if code == CREATE_VP.0 {
            self.create_vp_ran(pre, cpu, regs, input, output)
        } else if code == DELETE_VP.0 {
            self.delete_vp_ran(pre, cpu, regs, input, output)
        } else {
            self.state_call(pre, cpu, regs, input, output)
        }
    }

    /// CREATE_VP's part of `object_call`.
    #[verifier::spinoff_prover]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn create_vp_ran(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) == CREATE_VP.0 as nat,
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, cpu as nat, regs, input@, final(output)@, r),
    {
        hide(decode::decode);
        hide(decode::vp::decode);
        hide(decode::event::decode);
        hide(decode::policy::decode);
        hide(decode::generic_failure);
        hide(simple_ran);
        hide(simple_wrote);
        hide(runs_settle);
        hide(inv);
        proof {
            lemma_runs_settle_refl(pre@, cpu as nat);
        }
        let ghost w = Inputs {
            rcx: regs.rcx as nat,
            rdx: regs.rdx as nat,
            r8: regs.r8 as nat,
            page: input@,
            state: Seq::empty(),
            control: Seq::empty(),
            registers: Seq::empty(),
            guest: Map::empty(),
        };
        proof {
            proofs::lemma_vp_codes(pre@, w);
        }
        let (st, post) = self.create_vp_call(pre, input);
        proof {
            let hc = decode::vp::decode(pre@, w);
            proofs::lemma_no_output(pre@, w, st, Output::None, output@);
            proofs::lemma_vp_ran(
                pre@,
                pre@,
                post@,
                cpu as nat,
                w,
                hc,
                st,
                Output::None,
                output@,
                0,
            );
        }
        (st, 0, post, Ghost(Output::None), pre, post)
    }

    /// DELETE_VP's part of `object_call`.
    #[verifier::spinoff_prover]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn delete_vp_ran(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) == DELETE_VP.0 as nat,
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, cpu as nat, regs, input@, final(output)@, r),
    {
        hide(decode::decode);
        hide(decode::vp::decode);
        hide(decode::event::decode);
        hide(decode::policy::decode);
        hide(decode::generic_failure);
        hide(simple_ran);
        hide(simple_wrote);
        hide(runs_settle);
        hide(inv);
        proof {
            lemma_runs_settle_refl(pre@, cpu as nat);
        }
        let ghost w = Inputs {
            rcx: regs.rcx as nat,
            rdx: regs.rdx as nat,
            r8: regs.r8 as nat,
            page: input@,
            state: Seq::empty(),
            control: Seq::empty(),
            registers: Seq::empty(),
            guest: Map::empty(),
        };
        proof {
            proofs::lemma_vp_codes(pre@, w);
        }
        let (st, post, lin, after) = self.delete_vp_call(pre, cpu, regs.rdx, regs.r8);
        proof {
            let hc = decode::vp::decode(lin@, w);
            proofs::lemma_no_output(lin@, w, st, Output::None, output@);
            proofs::lemma_vp_ran(
                pre@,
                lin@,
                after@,
                cpu as nat,
                w,
                hc,
                st,
                Output::None,
                output@,
                0,
            );
        }
        (st, 0, post, Ghost(Output::None), lin, after)
    }

    /// The rest of `object_call`: the class 2 calls on an existing VP, its register calls
    /// (`get_registers_ran`, `set_registers_ran`), and its state calls (`vp_state_call`), by call
    /// code.
    #[verifier::spinoff_prover]
    fn state_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) / 0x100 == 2,
            call_code(regs.rcx as nat) != CREATE_VP.0 as nat,
            call_code(regs.rcx as nat) != DELETE_VP.0 as nat,
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, cpu as nat, regs, input@, final(output)@, r),
    {
        let code = control::code(regs.rcx);
        let ghost w = Inputs {
            rcx: regs.rcx as nat,
            rdx: regs.rdx as nat,
            r8: regs.r8 as nat,
            page: input@,
            state: Seq::empty(),
            control: Seq::empty(),
            registers: Seq::empty(),
            guest: Map::empty(),
        };
        proof {
            // The class 2 codes left are the state calls'.
            proofs::lemma_vp_codes(pre@, w);
        }
        if code == GET_VP_REGISTERS.0 {
            self.get_registers_ran(pre, cpu, regs, input, output)
        } else if code == SET_VP_REGISTERS.0 {
            self.set_registers_ran(pre, cpu, regs, input, output)
        } else {
            self.vp_state_call(pre, cpu, regs, input, output)
        }
    }

    /// GET_VP_REGISTERS' part of `state_call`.
    #[verifier::spinoff_prover]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn get_registers_ran(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) == GET_VP_REGISTERS.0 as nat,
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, cpu as nat, regs, input@, final(output)@, r),
    {
        hide(decode::decode);
        hide(decode::vp::decode);
        hide(decode::event::decode);
        hide(decode::policy::decode);
        hide(decode::generic_failure);
        hide(simple_ran);
        hide(simple_wrote);
        hide(runs_settle);
        hide(inv);
        proof {
            lemma_runs_settle_refl(pre@, cpu as nat);
        }
        let ghost w = Inputs {
            rcx: regs.rcx as nat,
            rdx: regs.rdx as nat,
            r8: regs.r8 as nat,
            page: input@,
            state: Seq::empty(),
            control: Seq::empty(),
            registers: Seq::empty(),
            guest: Map::empty(),
        };
        proof {
            proofs::lemma_vp_codes(pre@, w);
        }
        let r = self.get_vp_registers_call(pre, cpu, input, output);
        proof {
            let w = Inputs { registers: r.6@, ..w };
            let hc = decode::vp::decode(r.4@, w);
            proofs::lemma_vp_ran(
                pre@,
                r.4@,
                r.5@,
                cpu as nat,
                w,
                hc,
                r.0,
                r.3@,
                output@,
                r.1 as nat,
            );
        }
        (r.0, r.1, r.2, r.3, r.4, r.5)
    }

    /// SET_VP_REGISTERS' part of `state_call`.
    #[verifier::spinoff_prover]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn set_registers_ran(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) == SET_VP_REGISTERS.0 as nat,
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, cpu as nat, regs, input@, final(output)@, r),
    {
        hide(decode::decode);
        hide(decode::vp::decode);
        hide(decode::event::decode);
        hide(decode::policy::decode);
        hide(decode::generic_failure);
        hide(simple_ran);
        hide(simple_wrote);
        hide(runs_settle);
        hide(inv);
        proof {
            lemma_runs_settle_refl(pre@, cpu as nat);
        }
        let ghost w = Inputs {
            rcx: regs.rcx as nat,
            rdx: regs.rdx as nat,
            r8: regs.r8 as nat,
            page: input@,
            state: Seq::empty(),
            control: Seq::empty(),
            registers: Seq::empty(),
            guest: Map::empty(),
        };
        proof {
            proofs::lemma_vp_codes(pre@, w);
        }
        let r = self.set_vp_registers_call(pre, cpu, input);
        proof {
            let w = Inputs { registers: r.6@, ..w };
            let hc = decode::vp::decode(r.4@, w);
            proofs::lemma_no_output(r.4@, w, r.0, r.3@, output@);
            proofs::lemma_vp_ran(pre@, r.4@, r.5@, cpu as nat, w, hc, r.0, r.3@, output@, 0);
        }
        (r.0, r.1, r.2, r.3, r.4, r.5)
    }

    /// The rest of `state_call`: GET_VP_STATE and SET_VP_STATE, by call code.
    #[verifier::spinoff_prover]
    fn vp_state_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) == GET_VP_STATE.0 as nat || call_code(regs.rcx as nat)
                == SET_VP_STATE.0 as nat,
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, cpu as nat, regs, input@, final(output)@, r),
    {
        hide(decode::decode);
        hide(decode::vp::decode);
        hide(decode::event::decode);
        hide(decode::policy::decode);
        hide(decode::generic_failure);
        hide(simple_ran);
        hide(simple_wrote);
        hide(runs_settle);
        hide(inv);
        // The lemmas take the calls' runs whole.
        hide(state::got);
        hide(state::set_ran);
        hide(vp_checked);
        hide(vp_ran);
        let code = control::code(regs.rcx);
        if code == GET_VP_STATE.0 {
            let r = self.get_vp_state_call(pre, cpu, input, output);
            proof {
                proofs::lemma_got_ran(pre@, cpu as nat, regs, input@, output@, r);
            }
            (r.0, r.1, r.2, r.3, r.4, r.5)
        } else {
            let r = self.set_vp_state_call(pre, cpu, input);
            proof {
                proofs::lemma_set_ran(pre@, cpu as nat, regs, input@, output@, r);
            }
            (r.0, r.1, r.2, r.3, r.4, r.5)
        }
    }

    /// The translation and event calls (class 3), which `vp_call` hands over, by call code.
    #[verifier::spinoff_prover]
    fn event_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) / 0x100 == 3,
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, cpu as nat, regs, input@, final(output)@, r),
    {
        hide(decode::decode);
        hide(decode::vp::decode);
        hide(decode::event::decode);
        hide(decode::policy::decode);
        hide(decode::generic_failure);
        hide(simple_ran);
        hide(simple_wrote);
        hide(runs_settle);
        let code = control::code(regs.rcx);
        let ghost w = Inputs {
            rcx: regs.rcx as nat,
            rdx: regs.rdx as nat,
            r8: regs.r8 as nat,
            page: input@,
            state: Seq::empty(),
            control: Seq::empty(),
            registers: Seq::empty(),
            guest: Map::empty(),
        };
        proof {
            proofs::lemma_vp_codes(pre@, w);
        }
        if code == TRANSLATE_GVA.0 {
            let r = self.translate_gva_call(pre, cpu, input, output);
            proof {
                let w = Inputs { registers: r.6@, guest: r.7@, ..w };
                let hc = decode::event::decode(r.4@, w);
                proofs::lemma_vp_ran(
                    pre@,
                    r.4@,
                    r.5@,
                    cpu as nat,
                    w,
                    hc,
                    r.0,
                    r.3@,
                    output@,
                    r.1 as nat,
                );
            }
            (r.0, r.1, r.2, r.3, r.4, r.5)
        } else {
            let (st, post, lin, out) = self.assert_interrupt_call(pre, cpu, input);
            proof {
                let hc = decode::event::decode(lin@, w);
                proofs::lemma_no_output(lin@, w, st, out@, output@);
                proofs::lemma_vp_ran(pre@, lin@, post@, cpu as nat, w, hc, st, out@, output@, 0);
            }
            (st, 0, post, out, lin, post)
        }
    }

    /// The policy calls (class 4), which `vp_call` hands over, by call code.
    // Four adapters' contracts over hv-spec's whole decoding need more than the crate's budget.
    #[verifier::rlimit(30)]
    fn policy_call(
        &mut self,
        pre: Ghost<State>,
        _cpu: Ghost<nat>,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            vp_checked(pre@, regs),
            call_code(regs.rcx as nat) / 0x100 == 4,
            V::handleable() == handleable_msrs(),
            forall|key: CpuidKey, result: (nat, nat, nat, nat)| #[trigger]
                cpuid_allowed(key, result) == V::cpuid_allowed(key, result),
            forall|q: (nat, nat)| #[trigger] V::supported(q) == supported_cpuid(q),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            vp_ran(pre@, _cpu@, regs, input@, final(output)@, r),
    {
        hide(decode::decode);
        hide(decode::vp::decode);
        hide(decode::event::decode);
        hide(decode::policy::decode);
        hide(decode::generic_failure);
        hide(simple_ran);
        hide(simple_wrote);
        hide(runs_settle);
        proof {
            lemma_runs_settle_refl(pre@, _cpu@);
        }
        let code = control::code(regs.rcx);
        let ghost w = Inputs {
            rcx: regs.rcx as nat,
            rdx: regs.rdx as nat,
            r8: regs.r8 as nat,
            page: input@,
            state: Seq::empty(),
            control: Seq::empty(),
            registers: Seq::empty(),
            guest: Map::empty(),
        };
        proof {
            proofs::lemma_vp_codes(pre@, w);
        }
        if code == GET_SUPPORTED_CPUID.0 {
            let (st, len, out) = self.supported_cpuid_call(pre, input, output);
            proof {
                let hc = decode::policy::decode(w);
                proofs::lemma_vp_ran(pre@, pre@, pre@, _cpu@, w, hc, st, out@, output@, len as nat);
            }
            (st, len, pre, out, pre, pre)
        } else if code == SET_VP_CPUID.0 {
            let (st, post) = self.cpuid_call(pre, input);
            proof {
                let hc = decode::policy::decode(w);
                proofs::lemma_no_output(pre@, w, st, Output::None, output@);
                proofs::lemma_vp_ran(pre@, pre@, post@, _cpu@, w, hc, st, Output::None, output@, 0);
            }
            (st, 0, post, Ghost(Output::None), pre, post)
        } else if code == SET_MSR_POLICY.0 {
            let (st, post) = self.msr_policy_call(pre, input);
            proof {
                let hc = decode::policy::decode(w);
                proofs::lemma_no_output(pre@, w, st, Output::None, output@);
                proofs::lemma_vp_ran(pre@, pre@, post@, _cpu@, w, hc, st, Output::None, output@, 0);
            }
            (st, 0, post, Ghost(Output::None), pre, post)
        } else {
            let (st, post) = self.hypercall_policy_call(pre, input);
            proof {
                let hc = decode::policy::decode(w);
                proofs::lemma_no_output(pre@, w, st, Output::None, output@);
                proofs::lemma_vp_ran(pre@, pre@, post@, _cpu@, w, hc, st, Output::None, output@, 0);
            }
            (st, 0, post, Ghost(Output::None), pre, post)
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> VpCalls for Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    fn vp_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> (r: VpRan) {
        proof {
            V::lemma_abi();
            proofs::lemma_values_valid::<V>();
        }
        if control::code(regs.rcx) < 0x300 {
            self.object_call(pre, cpu, regs, input, output)
        } else if control::code(regs.rcx) < 0x400 {
            self.event_call(pre, cpu, regs, input, output)
        } else {
            self.policy_call(pre, Ghost(cpu as nat), regs, input, output)
        }
    }
}

} // verus!
