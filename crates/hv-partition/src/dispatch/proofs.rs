// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.
use hv_abi_verus::hypercall::status as code;
use hv_abi_verus::memory::{Access, access};
use hv_hypercall::handler::spec::{perms, rep_fails, simple_fails};
use hv_spec::abi::explain::{cpuid_status, frame_unusable, in_use, is};
use hv_spec::hypercall::memory::{in_page, max_gfn};
use hv_spec::hypercall::partition::{default_props, property_valid};
use hv_spec::hypercall::rep::{rep_needs_memory, rep_valid};
use hv_spec::hypercall::vp::cpuid_allowed_in;
use hv_spec::hypercall::{Call, Rep, StatsScope, explains, needs_memory, rep_explains, valid};
use hv_spec::prim::{Frame, Gfn, Perms};
use hv_spec::state::{CpuidKey, State};
use vstd::prelude::*;

use super::spec::{refused, rep_refused, stats_refused, status};
use crate::partition::spec::{abi_properties, map_refused, root_ram};
use crate::partition::{Error, Reason};
use crate::ports::MAX_GFN;

verus! {

/// The table's pool moves are hv-spec's.
pub(super) proof fn lemma_pool_moves(pre: State, post: State)
    requires
        crate::partition::spec::pool_moves(pre, post),
    ensures
        hv_spec::env::pool_moves(pre, post),
{
}

/// hv-spec's ABI fixes the partitions' properties as the table's calls take them.
pub(super) proof fn lemma_abi_properties()
    ensures
        abi_properties(),
{
    reveal(default_props);
    reveal(property_valid);
}

/// hv-spec's guest frames below `max_gfn` are the table's, below `MAX_GFN`.
pub(super) proof fn lemma_max_gfn()
    ensures
        max_gfn() == MAX_GFN as nat,
{
    hv_spec::abi::lemma_max_gfn();
    assert(MAX_GFN == 0x10_0000_0000) by (compute_only);
}

/// The ABI access bits `read | write | execute`, each 0 or its right's bit, grant the rights
/// whose bits are set.
pub(super) proof fn lemma_access(read: u64, write: u64, execute: u64)
    requires
        read == 0 || read == access::READ.0,
        write == 0 || write == access::WRITE.0,
        execute == 0 || execute == access::EXECUTE.0,
    ensures
        access::READ.0 != 0 && access::WRITE.0 != 0 && access::EXECUTE.0 != 0,
        perms(Access(read | write | execute)) == (Perms {
            read: read != 0,
            write: write != 0,
            execute: execute != 0,
        }),
{
    assert(access::READ.0 == 1 && access::WRITE.0 == 2 && access::EXECUTE.0 == 4) by (compute_only);
    assert({
        &&& ((read | write | execute) & 1 != 0) == (read != 0)
        &&& ((read | write | execute) & 2 != 0) == (write != 0)
        &&& ((read | write | execute) & 4 != 0) == (execute != 0)
    }) by (bit_vector)
        requires
            read == 0 || read == 1,
            write == 0 || write == 2,
            execute == 0 || execute == 4,
    ;
}

/// A partition call that the table refuses fails as hv-spec says, with the status of its
/// failure: an invalid call with the status of the precondition that the reason names, or a
/// valid one that needs hv memory.
pub(super) proof fn lemma_fails(s: State, call: Call, e: Error)
    requires
        match e {
            Error::Invalid(reason) => !valid(s, call) && refused(s, call, reason),
            Error::InsufficientMemory => valid(s, call) && needs_memory(call),
        },
    ensures
        simple_fails(s, call, status(e)),
{
    reveal(explains);
    if let (Call::CreateVp { vp: v, run_page }, Error::Invalid(reason)) = (call, e) {
        if reason == Reason::InUse && !(s.is_child(v.partition) && s.has_vp(v)) {
            let f = choose|f: Frame| #[trigger] run_page.contains(f) && in_use(s, f);
            assert(frame_unusable(s, f, code::OBJECT_IN_USE.0 as nat));
        }
        if reason == Reason::Access {
            let f = choose|f: Frame| #[trigger] run_page.contains(f) && !root_ram(s, f);
            assert(frame_unusable(s, f, code::ACCESS_DENIED.0 as nat));
        }
    }
    if let (Call::SetVpCpuid { vp: v, entries }, Error::Invalid(reason)) = (call, e) {
        let apic = s.partitions[v.partition].apic;
        if (reason is Cpuid || reason is CpuidXsave) && exists|key: CpuidKey| #[trigger]
            entries.contains_key(key) && !cpuid_allowed_in(apic, key, entries[key]) && (key.leaf
                == 0xd <==> reason is CpuidXsave) {
            let key = choose|key: CpuidKey| #[trigger]
                entries.contains_key(key) && !cpuid_allowed_in(apic, key, entries[key]) && (key.leaf
                    == 0xd <==> reason is CpuidXsave);
            assert(is(status(e).0 as nat, cpuid_status(key)));
        }
    }
}

/// A Stats call that the table refuses fails as hv-spec says, with the status of its failure. Its
/// cases stay out of `refused`, which the other calls' proofs unfold.
pub(super) proof fn lemma_stats_fails(s: State, scope: StatsScope, reason: Reason)
    requires
        !valid(s, Call::Stats { scope }),
        stats_refused(s, scope, reason),
    ensures
        simple_fails(s, Call::Stats { scope }, status(Error::Invalid(reason))),
{
    reveal(explains);
}

/// A rep that the table refuses fails as hv-spec says, with the status of its failure.
pub(super) proof fn lemma_rep_fails(s: State, r: Rep, e: Error)
    requires
        match e {
            Error::Invalid(reason) => !rep_valid(s, r) && rep_refused(s, r, reason),
            Error::InsufficientMemory => rep_valid(s, r) && rep_needs_memory(r),
        },
    ensures
        rep_fails(s, r, status(e)),
{
    reveal(rep_explains);
    lemma_max_gfn();
    if let (
        Rep::MapGpa { partition: p, gfn: g, frame: f, perms, large: true },
        Error::Invalid(reason),
    ) = (r, e) {
        if exists|h: Frame| in_page(f, h) && !#[trigger] root_ram(s, h) {
            let h = choose|h: Frame| in_page(f, h) && !#[trigger] root_ram(s, h);
            assert(frame_unusable(s, h, code::ACCESS_DENIED.0 as nat));
        }
        if exists|h: Frame|
            in_page(f, h) && #[trigger] s.frames.contains_key(h) && s.frames[h] is Shared {
            let h = choose|h: Frame|
                in_page(f, h) && #[trigger] s.frames.contains_key(h) && s.frames[h] is Shared;
            assert(frame_unusable(s, h, code::OBJECT_IN_USE.0 as nat));
        }
        if exists|x: Gfn| in_page(g, x) && #[trigger] s.aspace(p).contains_key(x) {
            let x = choose|x: Gfn| in_page(g, x) && #[trigger] s.aspace(p).contains_key(x);
            assert(s.aspace(p).contains_key(x) && in_page(g, x));
        }
        assert(map_refused(s, p, g, f, perms, true, reason));
    }
}

} // verus!
