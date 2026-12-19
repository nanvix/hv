// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition calls (class 0): CreatePartition and the property calls take an input page, and
//! DeletePartition and FinalizePartition take the partition in RDX.

use vstd::prelude::*;

use hv_abi_verus::hypercall::{Status, status};
use hv_abi_verus::partition::call_code;
#[cfg(verus_only)]
use hv_abi_verus::partition::create_partition_input::{FLAG_APIC, FLAGS_RESERVED};
#[cfg(verus_only)]
use hv_spec::abi::decode::{
    Inputs,
    partition::{decode, form},
};
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::invariant::inv;
use hv_spec::state::State;

use crate::control;
use crate::handler::PartitionCalls;
use crate::page::{self, Page};

verus! {

/// Runs the partition call of control word `rcx`, with RDX `rdx` and the input page `input`, and
/// writes its output to the start of `output`. Returns its status, the length of its output, the
/// state after it, and its output. Each kind of call runs in a function of its own, so that each
/// proof sees only its own calls' contracts: hv-spec's effects and outputs of the others stay
/// out of it.
pub fn run<H: PartitionCalls>(
    h: &mut H,
    pre: Ghost<State>,
    rcx: u64,
    rdx: u64,
    input: &Page,
    output: &mut Page,
) -> (r: (Status, usize, Ghost<State>, Ghost<Output>))
    requires
        old(h).refines(pre@),
        inv(pre@),
        form(hv_spec::abi::code(rcx as nat)) is Some,
    ensures
        final(h).refines(r.2@),
        final(h).kept(old(h)),
        forall|i: Inputs|
            i.rcx == rcx && i.rdx == rdx && i.page == input@ ==> {
                &&& crate::call::spec::simple_ran(
                    pre@,
                    r.2@,
                    #[trigger] decode(pre@.platform, i),
                    r.0,
                    r.3@,
                )
                &&& crate::call::spec::simple_wrote(
                    pre@,
                    i,
                    decode(pre@.platform, i),
                    r.0,
                    r.3@,
                    final(output)@,
                    r.1 as nat,
                )
            },
        r.1 == 0 || r.1 == 8,
{
    let code = control::code(rcx);
    if code == call_code::CREATE_PARTITION.0 {
        create(h, pre, Ghost(rcx), Ghost(rdx), input, output)
    } else if code == call_code::DELETE_PARTITION.0 || code == call_code::FINALIZE_PARTITION.0 {
        lifecycle(h, pre, Ghost(rcx), code, rdx, Ghost(input@), Ghost(output@))
    } else {
        property(h, pre, Ghost(rcx), code, Ghost(rdx), input, output)
    }
}

/// Runs CreatePartition with hv's copy of the input page `input`, and writes the new child's ID to
/// the start of `output`. Returns as [`run`] does.
fn create<H: PartitionCalls>(
    h: &mut H,
    pre: Ghost<State>,
    Ghost(rcx): Ghost<u64>,
    Ghost(rdx): Ghost<u64>,
    input: &Page,
    output: &mut Page,
) -> (r: (Status, usize, Ghost<State>, Ghost<Output>))
    requires
        old(h).refines(pre@),
        inv(pre@),
        hv_spec::abi::code(rcx as nat) == call_code::CREATE_PARTITION.0,
    ensures
        final(h).refines(r.2@),
        final(h).kept(old(h)),
        forall|i: Inputs|
            i.rcx == rcx && i.rdx == rdx && i.page == input@ ==> {
                &&& crate::call::spec::simple_ran(
                    pre@,
                    r.2@,
                    #[trigger] decode(pre@.platform, i),
                    r.0,
                    r.3@,
                )
                &&& crate::call::spec::simple_wrote(
                    pre@,
                    i,
                    decode(pre@.platform, i),
                    r.0,
                    r.3@,
                    final(output)@,
                    r.1 as nat,
                )
            },
        r.1 == 0 || r.1 == 8,
{
    proof {
        h.lemma_kept_refl();
    }
    let none = Ghost(Output::None);
    let flags = page::read_u64(input, 0);
    if flags != 0 {
        proof {
            // hv runs no stage B partition yet, so stage B's flag is a reserved one too.
            h.lemma_stage_a(pre@);
            assert(FLAG_APIC == 1 && FLAGS_RESERVED == !1u64) by (compute_only);
            assert(flags & !1u64 != 0 || flags & 1 != 0) by (bit_vector)
                requires
                    flags != 0,
            ;
        }
        return (status::INVALID_PARAMETER, 0, pre, none);
    }
    proof {
        assert(FLAG_APIC == 1 && FLAGS_RESERVED == !1u64) by (compute_only);
        assert(flags & !1u64 == 0 && flags & 1 == 0) by (bit_vector)
            requires
                flags == 0,
        ;
    }
    let (r, post) = h.create_partition(pre);
    match r {
        Ok(id) => {
            page::write_u64(output, 0, id);
            proof {
                crate::page::proofs::lemma_le_bytes(id);
                assert(output@.take(8) =~= crate::page::spec::le_bytes(id));
            }
            (status::SUCCESS, 8, post, Ghost(Output::Partition { id: id as nat }))
        },
        Err(s) => (s, 0, post, none),
    }
}

/// Runs DeletePartition or FinalizePartition, by call code `code`, on the child in RDX `rdx`.
/// Neither reads the input page `input` or writes to the output buffer `output`. Returns as
/// [`run`] does.
fn lifecycle<H: PartitionCalls>(
    h: &mut H,
    pre: Ghost<State>,
    Ghost(rcx): Ghost<u64>,
    code: u16,
    rdx: u64,
    Ghost(input): Ghost<Seq<u8>>,
    Ghost(output): Ghost<Seq<u8>>,
) -> (r: (Status, usize, Ghost<State>, Ghost<Output>))
    requires
        old(h).refines(pre@),
        inv(pre@),
        code as nat == hv_spec::abi::code(rcx as nat),
        code == call_code::DELETE_PARTITION.0 || code == call_code::FINALIZE_PARTITION.0,
    ensures
        final(h).refines(r.2@),
        final(h).kept(old(h)),
        forall|i: Inputs|
            i.rcx == rcx && i.rdx == rdx && i.page == input ==> {
                &&& crate::call::spec::simple_ran(
                    pre@,
                    r.2@,
                    #[trigger] decode(pre@.platform, i),
                    r.0,
                    r.3@,
                )
                &&& crate::call::spec::simple_wrote(
                    pre@,
                    i,
                    decode(pre@.platform, i),
                    r.0,
                    r.3@,
                    output,
                    r.1 as nat,
                )
            },
        r.1 == 0,
{
    let none = Ghost(Output::None);
    if code == call_code::DELETE_PARTITION.0 {
        let (r, post) = h.delete_partition(pre, rdx);
        (status_of(r), 0, post, none)
    } else {
        let (r, post) = h.finalize_partition(pre, rdx);
        (status_of(r), 0, post, none)
    }
}

/// Runs GetPartitionProperty or SetPartitionProperty, by call code `code`, with hv's copy of the
/// input page `input`, and writes the value that GetPartitionProperty reads to the start of
/// `output`. Returns as [`run`] does.
fn property<H: PartitionCalls>(
    h: &mut H,
    pre: Ghost<State>,
    Ghost(rcx): Ghost<u64>,
    code: u16,
    Ghost(rdx): Ghost<u64>,
    input: &Page,
    output: &mut Page,
) -> (r: (Status, usize, Ghost<State>, Ghost<Output>))
    requires
        old(h).refines(pre@),
        inv(pre@),
        code as nat == hv_spec::abi::code(rcx as nat),
        code == call_code::GET_PARTITION_PROPERTY.0 || code == call_code::SET_PARTITION_PROPERTY.0,
    ensures
        final(h).refines(r.2@),
        final(h).kept(old(h)),
        forall|i: Inputs|
            i.rcx == rcx && i.rdx == rdx && i.page == input@ ==> {
                &&& crate::call::spec::simple_ran(
                    pre@,
                    r.2@,
                    #[trigger] decode(pre@.platform, i),
                    r.0,
                    r.3@,
                )
                &&& crate::call::spec::simple_wrote(
                    pre@,
                    i,
                    decode(pre@.platform, i),
                    r.0,
                    r.3@,
                    final(output)@,
                    r.1 as nat,
                )
            },
        r.1 == 0 || r.1 == 8,
{
    proof {
        h.lemma_kept_refl();
    }
    let none = Ghost(Output::None);
    if page::read_u32(input, 12) != 0 {
        (status::INVALID_PARAMETER, 0, pre, none)
    } else if code == call_code::GET_PARTITION_PROPERTY.0 {
        match h.get_property(pre, page::read_u64(input, 0), page::read_u32(input, 8)) {
            Ok(value) => {
                page::write_u64(output, 0, value);
                proof {
                    crate::page::proofs::lemma_le_bytes(value);
                    assert(output@.take(8) =~= crate::page::spec::le_bytes(value));
                }
                (status::SUCCESS, 8, pre, Ghost(Output::Value { value: value as int }))
            },
            Err(s) => (s, 0, pre, none),
        }
    } else {
        let (partition, property) = (page::read_u64(input, 0), page::read_u32(input, 8));
        let (r, post) = h.set_property(pre, partition, property, page::read_u64(input, 16));
        (status_of(r), 0, post, none)
    }
}

/// The status of a call without an output.
fn status_of(r: Result<(), Status>) -> (s: Status)
    ensures
        r is Ok ==> s == status::SUCCESS,
        r matches Err(e) ==> s == e,
{
    match r {
        Ok(()) => status::SUCCESS,
        Err(e) => e,
    }
}

} // verus!
