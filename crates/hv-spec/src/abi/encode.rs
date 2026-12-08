// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Encoding (docs/abi.md): the bytes that hv writes for a successful call's outputs, in the layouts
//! of hv-abi's output types. A simple call writes its output page, and `GET_VP_STATE` the pages
//! that its input lists too. A withdrawing or querying rep writes its 8-byte element of its call's
//! output page. Of the failed calls, only a `GET_VP_STATE` whose pages are too small writes an
//! output: the state's size. The outputs that the model leaves open (`LogRead`'s and `Stats`') are
//! as their handlers produce them.
use vstd::prelude::*;

use hv_abi_verus::memory::access;
use hv_abi_verus::vp::call_code::GET_VP_STATE;
use hv_abi_verus::vp::state_type;

use super::decode::vp::{apic_state_size, xsave_size};
use super::decode::{Inputs, header_vp, le_u32, value};
use super::*;
use crate::hypercall::vp::tsc_register;
use crate::hypercall::{Call, Output};
use crate::state::State;

pub mod proofs;

verus! {

/// The `n` little-endian bytes of `v`, modulo 2^(8n).
pub open spec fn le_bytes(v: nat, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        seq![(v % 256) as u8] + le_bytes(v / 256, (n - 1) as nat)
    }
}

/// The 16-byte value of register `id` in `regs`: its reset value if `regs` doesn't hold it, as for a
/// register that a VP hasn't set since `CreateVp` (`reg_value`). The internal activity state reads
/// as zero in v0, its reset value. The TSC reads modulo 2^64, zero-extended as the 64-bit counter
/// that it is: the model lets `GetVpState` return any TSC (`hypercall::output`).
pub open spec fn reg_bytes(regs: Regs, id: RegId) -> Seq<u8> {
    let v = reg_value(regs, id);
    le_bytes(
        if id == tsc_register() {
            (v % (U64_RANGE as int)) as nat
        } else {
            v as nat
        },
        16,
    )
}

/// The values of the first `n` register names in `GET_VP_REGISTERS`'s input page `p`, in order.
pub open spec fn register_values(p: Seq<u8>, regs: Regs, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        register_values(p, regs, (n - 1) as nat) + reg_bytes(
            regs,
            le_u32(p, 16 + 4 * (n - 1)) as nat,
        )
    }
}

/// `GET_SUPPORTED_CPUID`'s results, 16 bytes each: EAX, EBX, ECX, and EDX.
pub open spec fn cpuid_results(results: Seq<(nat, nat, nat, nat)>) -> Seq<u8>
    decreases results.len(),
{
    if results.len() == 0 {
        Seq::empty()
    } else {
        let r = results.last();
        cpuid_results(results.drop_last()) + le_bytes(r.0, 4) + le_bytes(r.1, 4) + le_bytes(r.2, 4)
            + le_bytes(r.3, 4)
    }
}

/// The XSAVE state, in the compacted format, that holds the components `regs` of VP `v`: what
/// `GET_VP_STATE` writes into the pages that its input lists, the inverse of
/// `decode::vp::xsave_regs` (`abi::xsave`).
#[verifier::opaque]
pub open spec fn xsave_state(v: Vp, regs: Regs) -> Seq<u8> {
    super::xsave::area(super::xsave::features(v.cpuid), regs)
}

/// The bytes of dwords `s`, each little-endian, in order.
pub open spec fn dwords(s: Seq<u32>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        dwords(s.drop_last()) + le_bytes(s.last() as nat, 4)
    }
}

/// The size of the state of kind `kind` of VP `v`, which `GET_VP_STATE` reports: the `APIC`
/// state's 176 bytes, or the XSAVE state's (`decode::vp::xsave_size`).
pub open spec fn state_size(v: Vp, kind: u32) -> nat {
    if kind == state_type::APIC.0 {
        apic_state_size()
    } else {
        xsave_size(v)
    }
}

/// The bytes that the successful simple call `call`, decoded from inputs `i` in state `s`, writes
/// at the start of its output page for output `out`. Calls without an output page write none:
/// `SET_VP_STATE`'s output, the TSC offset that it sets, stays in hv. A property's value is
/// written modulo 2^64, as two's complement: a TSC write can leave the TSC offset negative
/// (`hypercall::vp::set_state`).
pub open spec fn output_page(s: State, i: Inputs, call: Call, out: Output) -> Seq<u8> {
    match (call, out) {
        (Call::CreatePartition { .. }, Output::Partition { id }) => le_bytes(id, 8),
        (Call::GetProperty { .. }, Output::Value { value }) => le_bytes(
            (value % (U64_RANGE as int)) as nat,
            8,
        ),
        (Call::GetVpState { vp, .. }, Output::State { regs }) => if code(i.rcx) == value(
            GET_VP_STATE,
        ) {
            le_bytes(state_size(s.vp(vp), le_u32(i.page, 12)), 8)
        } else {
            register_values(i.page, regs, le_u32(i.page, 12) as nat)
        },
        (Call::GetSupportedCpuid { .. }, Output::Cpuid { results }) => cpuid_results(results),
        (Call::TranslateGva { .. }, Output::Translation { result, page }) => le_bytes(result, 4)
            + le_bytes(0, 4) + le_bytes(page, 8),
        (Call::AssertVirtualInterrupt { partition, .. }, Output::Interrupts { took }) => wake_set(
            crate::hypercall::interrupt::woken(s.partitions[partition], took),
        ),
        _ => Seq::empty(),
    }
}

/// The 32 bytes of the wake set that names VPs `vps` (hv-abi's `vp::WakeSet`): bit `i % 8` of byte
/// `i / 8` stands for VP `i`, as the bits of eight little-endian words do.
pub open spec fn wake_set(vps: Set<VpIndex>) -> Seq<u8> {
    let flags = Seq::new(256, |i: int| vps.contains(i as nat));
    dwords(Seq::new(8, |n: int| super::apic::word(flags, n as nat, 32)))
}

/// The bytes that the VMCALL with inputs `i` writes at the start of its output page when decoding
/// it in `s` finds that it fails with ABI status `failure` (`Hypercall::Malformed`): the state's
/// size for a `GET_VP_STATE` whose pages are too small (`INSUFFICIENT_BUFFER`), which decoding
/// reports only for an idle VP of a child, so that a VMM can ask for the size with no pages; and
/// nothing for every other failure.
pub open spec fn failure_output_page(s: State, i: Inputs, failure: nat) -> Seq<u8> {
    if code(i.rcx) == value(GET_VP_STATE) && failure == status::INSUFFICIENT_BUFFER.0 as nat {
        le_bytes(state_size(s.vp(header_vp(i.page)), le_u32(i.page, 12)), 8)
    } else {
        Seq::empty()
    }
}

/// The bytes that `GET_VP_STATE`, decoded from inputs `i`, writes into the pages that its input
/// lists, from the start of the first, for output `out`: the XSAVE state, or the `APIC` state of
/// the VP as the call found it (`abi::apic::state::state_of`). `GET_VP_REGISTERS` decodes to the
/// same call, but it lists no pages and writes none.
pub open spec fn state_pages(s: State, i: Inputs, call: Call, out: Output) -> Seq<u8> {
    match call {
        Call::GetVpState { vp, ids: _, dirty: _ } => match out {
            Output::State { regs } => if code(i.rcx) != value(GET_VP_STATE) {
                Seq::empty()
            } else if le_u32(i.page, 12) == state_type::APIC.0 {
                dwords(super::apic::state::state_of(s.vp(vp)))
            } else {
                xsave_state(s.vp(vp), regs)
            },
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// The rights of `perms`, as `Access` encodes them.
pub open spec fn access_bits(perms: Perms) -> nat {
    (if perms.read {
        access::READ.0 as nat
    } else {
        0
    }) + (if perms.write {
        access::WRITE.0 as nat
    } else {
        0
    }) + (if perms.execute {
        access::EXECUTE.0 as nat
    } else {
        0
    })
}

/// The bytes that a rep with output `out` writes into its call's output page, at 8 times its
/// index: a withdrawn frame's page number, or a query's `GpaMapping`, which is zero for an unmapped
/// page, else the frame's address and the rights, both in 8 bytes. The other reps (deposit, map,
/// unmap, and protect) have no output page, and write nothing.
pub open spec fn rep_element(out: Output) -> Seq<u8> {
    match out {
        Output::Frame { frame } => le_bytes(frame, 8),
        Output::Mapping { mapping } => le_bytes(
            match mapping {
                Some(m) => m.frame * 4096 + access_bits(m.perms),
                None => 0,
            },
            8,
        ),
        _ => Seq::empty(),
    }
}

} // verus!
