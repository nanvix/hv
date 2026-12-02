// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The control word in RCX (docs/abi.md, "Calling convention"): its fields, and the call table,
//! which gives the form of each call.

use vstd::prelude::*;

use hv_abi_verus::hypercall::control;
use hv_abi_verus::memory;
#[cfg(verus_only)]
use hv_spec::abi;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// How a call passes its inputs and outputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// In pages: an input page, and an output page if `output`.
    Simple { output: bool },
    /// In registers: RDX and R8 in, RDX and R8 out.
    Fast,
    /// A rep call of at most `max` reps. Its input page holds a `header`-byte header and then,
    /// if `element`, one 8-byte element per rep; its output page, if `output`, one 8-byte
    /// element per rep.
    Rep { max: u16, header: u16, element: bool, output: bool },
}

/// The form of the call with code `code`, or `None` if no call has that code. The codes are
/// hv-abi's call codes (docs/abi.md, "Calls"), which the tests check one by one.
pub fn form(code: u16) -> (f: Option<Form>)
    ensures
        spec::form(f) == abi::decode::form(code as nat),
{
    let simple = Form::Simple { output: false };
    let with_output = Form::Simple { output: true };
    match code {
        // Partitions: create, delete, get property, set property, finalize.
        0x0001 => Some(with_output),
        0x0002 => Some(Form::Fast),
        0x0003 => Some(with_output),
        0x0004 => Some(simple),
        0x0005 => Some(Form::Fast),
        // Memory: deposit, withdraw, map, unmap, protect, query.
        0x0101 => Some(
            Form::Rep { max: memory::DEPOSIT_MAX_REPS, header: 8, element: true, output: false },
        ),
        0x0102 => Some(
            Form::Rep { max: memory::WITHDRAW_MAX_REPS, header: 8, element: false, output: true },
        ),
        0x0103 => Some(
            Form::Rep { max: memory::MAP_GPA_MAX_REPS, header: 24, element: true, output: false },
        ),
        0x0104 | 0x0105 => Some(
            Form::Rep { max: control::MAX_REPS, header: 24, element: false, output: false },
        ),
        0x0106 => Some(
            Form::Rep { max: memory::QUERY_GPA_MAX_REPS, header: 24, element: false, output: true },
        ),
        // VPs: create, delete, dispatch, get registers, set registers, get state, set state.
        0x0201 => Some(simple),
        0x0202 | 0x0203 => Some(Form::Fast),
        0x0204 => Some(with_output),
        0x0205 => Some(simple),
        0x0206 => Some(with_output),
        0x0207 => Some(simple),
        // Translation and events: translate a GVA, assert an interrupt.
        0x0301 => Some(with_output),
        0x0302 => Some(simple),
        // Policy: get the supported CPUID, set a VP's CPUID, set the MSR policy.
        0x0401 => Some(with_output),
        0x0402 | 0x0403 => Some(simple),
        // Diagnostics: read the log, read the counters.
        0x0501 | 0x0502 => Some(with_output),
        _ => None,
    }
}

/// The call code in control word `rcx`.
pub fn code(rcx: u64) -> (code: u16)
    ensures
        code as nat == abi::code(rcx as nat),
{
    proof {
        proofs::lemma_fields(rcx);
    }
    (rcx & control::CODE) as u16
}

/// Well-formed control word `rcx` with rep start index `start`: how a rep call continues.
pub fn with_start(rcx: u64, start: u16) -> (next: u64)
    requires
        abi::control_wf(rcx as nat),
        start <= control::MAX_REPS,
    ensures
        next as nat == abi::control_word(
            abi::code(rcx as nat),
            abi::fast(rcx as nat),
            abi::rep_count(rcx as nat),
            start as nat,
        ),
{
    proof {
        proofs::lemma_with_start(rcx, start);
    }
    (rcx & 0xffff_ffff_ffff) | ((start as u64) << 48u64)
}

} // verus!
