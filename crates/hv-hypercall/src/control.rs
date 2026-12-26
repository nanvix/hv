// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The control word in RCX, and the checks that a VMCALL's registers pass before hv reads its
//! input page (docs/abi.md, "Calling convention"): the control word names a call and has that
//! call's form, and the call's pages are page aligned and distinct.

use vstd::prelude::*;

use hv_abi_verus::hypercall::{PAGE_SIZE, Status, control, status};
use hv_abi_verus::memory;
#[cfg(verus_only)]
use hv_spec::abi::{
    self,
    decode::{Inputs, generic_failure, has_output, reported_start, root_ram},
};
#[cfg(verus_only)]
use hv_spec::state::State;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The bits of an address below its page.
const PAGE_OFFSET: u64 = PAGE_SIZE as u64 - 1;

/// How a call passes its inputs and outputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// In pages: an input page, and an output page if `output`.
    Simple { output: bool },
    /// In registers: the inputs in RDX and R8, and DispatchVp's outcome in RDX.
    Fast,
    /// A rep call of at most `max` reps. Its input page holds a `header`-byte header and then,
    /// if `element`, one 8-byte element per rep; its output page, if `output`, one 8-byte
    /// element per rep.
    Rep { max: u16, header: u16, element: bool, output: bool },
}

/// A VMCALL's control word, once the checks have passed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Decoded {
    pub code: u16,
    pub form: Form,
    /// A rep call's rep count; zero for the other calls.
    pub count: u16,
    /// The rep that a rep call starts from, below the count; zero for the other calls.
    pub start: u16,
}

/// A VMCALL that fails the checks: its status, and the reps completed that it reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed {
    pub status: Status,
    pub reps: u16,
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
        // Translation and events: translate a GVA, assert an interrupt, assert a virtual interrupt.
        0x0301 => Some(with_output),
        0x0302 => Some(simple),
        0x0303 => Some(with_output),
        // Policy: get the supported CPUID, set a VP's CPUID, set the MSR policy, set the hypercall
        // policy.
        0x0401 => Some(with_output),
        0x0402 | 0x0403 => Some(simple),
        0x0404 => Some(simple),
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

/// Checks control word `rcx` and, for a call that passes its inputs and outputs in pages, the
/// GPAs of its input page `rdx` and its output page `r8`: hv-spec's generic checks before the
/// frame check, which needs the frame table. A call without an output page ignores `r8`, as a
/// fast call with one input ignores it.
pub fn decode(rcx: u64, rdx: u64, r8: u64) -> (r: Result<Decoded, Malformed>)
    ensures
        forall|s: State, i: Inputs|
            i.rcx == rcx && i.rdx == rdx && i.r8 == r8 ==> match r {
                Err(m) => #[trigger] generic_failure(s, i) == Some(m.status) && m.reps
                    == reported_start(rcx as nat),
                Ok(d) => generic_failure(s, i) == if d.form is Fast {
                    None
                } else if !root_ram(s, rdx as nat / 4096) || (has_output(d.form@) && !root_ram(
                    s,
                    r8 as nat / 4096,
                )) {
                    Some(status::ACCESS_DENIED)
                } else {
                    None
                },
            },
        r matches Ok(d) ==> {
            &&& abi::control_wf(rcx as nat)
            &&& abi::decode::form(abi::code(rcx as nat)) == Some(d.form@)
            &&& d.code as nat == abi::code(rcx as nat)
            &&& d.count as nat == abi::rep_count(rcx as nat)
            &&& d.start as nat == abi::rep_start(rcx as nat)
            &&& d.count <= control::MAX_REPS
            &&& !(d.form is Rep) ==> d.count == 0 && d.start == 0
            &&& d.form matches Form::Rep { max, .. } ==> d.start < d.count <= max
        },
        r matches Err(m) ==> {
            &&& m.reps <= control::MAX_REPS
            &&& m.status.0 != status::SUCCESS.0
            &&& m.status.0 != status::INSUFFICIENT_MEMORY.0
            &&& m.status.0 != status::INSUFFICIENT_BUFFER.0
        },
{
    proof {
        proofs::lemma_fields(rcx);
        proofs::lemma_aligned(rdx);
        proofs::lemma_aligned(r8);
    }
    let code = code(rcx);
    let fast = rcx & control::FAST != 0;
    let count = ((rcx >> control::REP_COUNT_SHIFT) & control::MAX_REPS as u64) as u16;
    let start = ((rcx >> control::REP_START_SHIFT) & control::MAX_REPS as u64) as u16;
    let form = form(code);
    let reps = match form {
        Some(Form::Rep { .. }) => start,
        _ => 0,
    };
    let input = Malformed { status: status::INVALID_HYPERCALL_INPUT, reps };
    if rcx & control::RESERVED != 0 {
        return Err(input);
    }
    let form = match form {
        Some(form) => form,
        None => return Err(Malformed { status: status::INVALID_HYPERCALL_CODE, reps }),
    };
    let output = match form {
        Form::Simple { output } => {
            if fast || count != 0 || start != 0 {
                return Err(input);
            }
            output
        },
        Form::Fast => {
            if !fast || count != 0 || start != 0 {
                return Err(input);
            }
            return Ok(Decoded { code, form, count, start });
        },
        Form::Rep { max, output, .. } => {
            if fast || count > max || start >= count {
                return Err(input);
            }
            output
        },
    };
    if rdx & PAGE_OFFSET != 0 || output && r8 & PAGE_OFFSET != 0 {
        return Err(Malformed { status: status::INVALID_ALIGNMENT, reps });
    }
    if output && rdx == r8 {
        return Err(Malformed { status: status::INVALID_PARAMETER, reps });
    }
    Ok(Decoded { code, form, count, start })
}

} // verus!
