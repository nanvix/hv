// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Decoding (docs/abi.md): the hypercall that the root makes with a VMCALL, from its registers
//! and the pages that hv copies in. A VMCALL that doesn't decode is `Malformed`, with the status
//! that says why, found in this order: the control word; the call code; the form and the rep
//! fields; the pages' alignment, overlap, and memory; and then the call's own input, which the
//! module of the call's class decodes.
//!
//! Inputs are read at the offsets of hv-abi's `repr(C)` layouts, which compile-time assertions in
//! those modules check against hv-abi.
use vstd::prelude::*;

use hv_abi_verus::hypercall::{CallCode, Status as AbiStatus};

use super::*;
use crate::hypercall::{Call, Hypercall};
use crate::state::*;

pub mod diag;
pub mod event;
pub mod memory;
pub mod partition;
pub mod policy;
pub mod vp;

verus! {

/// The little-endian `u16` at `s[off..off + 2]`.
pub open spec fn le_u16(s: Seq<u8>, off: int) -> u16 {
    (s[off] as u16) | ((s[off + 1] as u16) << 8)
}

/// The little-endian `u32` at `s[off..off + 4]`.
pub open spec fn le_u32(s: Seq<u8>, off: int) -> u32 {
    (le_u16(s, off) as u32) | ((le_u16(s, off + 2) as u32) << 16)
}

/// The little-endian `u64` at `s[off..off + 8]`.
pub open spec fn le_u64(s: Seq<u8>, off: int) -> u64 {
    (le_u32(s, off) as u64) | ((le_u32(s, off + 4) as u64) << 32)
}

/// The little-endian `u128` at `s[off..off + 16]`.
pub open spec fn le_u128(s: Seq<u8>, off: int) -> u128 {
    (le_u64(s, off) as u128) | ((le_u64(s, off + 8) as u128) << 64)
}

/// What a VMCALL's decoding reads.
pub struct Inputs {
    pub rcx: nat,
    pub rdx: nat,
    pub r8: nat,
    /// The input page, as hv copied it in: 4096 bytes.
    pub page: Seq<u8>,
    /// For `SET_VP_STATE`, the state, from the pages that its input lists.
    pub state: Seq<u8>,
    /// For `DISPATCH_VP` and the calls on a VP's registers and state, the VP's control page, as hv
    /// copied it in, if the VP exists.
    pub control: Seq<u8>,
    /// The same VP's register page.
    pub registers: Seq<u8>,
    /// For `TRANSLATE_GVA`, the child's memory as the walk read it: the value of each 8-byte word
    /// that it read, by guest-physical address. The model doesn't track memory contents, so, like
    /// the pages above, this is an input; the walk's result is a function of it (`translate`).
    pub guest: Map<nat, nat>,
    /// For the calls on a VP's `APIC` state, the host's TSC as hv read it, which the timer's clock
    /// follows (`apic::timer_clock`). The model leaves out the host's TSC, so it may be any value.
    pub tsc: u64,
}

/// The shape of a call's encoding.
pub enum Form {
    /// The input is in the input page, and the output, if `output`, in the output page.
    Simple { output: bool },
    /// In registers: the inputs in RDX and R8, and DispatchVp's outcome in RDX.
    Fast,
    /// Up to `max` reps. The input page holds a header of `header` bytes and then, if `element`,
    /// 8 bytes per rep; the output page, if `output`, holds 8 bytes per rep.
    Rep { max: nat, header: nat, element: bool, output: bool },
}

/// The value of call code `c`.
pub open spec fn value(c: CallCode) -> nat {
    c.0 as nat
}

/// The form of the call with code `code`, or `None` if no call has that code. A code's high byte
/// is its class.
pub open spec fn form(code: nat) -> Option<Form> {
    let class = code / 0x100;
    if class == 0 {
        partition::form(code)
    } else if class == 1 {
        memory::form(code)
    } else if class == 2 {
        vp::form(code)
    } else if class == 3 {
        event::form(code)
    } else if class == 4 {
        policy::form(code)
    } else if class == 5 {
        diag::form(code)
    } else {
        None
    }
}

/// The call writes an output page.
pub open spec fn has_output(f: Form) -> bool {
    match f {
        Form::Simple { output } => output,
        Form::Fast => false,
        Form::Rep { output, .. } => output,
    }
}

/// The reps completed that a VMCALL reports when it doesn't decode: the rep start index of a rep
/// call, and zero otherwise.
pub open spec fn reported_start(rcx: nat) -> nat {
    match form(code(rcx)) {
        Some(Form::Rep { .. }) => rep_start(rcx),
        _ => 0,
    }
}

/// The VMCALL with control word `rcx` doesn't decode, with status `st`.
pub open spec fn malformed(rcx: nat, st: AbiStatus) -> Hypercall {
    Hypercall::Malformed { start: reported_start(rcx), code: st.0 as nat }
}

/// Frame `f` is RAM that the root reaches: its own, or shared with a child.
pub open spec fn root_ram(s: State, f: Frame) -> bool {
    s.frames.contains_key(f) && (s.frames[f] is Root || s.frames[f] is Shared)
}

/// The status of a VMCALL that fails before its call's own checks, if it does.
pub open spec fn generic_failure(s: State, i: Inputs) -> Option<AbiStatus> {
    let rcx = i.rcx;
    if !control_wf(rcx) {
        Some(status::INVALID_HYPERCALL_INPUT)
    } else {
        match form(code(rcx)) {
            None => Some(status::INVALID_HYPERCALL_CODE),
            Some(f) => {
                let reps_ok = match f {
                    Form::Rep { max, .. } => rep_start(rcx) < rep_count(rcx) <= max,
                    _ => rep_count(rcx) == 0 && rep_start(rcx) == 0,
                };
                let output = has_output(f);
                if fast(rcx) != (f is Fast) || !reps_ok {
                    Some(status::INVALID_HYPERCALL_INPUT)
                } else if f is Fast {
                    None
                } else if i.rdx % 4096 != 0 || (output && i.r8 % 4096 != 0) {
                    Some(status::INVALID_ALIGNMENT)
                } else if output && i.rdx == i.r8 {
                    Some(status::INVALID_PARAMETER)
                } else if !root_ram(s, i.rdx / 4096) || (output && !root_ram(s, i.r8 / 4096)) {
                    Some(status::ACCESS_DENIED)
                } else {
                    None
                }
            },
        }
    }
}

/// `call` as a simple call.
pub open spec fn simple(call: Call) -> Hypercall {
    Hypercall::Simple { call }
}

/// The call doesn't decode because a field of its input is invalid.
pub open spec fn invalid(i: Inputs) -> Hypercall {
    malformed(i.rcx, status::INVALID_PARAMETER)
}

/// The VP that an input header names, with its partition at offset 0 and its VP index at 8.
pub open spec fn header_vp(p: Seq<u8>) -> VpRef {
    VpRef { partition: le_u64(p, 0) as nat, index: le_u32(p, 8) as nat }
}

/// The hypercall that the root's VMCALL with inputs `i` makes in state `s`.
pub open spec fn decode(s: State, i: Inputs) -> Hypercall {
    match generic_failure(s, i) {
        Some(st) => malformed(i.rcx, st),
        None => {
            let class = code(i.rcx) / 0x100;
            if class == 0 {
                partition::decode(s.platform, i)
            } else if class == 1 {
                memory::decode(i)
            } else if class == 2 {
                vp::decode(s, i)
            } else if class == 3 {
                event::decode(s, i)
            } else if class == 4 {
                policy::decode(i)
            } else {
                diag::decode(i)
            }
        },
    }
}

} // verus!
