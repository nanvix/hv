// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's TLFS hypercalls that hv handles itself (docs/abi.md, "Enlightenment fast paths"):
//! how a child's VMCALL passes its control word and input, in the TLFS's 64-bit form, or in its
//! 32-bit form outside 64-bit mode, how hv decodes the remote flushes (`call`), and how it returns
//! from a call (`returned`). hv takes the calls as OpenVMM's hypercall dispatcher,
//! `hv1_hypercall`, does, so a call agrees whether hv handles it or forwards it to the VMM. The
//! input's words are read at the offsets of hv-abi's `tlfs` layouts, which the assertions at the
//! end check.
use vstd::prelude::*;

use hv_abi_verus::policy::tlfs_call_code::*;
use hv_abi_verus::tlfs::{self, flush_flags};

use super::decode::le_u64;
use super::decode::vp::xmm;
use super::*;
use crate::exit::flush::ChildCall;

verus! {

/// The 64-bit value that the TLFS's 32-bit form passes in registers `high`:`low` of `regs`: the
/// low 32 bits of `high`, then those of `low`.
pub open spec fn pair(regs: Regs, high: RegisterName, low: RegisterName) -> nat {
    field(reg_value(regs, reg(high)) as nat, 0, 0x1_0000_0000) * 0x1_0000_0000 + field(
        reg_value(regs, reg(low)) as nat,
        0,
        0x1_0000_0000,
    )
}

/// The control word of a child's VMCALL from a VP with registers `regs`: RCX in the 64-bit form,
/// and EDX:EAX in the 32-bit form.
pub open spec fn control(regs: Regs) -> nat {
    if long_mode(regs) {
        field(reg_value(regs, reg(register_name::RCX)) as nat, 0, U64_RANGE)
    } else {
        pair(regs, register_name::RDX, register_name::RAX)
    }
}

/// The TLFS call code of a child's VMCALL from a VP with registers `regs`: bits 15:0 of its
/// control word.
pub open spec fn call_code(regs: Regs) -> nat {
    code(control(regs))
}

/// The guest-physical address of the input page of a child's VMCALL from a VP with registers
/// `regs`: RDX in the 64-bit form, and EBX:ECX in the 32-bit form.
pub open spec fn input_gpa(regs: Regs) -> nat {
    if long_mode(regs) {
        field(reg_value(regs, reg(register_name::RDX)) as nat, 0, U64_RANGE)
    } else {
        pair(regs, register_name::RBX, register_name::RCX)
    }
}

/// The variable header size of control word `w`, in 8-byte words.
pub open spec fn variable_header(w: nat) -> nat {
    field(w, tlfs::VARIABLE_HEADER_SHIFT as nat, tlfs::MAX_VARIABLE_HEADER as nat + 1)
}

/// The 8-byte words of input that a fast call from a VP with registers `regs` can pass: two per
/// register pair.
pub open spec fn fast_words(regs: Regs) -> nat {
    if long_mode(regs) {
        2 * tlfs::FAST_PAIRS as nat
    } else {
        2 * tlfs::FAST_PAIRS_32 as nat
    }
}

/// Word `k` of the input of a fast call from a VP with registers `regs`: RDX, R8, and then XMM0 to
/// XMM5, low half first, in the 64-bit form; EBX:ECX and EDI:ESI in the 32-bit form.
pub open spec fn fast_word(regs: Regs, k: nat) -> nat {
    if long_mode(regs) {
        if k == 0 {
            field(reg_value(regs, reg(register_name::RDX)) as nat, 0, U64_RANGE)
        } else if k == 1 {
            field(reg_value(regs, reg(register_name::R8)) as nat, 0, U64_RANGE)
        } else {
            let x = reg_value(regs, xmm(((k - 2) / 2) as nat)) as nat;
            field(x, 64 * ((k - 2) % 2) as nat, U64_RANGE)
        }
    } else if k == 0 {
        pair(regs, register_name::RBX, register_name::RCX)
    } else {
        pair(regs, register_name::RDI, register_name::RSI)
    }
}

/// Word `k` of the input of a child's call from a VP with registers `regs`: in its registers if
/// the call is fast, and else in `p`, the input that hv read from the input page.
pub open spec fn word(regs: Regs, p: Seq<u8>, k: nat) -> u64 {
    if fast(control(regs)) {
        fast_word(regs, k) as u64
    } else {
        le_u64(p, (8 * k) as int)
    }
}

/// Call code `c` is a remote flush's (fast path 1).
pub open spec fn flush_code(c: nat) -> bool {
    ||| c == FLUSH_VIRTUAL_ADDRESS_SPACE as nat
    ||| c == FLUSH_VIRTUAL_ADDRESS_LIST as nat
    ||| c == FLUSH_VIRTUAL_ADDRESS_SPACE_EX as nat
    ||| c == FLUSH_VIRTUAL_ADDRESS_LIST_EX as nat
}

/// Flush `c` is a list form: a rep call, whose reps are guest-virtual ranges.
pub open spec fn list_form(c: nat) -> bool {
    c == FLUSH_VIRTUAL_ADDRESS_LIST as nat || c == FLUSH_VIRTUAL_ADDRESS_LIST_EX as nat
}

/// Flush `c` is an `Ex` form, whose targets are a VP set.
pub open spec fn ex_form(c: nat) -> bool {
    c == FLUSH_VIRTUAL_ADDRESS_SPACE_EX as nat || c == FLUSH_VIRTUAL_ADDRESS_LIST_EX as nat
}

/// The 8-byte words of a flush's input with control word `w`: its header, `FlushHeader` or, in
/// the `Ex` forms, `FlushHeaderEx`, then its variable header, and then one word per rep in the list
/// forms.
pub open spec fn flush_words(w: nat) -> nat {
    let header: nat = if ex_form(code(w)) {
        4
    } else {
        3
    };
    header + variable_header(w) + if list_form(code(w)) {
        rep_count(w)
    } else {
        0
    }
}

/// Control word `w` of a flush is malformed, as `hv1_hypercall` finds before it reads the input:
/// rep fields in a space form, a list form's rep count of zero or start index not below its count,
/// or a variable header in a form without a VP set.
pub open spec fn flush_control_bad(w: nat) -> bool {
    let c = code(w);
    ||| !ex_form(c) && variable_header(w) != 0
    ||| list_form(c) && (rep_count(w) == 0 || rep_start(w) >= rep_count(w))
    ||| !list_form(c) && (rep_count(w) != 0 || rep_start(w) != 0)
}

/// The status with which a call of `n` input words from a VP with registers `regs` fails the
/// generic input checks that `hv1_hypercall` makes, if it does, in its order: a fast call's size,
/// or the input page's room for the input, its alignment, and whether hv could read the input,
/// `input`, `None` if it couldn't.
pub open spec fn input_failure(regs: Regs, n: nat, input: Option<Seq<u8>>) -> Option<nat> {
    let gpa = input_gpa(regs);
    if fast(control(regs)) {
        if n > fast_words(regs) {
            Some(status::INVALID_HYPERCALL_INPUT.0 as nat)
        } else {
            None
        }
    } else if 8 * n > 4096 - gpa % 4096 {
        Some(status::INVALID_HYPERCALL_INPUT.0 as nat)
    } else if gpa % 8 != 0 {
        Some(status::INVALID_ALIGNMENT.0 as nat)
    } else if input is None {
        Some(status::INVALID_HYPERCALL_INPUT.0 as nat)
    } else {
        None
    }
}

/// The status with which a flush from a VP with registers `regs` fails before its input's own
/// checks, if it does, as `hv1_hypercall` checks it in order: its control word, and then the
/// generic input checks for the flush's words (`input_failure`), with `input`, `None` if hv
/// couldn't read the input.
pub open spec fn flush_failure(regs: Regs, input: Option<Seq<u8>>) -> Option<nat> {
    let w = control(regs);
    if flush_control_bad(w) {
        Some(status::INVALID_HYPERCALL_INPUT.0 as nat)
    } else {
        input_failure(regs, flush_words(w), input)
    }
}

/// The number of bits of `mask` set below bit `k`.
pub open spec fn rank(mask: nat, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        rank(mask, (k - 1) as nat) + field(mask, (k - 1) as nat, 2)
    }
}

/// The VPs that processor mask `mask` names: bit n names the VP whose index is n.
pub open spec fn mask_targets(mask: nat) -> Set<VpIndex> {
    Set::<VpIndex>::range(0, 64).filter(|n: VpIndex| field(mask, n, 2) == 1)
}

/// The VPs that a sparse VP set names, whose valid-banks mask is `banks`, with its banks in the
/// input from word 4 on (`word`), in order: bank k has bit n set for the VP whose index is
/// 64k + n.
pub open spec fn set_targets(regs: Regs, p: Seq<u8>, banks: nat) -> Set<VpIndex> {
    Set::<VpIndex>::range(0, 64 * 64).filter(
        |n: VpIndex|
            {
                let k = (n / 64) as nat;
                &&& field(banks, k, 2) == 1
                &&& field(word(regs, p, 4 + rank(banks, k)) as nat, (n % 64) as nat, 2) == 1
            },
    )
}

/// The flush from a VP with registers `regs`, with `p` from its input page, once it passes
/// `flush_failure`. It fails with `INVALID_PARAMETER`, its reps before the start index completed,
/// for a VP set that isn't sparse or whose banks don't match its mask, or for a refused flag.
/// Otherwise it completes its rep count: a list form's reps, and none in the space forms.
pub open spec fn flush(regs: Regs, p: Seq<u8>) -> ChildCall {
    let w = control(regs);
    let flags = word(regs, p, 1);
    let banks = word(regs, p, 3) as nat;
    let bad_set = ex_form(code(w)) && (word(regs, p, 2) != tlfs::SPARSE_4K || rank(banks, 64)
        != variable_header(w));
    if bad_set || (flags & flush_flags::REFUSED) != 0 {
        ChildCall::Failed { status: status::INVALID_PARAMETER.0 as nat, reps: rep_start(w) }
    } else {
        ChildCall::Flush {
            targets: if ex_form(code(w)) {
                set_targets(regs, p, banks)
            } else {
                mask_targets(word(regs, p, 2) as nat)
            },
            all: (flags & flush_flags::ALL_PROCESSORS) != 0,
            reps: rep_count(w),
        }
    }
}

/// The call that a child's VP with registers `regs` makes to hv, which hv handles itself, with
/// the input that hv read from its input page: none for a fast call, and `None` if hv couldn't
/// read it (`exit::flush::child_call`). hv takes the flushes as `hv1_hypercall` does (docs/abi.md,
/// "Flushes"), and refuses any other code with `INVALID_HYPERCALL_CODE`, as `hv1_hypercall` does a
/// code without a handler. A failure before the input's own checks completes no reps.
pub open spec fn call(regs: Regs, input: Option<Seq<u8>>) -> ChildCall {
    if !flush_code(call_code(regs)) {
        ChildCall::Failed { status: status::INVALID_HYPERCALL_CODE.0 as nat, reps: 0 }
    } else {
        match flush_failure(regs, input) {
            Some(st) => ChildCall::Failed { status: st, reps: 0 },
            None => flush(
                regs,
                match input {
                    Some(p) => p,
                    None => Seq::empty(),
                },
            ),
        }
    }
}

/// `regs` once hv completes a child's call, from a VMCALL `len` bytes long, with status `st` and
/// `reps` reps completed: the TLFS's result value, with the status in bits 15:0 and the reps in
/// bits 43:32, in RAX, or in EDX:EAX in the 32-bit form, past the VMCALL, as hv completes the
/// root's (`past_vmcall`), and with the single step that the VMCALL raises pending (`stepped`).
pub open spec fn returned(regs: Regs, st: nat, reps: nat, len: nat) -> Regs {
    let value = st + reps * pow2(call_result::REPS_SHIFT as nat);
    let done = stepped(past_vmcall(regs, len));
    if long_mode(regs) {
        done.insert(reg(register_name::RAX), value as int)
    } else {
        done.insert(reg(register_name::RDX), (value / 0x1_0000_0000) as int).insert(
            reg(register_name::RAX),
            (value % 0x1_0000_0000) as int,
        )
    }
}

} // verus!

// The words that `flush` reads are hv-abi's fields.
const _: () = {
    use core::mem::offset_of;
    use hv_abi_verus::tlfs::{FlushHeader, FlushHeaderEx, GvaRange};

    assert!(offset_of!(FlushHeader, flags) == 8 && offset_of!(FlushHeader, processor_mask) == 16);
    assert!(size_of::<FlushHeader>() == 24 && size_of::<GvaRange>() == 8);
    assert!(offset_of!(FlushHeaderEx, flags) == 8);
    assert!(offset_of!(FlushHeaderEx, vp_set_format) == 16);
    assert!(offset_of!(FlushHeaderEx, valid_banks_mask) == 24);
    assert!(size_of::<FlushHeaderEx>() == 32);
};
