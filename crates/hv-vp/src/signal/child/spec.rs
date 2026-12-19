// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What INIT and a SIPI write in a stage B VP's record, by the TLFS names of the registers, as
//! hv-spec's `exit::child_init_state` and `exit::sipi_state` give them.

use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::{field, segment, table};
use hv_spec::exit::CHILD_CODE_ATTRIBUTES;
use hv_virt::block::ControlBlock;

use crate::record::Record;
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{at, loc, placed};

verus! {

/// How many registers INIT writes in a child's record (`init_name`).
pub spec const INITS: int = 44;

/// How many of them `super::restore` writes back by name: the others, CR0, CR4, CR8, the pending
/// interruption and pending event 0, it puts back as the record held them.
pub spec const NAMED: int = 39;

/// The `k`th register that INIT writes in a child's record, by its TLFS name: hv-spec's
/// `exit::init_state`'s, but PENDING_EVENT1, which v0 holds at zero (`vps::regs::spec::loc`).
/// CR0, CR4, CR8, the pending interruption and pending event 0 come last: the record holds more of
/// them than their TLFS values, hv's shadows of CR0's and CR4's bits and the delivery's PIC origin.
pub open spec fn init_name(k: int) -> u32 {
    if 0 <= k < 18 {
        // RAX to R15, RIP, and RFLAGS.
        (name::RAX.0 + k) as u32
    } else if 18 <= k < 26 {
        // ES, CS, SS, DS, FS, GS, LDTR, and TR.
        (name::ES.0 + (k - 18)) as u32
    } else if k == 26 {
        name::GDTR.0
    } else if k == 27 {
        name::IDTR.0
    } else if k == 28 {
        name::CR2.0
    } else if k == 29 {
        name::CR3.0
    } else if 30 <= k < 34 {
        (name::DR0.0 + (k - 30)) as u32
    } else if k == 34 {
        name::DR6.0
    } else if k == 35 {
        name::DR7.0
    } else if k == 36 {
        name::EFER.0
    } else if k == 37 {
        name::INTERRUPT_STATE.0
    } else if k == 38 {
        name::PENDING_DEBUG_EXCEPTION.0
    } else if k == 39 {
        name::CR0.0
    } else if k == 40 {
        name::CR4.0
    } else if k == 41 {
        name::CR8.0
    } else if k == 42 {
        name::PENDING_INTERRUPTION.0
    } else {
        name::PENDING_EVENT0.0
    }
}

/// Where register `n` is among `init_name`'s, or `INITS` if it isn't.
pub open spec fn init_index(n: nat) -> int {
    if name::RAX.0 <= n <= name::RFLAGS.0 {
        n - name::RAX.0
    } else if name::ES.0 <= n <= name::TR.0 {
        18 + n - name::ES.0
    } else if n == name::GDTR.0 {
        26
    } else if n == name::IDTR.0 {
        27
    } else if n == name::CR2.0 {
        28
    } else if n == name::CR3.0 {
        29
    } else if name::DR0.0 <= n <= name::DR3.0 {
        30 + n - name::DR0.0
    } else if n == name::DR6.0 {
        34
    } else if n == name::DR7.0 {
        35
    } else if n == name::EFER.0 {
        36
    } else if n == name::INTERRUPT_STATE.0 {
        37
    } else if n == name::PENDING_DEBUG_EXCEPTION.0 {
        38
    } else if n == name::CR0.0 {
        39
    } else if n == name::CR4.0 {
        40
    } else if n == name::CR8.0 {
        41
    } else if n == name::PENDING_INTERRUPTION.0 {
        42
    } else if n == name::PENDING_EVENT0.0 {
        43
    } else {
        INITS
    }
}

/// The value that INIT gives register `n` of a child, whose signature (CPUID.01H:EAX) is
/// `signature` and whose CR0 reads `cr0` before (`exit::child_init_state`): EDX holds the
/// signature; RIP is FFF0H and RFLAGS 2; CR0 is 10H, with CD and NW kept; DR6 is FFFF_0FF0H and
/// DR7 400H; CS is F000H with base FFFF_0000H and the child's code attributes, 9BH; the data
/// segments have attributes 93H, LDTR 82H, and TR 8BH, all with base 0 and limit FFFFH; GDTR and
/// IDTR have base 0 and limit FFFFH; and the other registers that INIT writes are 0.
pub open spec fn init_value(n: nat, signature: nat, cr0: nat) -> int {
    if n == name::RDX.0 {
        signature as int
    } else if n == name::RIP.0 {
        0xfff0
    } else if n == name::RFLAGS.0 {
        2
    } else if n == name::CR0.0 {
        (0x10 + field(cr0, 29, 4) * pow2(29)) as int
    } else if n == name::DR6.0 {
        0xffff_0ff0
    } else if n == name::DR7.0 {
        0x400
    } else if n == name::CS.0 {
        segment(0xffff_0000, 0xffff, 0xf000, CHILD_CODE_ATTRIBUTES)
    } else if name::ES.0 <= n <= name::GS.0 {
        segment(0, 0xffff, 0, 0x93)
    } else if n == name::LDTR.0 {
        segment(0, 0xffff, 0, 0x82)
    } else if n == name::TR.0 {
        segment(0, 0xffff, 0, 0x8b)
    } else if n == name::GDTR.0 || n == name::IDTR.0 {
        table(0, 0xffff)
    } else {
        0
    }
}

/// The value of CS that a SIPI with `vector` gives (`exit::sipi_state`): selector `vector << 8`,
/// base `vector << 12`, limit FFFFH, and the child's code attributes, 9BH.
pub open spec fn sipi_cs(vector: nat) -> int {
    segment(vector * 0x1000, 0xffff, vector * 0x100, CHILD_CODE_ATTRIBUTES)
}

/// Place `m` is none of those of `init_name`'s registers from `from` to `to`, exclusive.
pub open spec fn none_init(m: Loc, from: int, to: int) -> bool {
    forall|j: int| from <= j < to ==> m != loc(#[trigger] init_name(j) as nat)
}

/// Record `rec` holds `before`'s value in every place but those of `init_name`'s registers from
/// `from` to `to`, exclusive.
pub open spec fn untouched<B: ControlBlock>(
    rec: Record<B>,
    before: Record<B>,
    from: int,
    to: int,
) -> bool {
    forall|m: Loc|
        #![trigger at(rec, m)]
        placed(m) && none_init(m, from, to) ==> at(rec, m) == at(before, m)
}

/// Record `after` holds INIT's values, for a child whose signature is `signature` and whose CR0
/// read `cr0` before, in the places of the registers that INIT writes, and `before`'s elsewhere.
pub open spec fn inited<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    signature: nat,
    cr0: nat,
) -> bool {
    &&& forall|j: int|
        0 <= j < INITS ==> at(after, loc(#[trigger] init_name(j) as nat)) == init_value(
            init_name(j) as nat,
            signature,
            cr0,
        )
    &&& untouched(after, before, 0, INITS)
}

} // verus!
