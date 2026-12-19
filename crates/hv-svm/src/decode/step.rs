// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which instructions a single step may run (V9d). Without virtual NMIs, the events' NMI window
//! steps a guest over an IRET, or over the one instruction that an interrupt shadow covers, with
//! RFLAGS.TF set and IA32_DEBUGCTL.BTF clear. It steps only an instruction that can't observe or
//! keep what the step changed (hv-hwspec's `insn::step_skip`), and after the step the guest's own
//! TF stays where the instruction loaded RFLAGS itself (`insn::loads_rflags`)
//! (docs/architecture/svm-events-and-paging.md, "Events without virtual NMIs").

use hv_hwspec::insn::Mode;
#[cfg(verus_only)]
use hv_hwspec::insn::{is_prefix, loads_rflags as loads, opcode_byte, prefix_len, step_skip};
use vstd::prelude::*;

#[cfg(verus_only)]
use super::spec::sysret as is_sysret;
use super::{group, prefixes};

#[cfg(test)]
mod tests;

verus! {

/// Whether byte `b` is a prefix in code `mode` (`insn::is_prefix`).
fn prefix(mode: &Mode, b: u8) -> (r: bool)
    ensures
        r == is_prefix(*mode, b),
{
    let rex = match mode {
        Mode::Long => b & 0xf0 == 0x40,
        Mode::Legacy { .. } => false,
    };
    proof {
        assert((b & 0xf0 == 0x40) == (0x40 <= b && b <= 0x4f)) by (bit_vector);
    }
    group(b) < 5 || rex
}

/// Whether a step must not run the instruction that `bytes` start with, in code `mode` with
/// RFLAGS.NT `nt` (`insn::step_skip`).
pub fn skip(mode: &Mode, bytes: &[u8], nt: bool) -> (r: bool)
    requires
        bytes.len() <= 15,
    ensures
        r == step_skip(*mode, bytes@, nt),
{
    let k = prefixes(mode, bytes).len as usize;
    if bytes.len() < k + 3 {
        true
    } else {
        let (op, m) = (bytes[k], bytes[k + 1]);
        let reg = (m >> 3u8) & 7;
        let legacy = match mode {
            Mode::Long => false,
            Mode::Legacy { .. } => true,
        };
        let saves = op == 0x9c || op == 0xcd || op == 0xcc || op == 0xce || op == 0xf1;
        let switches = legacy && (op == 0x9a || op == 0xea || (nt && op == 0xcf));
        let msr_or_syscall = op == 0x0f && (m == 0x05 || m == 0x30 || m == 0x32);
        let mov_ss = op == 0x8e && reg == 2;
        let far = legacy && op == 0xff && (reg == 3 || reg == 5);
        prefix(mode, op) || saves || op == 0x17 || switches || msr_or_syscall || mov_ss || far
    }
}

/// Whether the instruction that `bytes` start with, in code `mode`, loads RFLAGS, TF included, from
/// an image (`insn::loads_rflags`): POPF, IRET, and SYSRET in 64-bit code.
pub fn loads_rflags(mode: &Mode, bytes: &[u8]) -> (r: bool)
    requires
        bytes.len() <= 15,
    ensures
        r == loads(*mode, bytes@),
{
    let k = prefixes(mode, bytes).len as usize;
    let long = match mode {
        Mode::Long => true,
        Mode::Legacy { .. } => false,
    };
    let (has0, has1) = (k < bytes.len(), k + 1 < bytes.len());
    let op = if has0 {
        bytes[k]
    } else {
        0
    };
    let next = if has1 {
        bytes[k + 1]
    } else {
        0
    };
    proof {
        assert(opcode_byte(*mode, bytes@, 0) == if has0 {
            Some(op)
        } else {
            None::<u8>
        });
        assert(opcode_byte(*mode, bytes@, 1) == if has1 {
            Some(next)
        } else {
            None::<u8>
        });
    }
    has0 && (op == 0x9d || op == 0xcf || (long && op == 0x0f && has1 && next == 0x07))
}

/// Whether the instruction that `bytes` start with, in code `mode`, is SYSRET in 64-bit code
/// (`decode::spec::sysret`), the one of `loads_rflags`' instructions whose loaded TF traps before
/// the instruction after it.
pub fn sysret(mode: &Mode, bytes: &[u8]) -> (r: bool)
    requires
        bytes.len() <= 15,
    ensures
        r == is_sysret(*mode, bytes@),
{
    let k = prefixes(mode, bytes).len as usize;
    let long = match mode {
        Mode::Long => true,
        Mode::Legacy { .. } => false,
    };
    let (has0, has1) = (k < bytes.len(), k + 1 < bytes.len());
    let op = if has0 {
        bytes[k]
    } else {
        0
    };
    let next = if has1 {
        bytes[k + 1]
    } else {
        0
    };
    proof {
        assert(opcode_byte(*mode, bytes@, 0) == if has0 {
            Some(op)
        } else {
            None::<u8>
        });
        assert(opcode_byte(*mode, bytes@, 1) == if has1 {
            Some(next)
        } else {
            None::<u8>
        });
    }
    long && has0 && op == 0x0f && has1 && next == 0x07
}

} // verus!
