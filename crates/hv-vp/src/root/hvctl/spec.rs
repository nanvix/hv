// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The MOV in the root's access to hv-ctl's device: the code that the root runs (`code_mode`), the
//! MOV that the bytes encode in it (`found`), and what a load leaves in its register (`loaded`).

use vstd::prelude::*;

use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Gpr, Mov, encodes};
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};

use crate::root::spec::{long_mode, real_mode};

verus! {

/// The code that the root runs, as hv-hwspec's `insn::Mode` has it: 64-bit code with
/// IA32_EFER.LMA and CS.L (`long_mode`); 16-bit code in real mode and in virtual-8086 mode
/// (RFLAGS.VM, bit 17), whose default operand and address sizes are 16 bits; and otherwise code
/// whose default size CS.D, bit 14 of CS's access rights, chooses.
pub open spec fn code_mode(g: Guest) -> Mode {
    if long_mode(g) {
        Mode::Long
    } else if real_mode(g) || g.reg(Reg::Rflags) & 0x2_0000 != 0 {
        Mode::Legacy { d: false }
    } else {
        Mode::Legacy { d: g.reg(Reg::Attributes(Segment::Cs)) & 0x4000 != 0 }
    }
}

/// The MOV that `bytes` encode in code `mode`, and its length, or `None` if they encode none.
/// Bytes encode at most one (`insn::mov::proofs::lemma_unique`).
pub open spec fn found(mode: Mode, bytes: Seq<u8>) -> Option<(Mov, nat)> {
    if exists|mov: Mov, len: nat| #[trigger] encodes(mode, bytes, mov, len) {
        let (mov, len) = choose|mov: Mov, len: nat| #[trigger] encodes(mode, bytes, mov, len);
        Some((mov, len))
    } else {
        None
    }
}

/// Whether MOV `mov`'s register, if it has one, is one of the 16 general-purpose registers.
pub open spec fn names_gprs(mov: Mov) -> bool {
    match mov {
        Mov::Load { dst, .. } => dst.index < 16,
        Mov::Store { src, .. } => src.index < 16,
        Mov::StoreImm { .. } => true,
    }
}

/// The register that a load of `size` bytes of `v` into `dst` leaves, where it held `old`: a byte
/// in bits 7:0, or 15:8 for AH, CH, DH, and BH, and 2 bytes in bits 15:0, the other bits kept; 4
/// bytes zero-extended; 8 bytes whole. Outside 64-bit code too, which hv-hwspec's
/// `insn::mov::load_writes` allows (`proofs::lemma_loaded`).
pub open spec fn loaded(old: u64, v: u64, size: u8, dst: Gpr) -> u64 {
    if dst.high {
        (old & !0xff00u64) | ((v & 0xff) << 8u64)
    } else if size == 1 {
        (old & !0xffu64) | (v & 0xff)
    } else if size == 2 {
        (old & !0xffffu64) | (v & 0xffff)
    } else if size == 4 {
        v & 0xffff_ffff
    } else {
        v
    }
}

} // verus!
