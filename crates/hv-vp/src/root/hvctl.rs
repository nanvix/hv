// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's accesses to hv-ctl's device (docs/architecture/hv-ctl.md, "How the root's accesses
//! reach the emulation"): its segment's ECAM range and its register window are hv's frames, so
//! each access faults, and hv emulates the MOV that faulted. `decode_mov` finds the MOV in the
//! bytes that the caller fetched at the root's RIP, in the root's CPU mode (`spec::code_mode`), as
//! the verified decoder does; `loaded` and `store_value` say what a load leaves in its register and
//! what a store writes.

use vstd::prelude::*;

use hv_guest::mov::decode;
use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Gpr, Mov};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The code that the root VP of `block` runs (`spec::code_mode`).
pub fn code_mode<B: ControlBlock>(block: &B) -> (m: Mode)
    ensures
        m == spec::code_mode(block.guest()),
{
    let cs = block.reg(Reg::Attributes(Segment::Cs));
    if block.reg(Reg::Efer) & 0x400 != 0 && cs & 0x2000 != 0 {
        Mode::Long
    } else if block.reg(Reg::Cr0) & 1 == 0 || block.reg(Reg::Rflags) & 0x2_0000 != 0 {
        Mode::Legacy { d: false }
    } else {
        Mode::Legacy { d: cs & 0x4000 != 0 }
    }
}

/// The MOV that `bytes`, fetched at the root's RIP, encode in the code that the root VP of `block`
/// runs, and its length (`spec::found`), or `None` if they encode none. Its registers are ones that
/// the VP has.
pub fn decode_mov<B: ControlBlock>(block: &B, bytes: &[u8]) -> (r: Option<(Mov, u8)>)
    requires
        bytes.len() <= 15,
    ensures
        r is None ==> spec::found(spec::code_mode(block.guest()), bytes@) is None,
        r matches Some((mov, len)) ==> {
            &&& spec::found(spec::code_mode(block.guest()), bytes@) == Some((mov, len as nat))
            &&& spec::names_gprs(mov)
        },
{
    let mode = code_mode(block);
    match decode(&mode, bytes) {
        Some(found) => {
            proof {
                proofs::lemma_found(mode, bytes@, found.mov, found.len as nat);
                proofs::lemma_gprs(mode, bytes@, found.mov, found.len as nat);
            }
            Some((found.mov, found.len))
        },
        None => None,
    }
}

/// The register that a load of `size` bytes of `v` into `dst` leaves, where it held `old`
/// (`spec::loaded`).
pub fn loaded(old: u64, v: u64, size: u8, dst: &Gpr) -> (r: u64)
    ensures
        r == spec::loaded(old, v, size, *dst),
{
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

/// What a store of `size` bytes from `src` writes, the register holding `r` (hv-hwspec's
/// `insn::mov::store_value`).
pub fn store_value(size: u8, src: &Gpr, r: u64) -> (v: u64)
    ensures
        v == hv_hwspec::insn::mov::store_value(size as nat, *src, r),
{
    if src.high {
        (r >> 8u64) & 0xff
    } else if size == 1 {
        r & 0xff
    } else if size == 2 {
        r & 0xffff
    } else if size == 4 {
        r & 0xffff_ffff
    } else {
        r
    }
}

} // verus!
