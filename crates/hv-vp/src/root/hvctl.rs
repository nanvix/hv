// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's accesses to hv-ctl's device (docs/architecture/hv-ctl.md, "How the root's accesses
//! reach the emulation"): its segment's ECAM range and its register window are hv's frames, so
//! each access faults, and hv emulates the MOV that faulted. `claims` says which nested faults are
//! the device's: a data access whose final translation faulted at one of the device's ranges. For
//! those, `access` decodes the MOV from the bytes that the caller fetched at the root's RIP, in the
//! root's CPU mode (`spec::code_mode`, `decode_mov`), has the verified device model serve it, and
//! completes it: a load's value goes into its register (`loaded`), and RIP moves past the
//! instruction. hv raises #GP for bytes that encode no MOV that the decoder knows, for a MOV whose
//! direction isn't the exit's, and for an access that the device refuses. `spec::served` says
//! which accesses complete, and `spec::after` how.

use vstd::prelude::*;

use hv_guest::mov::decode;
use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Gpr, Mov};
use hv_partition::hvctl::device::Device;
use hv_partition::hvctl::message::Delivery;
use hv_partition::root::cpus::RootCpus;
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use hv_virt::guest::{Reg, Segment};

use super::{Next, complete, gp};

#[cfg(verus_keep_ghost)]
use hv_partition::hvctl::config::spec::gates_open;
#[cfg(verus_keep_ghost)]
use hv_partition::hvctl::device::spec::{in_ecam, in_window};
#[cfg(verus_keep_ghost)]
use hv_partition::hvctl::msix::spec::settled;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Whether `exit` is an access to hv-ctl's `device`: a nested fault on a read or a write, not an
/// instruction fetch, whose final translation faulted, at the device's ECAM range or its register
/// window. A fault there on a walk of the root's page tables isn't one, nor is one with a reserved
/// bit, whose address the processor refuses: each stays a root failure.
pub fn claims(device: &Device, exit: &Exit) -> (r: bool)
    ensures
        r == spec::claims(device@, *exit),
{
    match exit {
        Exit::NestedFault { gpa, access, final_translation, reserved, .. } => *final_translation
            && !*reserved && !access.execute && device.contains(*gpa),
        _ => false,
    }
}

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

/// Emulates the root's access at `gpa`, a write if `write`, which `claims` gave to `device`, with
/// `bytes` the instruction's bytes that the caller fetched at the root's RIP: the device serves it,
/// with `out` delivering what a store lets out among the root's vCPUs `cpus`, and the root VP of
/// `block` moves past the MOV; or hv raises #GP in it, and the device is as it was.
pub fn access<B: ControlBlock, D: Delivery>(
    block: &mut B,
    gpa: u64,
    write: bool,
    bytes: &[u8],
    device: &mut Device,
    cpus: &RootCpus,
    out: &mut D,
) -> (n: Next)
    requires
        in_ecam(old(device)@, gpa) || in_window(old(device)@, gpa),
        bytes.len() <= 15,
    ensures
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        spec::served(old(block).guest(), old(device)@, gpa, write, bytes@) is None ==> {
            &&& final(block).guest() == super::spec::faulted(old(block).guest())
            &&& n == super::spec::gp(old(block).guest())
            &&& final(device)@ == old(device)@
            &&& final(out).delivered() == old(out).delivered()
        },
        spec::served(old(block).guest(), old(device)@, gpa, write, bytes@) matches Some((mov, len))
            ==> {
            &&& final(block).guest() == spec::after(old(block).guest(), old(device)@, gpa, mov, len)
            &&& n == Next::Enter { raise: None }
            &&& mov is Load ==> final(device)@ == old(device)@ && final(out).delivered() == old(
                out,
            ).delivered()
            &&& !(mov is Load) ==> spec::written_at(
                old(device)@,
                final(device)@,
                gpa,
                spec::size_of(mov),
                spec::operand(old(block).guest(), mov),
                cpus@,
                old(out).delivered(),
                final(out).delivered(),
            )
        },
        settled(old(device)@.msix, gates_open(old(device)@.config)) ==> settled(
            final(device)@.msix,
            gates_open(final(device)@.config),
        ),
{
    let (mov, len) = match decode_mov(block, bytes) {
        Some(found) => found,
        None => return gp(block),
    };
    let (size, value) = match mov {
        Mov::Load { size, dst } => {
            if write {
                return gp(block);
            }
            return match device.read(gpa, size) {
                Ok(v) => {
                    let r = Reg::Gpr(dst.index);
                    let value = loaded(block.reg(r), v, size, &dst);
                    block.set_reg(r, value);
                    complete(block, len);
                    Next::Enter { raise: None }
                },
                Err(_) => gp(block),
            };
        },
        Mov::Store { size, src } => (size, store_value(size, &src, block.reg(Reg::Gpr(src.index)))),
        Mov::StoreImm { size, imm } => (size, imm),
    };
    if !write {
        return gp(block);
    }
    match device.write(gpa, size, value, cpus, out) {
        Ok(()) => {
            complete(block, len);
            Next::Enter { raise: None }
        },
        Err(_) => gp(block),
    }
}

} // verus!
