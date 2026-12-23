// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `hvctl::access` does with the root's access to hv-ctl's device: the code that the root runs
//! (`code_mode`), the MOV that the bytes encode in it (`found`), whether hv completes it
//! (`served`), the root's state after it (`after`), and what a store does to the device
//! (`written_at`).

use vstd::prelude::*;

use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Gpr, Mov, encodes, store_value};
use hv_partition::hvctl::device::spec::{
    DeviceView, flushed_after, in_ecam, in_window, reaches, reads, refused, written,
};
use hv_partition::hvctl::message::Ipi;
use hv_virt::exit::Exit;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};

use crate::root::spec::{completed, long_mode, real_mode};

verus! {

/// Whether `exit` is an access to the device `d`: a nested fault on a read or a write whose final
/// translation faulted, without a reserved bit, at the device's ECAM range or its register window.
pub open spec fn claims(d: DeviceView, exit: Exit) -> bool {
    match exit {
        Exit::NestedFault { gpa, access, final_translation, reserved, .. } => final_translation
            && !reserved && !access.execute && (in_ecam(d, gpa) || in_window(d, gpa)),
        _ => false,
    }
}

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

/// The size, in bytes, of MOV `mov`'s memory access.
pub open spec fn size_of(mov: Mov) -> u8 {
    match mov {
        Mov::Load { size, .. } => size,
        Mov::Store { size, .. } => size,
        Mov::StoreImm { size, .. } => size,
    }
}

/// The MOV that hv completes for the root's access at `gpa`, a write if `write`, with the
/// instruction's bytes `bytes`, and its length: the one that the bytes encode in the root's code,
/// if its direction is the exit's and the device doesn't refuse its size and alignment at `gpa`.
/// `None` where hv raises #GP.
pub open spec fn served(g: Guest, d: DeviceView, gpa: u64, write: bool, bytes: Seq<u8>) -> Option<
    (Mov, nat),
> {
    match found(code_mode(g), bytes) {
        Some((mov, len)) => if (mov is Load) != write && !refused(d, gpa, size_of(mov)) {
            Some((mov, len))
        } else {
            None
        },
        None => None,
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

/// The value that store `mov` writes from the root's registers: its register's, as hv-hwspec's
/// `insn::mov::store_value` takes it, or its immediate. A load writes nothing, so 0.
pub open spec fn operand(g: Guest, mov: Mov) -> u64 {
    match mov {
        Mov::Store { size, src } => store_value(size as nat, src, g.reg(Reg::Gpr(src.index))),
        Mov::StoreImm { imm, .. } => imm,
        Mov::Load { .. } => 0,
    }
}

/// The root once hv completed MOV `mov`, `len` bytes long, at `gpa` of the device `d`: a load's
/// register holds what the device reads there, and RIP is past the instruction (`completed`).
pub open spec fn after(g: Guest, d: DeviceView, gpa: u64, mov: Mov, len: nat) -> Guest {
    match mov {
        Mov::Load { size, dst } => completed(
            g.with_reg(
                Reg::Gpr(dst.index),
                loaded(g.reg(Reg::Gpr(dst.index)), reads(d, gpa, size), size, dst),
            ),
            len as u8,
        ),
        _ => completed(g, len as u8),
    }
}

/// Whether the device `n`, with deliveries `after`, is `o`, with deliveries `before`, after a
/// write of `size` bytes of `v` at `gpa` that it doesn't refuse, among the root's vCPUs `cpus`
/// (`Device::write`): written and flushed where the write reaches the device's state, and as it
/// was where nothing decodes the address.
pub open spec fn written_at(
    o: DeviceView,
    n: DeviceView,
    gpa: u64,
    size: u8,
    v: u64,
    cpus: Seq<Option<u32>>,
    before: Seq<Option<Ipi>>,
    after: Seq<Option<Ipi>>,
) -> bool {
    if reaches(o, gpa) {
        written(o, n, gpa, size, v) && flushed_after(o, n, cpus, before, after)
    } else {
        n == o && after == before
    }
}

} // verus!
