// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How the VMCB's fields decode into hv-virt's view, the form in which the backend keeps the
//! segment attribute bits that the processor doesn't give back, and the intercepts that CR0 and
//! CR4 ownership needs.

use hv_hwspec::regs::SegmentReg;
use hv_hwspec::svm::state::compared;
use hv_virt::guest::{Owned, Segment};
use vstd::prelude::*;

use super::*;

verus! {

/// The VMCB attributes of a segment whose attributes in hv-virt's view are `a`: bits 7:0 as they
/// are, and bits 15:12 (AVL, L, D/B, and G) as bits 11:8.
pub open spec fn vmcb_attributes(a: u64) -> u64 {
    (a & 0xff) | ((a >> 4) & 0xf00)
}

/// Bits 11:8 of a segment's attributes in hv-virt's view, which VMX reserves.
pub open spec fn reserved(a: u64) -> u64 {
    (a >> 8) & 0xf
}

/// The attributes in hv-virt's view of a segment whose VMCB attributes are `v`, with `r` as bits
/// 11:8: bits 7:0 as they are, and `v`'s bits 11:8 as bits 15:12.
pub open spec fn attributes(v: u64, r: u64) -> u64 {
    (v & 0xff) | ((v & 0xf00) << 4) | ((r & 0xf) << 8)
}

/// hv-hwspec's name for segment register `n`.
pub open spec fn segment_reg(n: Segment) -> SegmentReg {
    match n {
        Segment::Es => SegmentReg::Es,
        Segment::Cs => SegmentReg::Cs,
        Segment::Ss => SegmentReg::Ss,
        Segment::Ds => SegmentReg::Ds,
        Segment::Fs => SegmentReg::Fs,
        Segment::Gs => SegmentReg::Gs,
        Segment::Ldtr => SegmentReg::Ldtr,
        Segment::Tr => SegmentReg::Tr,
    }
}

/// The attributes, in the VMCB's packing, that the backend gives segment register `s` in the bits
/// that #VMEXIT and VMSAVE don't give back as the processor holds them (hv-hwspec's
/// `state::compared`), for attributes `a` there, an expanded limit `limit`, and a guest at CPL
/// `cpl`, in virtual-8086 mode if `v86`: the forms that VMX's checks ask for, as KVM gives them
/// (docs/architecture/svm-control-blocks.md, "Segments and the CPL"):
/// - in virtual-8086 mode, ES, CS, SS, DS, FS, and GS take 0xF3's bits;
/// - a null segment, with P clear, has every other bit clear, but SS's DPL, which is the CPL; CS
///   and TR are never null;
/// - CS is a present, accessed, non-conforming code segment at the CPL;
/// - SS, ES, DS, FS, and GS are accessed code or data segments (S set), SS at the CPL;
/// - TR is a present, busy TSS, and TR's and LDTR's DPLs are 0;
/// - AVL is clear, and so are L but in CS and D/B in LDTR and TR, and G is set exactly where the
///   limit exceeds FFFFFh.
///
/// Where VMX's checks constrain a bit that the processor holds, the processor's value stays: SS's
/// W, TR's bit that tells a 32-bit TSS from a 16-bit one, and a usable LDTR's whole type are among
/// the bits that #VMEXIT and VMSAVE give back, so the form never makes a usable SS read-only, a
/// 64-bit guest's TSS a 16-bit one, or an LDTR another type.
pub open spec fn form(s: SegmentReg, a: u16, limit: u32, cpl: u8, v86: bool) -> u16 {
    let g: u16 = if limit > 0xf_ffff {
        0x800
    } else {
        0
    };
    let dpl = ((cpl & 3) as u16) << 5u16;
    if v86 && !(s is Ldtr) && !(s is Tr) {
        0xf3
    } else if !(s is Cs) && !(s is Tr) && a & 0x80 == 0 {
        if s is Ss {
            dpl
        } else {
            0
        }
    } else {
        match s {
            SegmentReg::Cs => 0x99 | dpl | g,
            SegmentReg::Ss => 0x11 | dpl | g,
            SegmentReg::Ldtr => g,
            SegmentReg::Tr => 0x83 | g,
            _ => 0x11 | g,
        }
    }
}

/// Attributes `a` of segment register `s`, as #VMEXIT or VMSAVE wrote them, with the bits that
/// they don't give back in the backend's form (`form`), for an expanded limit `limit` and a guest
/// at CPL `cpl`, in virtual-8086 mode if `v86`.
pub open spec fn normalized(s: SegmentReg, a: u16, limit: u32, cpl: u8, v86: bool) -> u16 {
    let m = compared(s, a);
    (a & m) | (form(s, a, limit, cpl, v86) & !m)
}

/// The interrupt-state word (068h) of a guest in an interrupt shadow if `shadow`.
pub open spec fn interrupt_state(shadow: bool) -> u64 {
    if shadow {
        1
    } else {
        0
    }
}

/// Whether interrupt-state word `w` puts the guest in an interrupt shadow: its bit 0 (Table B-1).
pub open spec fn shadow(w: u64) -> bool {
    w & 1 != 0
}

/// Whether the guest reads an owned bit of `o` otherwise than the register, whose value is
/// `actual`, holds it (`Owned::visible`).
pub open spec fn differs(o: Owned, actual: u64) -> bool {
    (o.shadow ^ actual) & o.mask != 0
}

/// The intercepts that hv's ownership of CR0's bits `cr0` and CR4's bits `cr4` needs while the
/// guest's CR0 and CR4 hold `cr0_value` and `cr4_value`, as vector 0's bits and vector 3's
/// (docs/architecture/svm-control-blocks.md, "Control blocks"):
/// - a block that owns CR0 bits intercepts the MOVs to CR0 that change a bit other than MP and
///   TS, and every LMSW (the selective intercept), and every CR0 write if it owns MP or TS, which
///   CLTS and those MOVs change, or while the guest reads an owned bit otherwise than CR0 holds it;
/// - a block that owns CR4 bits intercepts every CR4 write, since CR4 has no selective intercept;
/// - CR0 and CR4 reads exit only while the guest reads an owned bit of theirs otherwise than the
///   register holds it, so that hv returns the shadow's bits.
pub open spec fn cr_intercepts(cr0: Owned, cr4: Owned, cr0_value: u64, cr4_value: u64) -> (
    u32,
    u32,
) {
    let (d0, d4) = (differs(cr0, cr0_value), differs(cr4, cr4_value));
    let read0 = if d0 {
        CR0_READ
    } else {
        0
    };
    let read4 = if d4 {
        CR4_READ
    } else {
        0
    };
    let write0 = if cr0.mask & MP_TS != 0 || d0 {
        CR0_WRITE
    } else {
        0
    };
    let write4 = if cr4.mask != 0 {
        CR4_WRITE
    } else {
        0
    };
    let selective = if cr0.mask != 0 {
        CR0_SELECTIVE
    } else {
        0
    };
    (read0 | read4 | write0 | write4, selective)
}

} // verus!
