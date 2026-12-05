// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use crate::view::spec::{attributes, vmcb_attributes};

use super::Block;
use super::spec::*;

verus! {

/// Every register of block `b` fits its width (`Reg::fits`).
pub proof fn lemma_fits(b: Block, r: Reg)
    requires
        r.wf(),
    ensures
        r.fits(b.reg_view(r)),
{
    let s = b.page().save;
    match r {
        Reg::PendingDebug => {
            let d = b.pending_debug;
            assert(((d & 0x1f) as u64) < 0x20) by (bit_vector);
        },
        Reg::SysenterCs => {
            let (h, l) = (b.sysenter_cs_high, s.sysenter_cs);
            assert(((h as u64) << 16) | (l & 0xffff) <= 0xffff_ffff) by (bit_vector);
        },
        Reg::Attributes(n) => {
            let (x, k, c) = (segment(s, n).attributes as u64, b.reserved[number(n)] as u64, s.cpl);
            let a = attributes(x, k);
            assert(a <= 0xffff && (a & !0x60u64) | (((c as u64) & 3) << 5) <= 0xffff)
                by (bit_vector)
                requires
                    a == (x & 0xff) | ((x & 0xf00) << 4) | ((k & 0xf) << 8),
            ;
        },
        Reg::GdtrLimit => {
            let l = s.gdtr.limit;
            assert(((l & 0xffff) as u64) <= 0xffff) by (bit_vector);
        },
        Reg::IdtrLimit => {
            let l = s.idtr.limit;
            assert(((l & 0xffff) as u64) <= 0xffff) by (bit_vector);
        },
        _ => {},
    }
}

/// Segment registers' numbers tell them apart.
pub proof fn lemma_number(t: Name, n: Name)
    ensures
        (number(t) == number(n)) == (t == n),
        0 <= number(t) < 8,
{
}

/// Attributes `v`, written to the VMCB, have no bit above bit 11 there. SS's, written with their
/// DPL as the CPL, read back as `v`, and leave the VMCB's DPL the CPL.
pub proof fn lemma_dpl(v: u64)
    requires
        v <= 0xffff,
    ensures
        vmcb_attributes(v) <= 0xfff,
        with_dpl(v, (v >> 5) & 3) == v,
        ((vmcb_attributes(v) as u16) >> 5u16) & 3 == (((v >> 5) & 3) as u8) as u16,
        ((v >> 5) & 3) as u8 <= 3,
        (((v >> 5) & 3) as u8) as u64 == (v >> 5) & 3,
{
    let a = vmcb_attributes(v);
    assert((v & !0x60u64) | ((((v >> 5) & 3) & 3) << 5) == v) by (bit_vector)
        requires
            v <= 0xffff,
    ;
    assert(a <= 0xfff && ((a as u16) >> 5u16) & 3 == (((v >> 5) & 3) as u8) as u16 && ((v >> 5)
        & 3) as u8 <= 3 && (((v >> 5) & 3) as u8) as u64 == (v >> 5) & 3) by (bit_vector)
        requires
            v <= 0xffff,
            a == (v & 0xff) | ((v >> 4) & 0xf00),
    ;
}

} // verus!
