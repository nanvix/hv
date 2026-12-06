// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the state that SVM's world switches move: a guest that exits with the state that
//! VMRUN loaded, before it runs an instruction and before an injected event's delivery changes RIP,
//! RSP, or CPL, leaves its VMCB's guest state as VMRUN found it, and VMSAVE then VMLOAD gives the
//! processor back what it held, both as the registers hold them.

use vstd::prelude::*;

use super::*;

verus! {

/// If `x` and `y` agree on the bits of `o`, they agree on those of any `m` within `o`.
proof fn lemma_mask_within(x: u16, y: u16, o: u16, m: u16)
    requires
        x & o == y & o,
        m & o == m,
    ensures
        x & m == y & m,
{
    assert(x & m == y & m) by (bit_vector)
        requires
            x & o == y & o,
            m & o == m,
    ;
}

/// The attribute bits that `compared` gives are observed ones, P among them for every segment
/// register but CS and TR.
proof fn lemma_compared_observed(s: SegmentReg, a: u16)
    ensures
        compared(s, a) & observed(s) == compared(s, a),
        !(s is Cs || s is Tr) ==> 0x80u16 & observed(s) == 0x80u16,
{
    assert(0x602u16 & 0x682u16 == 0x602u16) by (bit_vector);
    assert(0x18u16 & 0x98u16 == 0x18u16) by (bit_vector);
    assert(0x80u16 & 0x48eu16 == 0x80u16) by (bit_vector);
    assert(0x80u16 & 0x9fu16 == 0x80u16) by (bit_vector);
    assert(0x80u16 & 0x4eeu16 == 0x80u16) by (bit_vector);
    assert(0x48eu16 & 0x48eu16 == 0x48eu16) by (bit_vector);
    assert(0x9fu16 & 0x9fu16 == 0x9fu16) by (bit_vector);
    assert(0x4eeu16 & 0x4eeu16 == 0x4eeu16) by (bit_vector);
}

/// What #VMEXIT or VMSAVE writes back of a segment that VMRUN or VMLOAD loaded agrees with the
/// segment that it was loaded from, if the load kept its base.
pub proof fn lemma_saved_after_load(
    caps: SvmCaps,
    s: SegmentReg,
    v: Segment,
    g: Segment,
    a: Segment,
)
    requires
        segment_loaded(caps, s, v, g),
        vmrun_segment(s) || canonical(caps, v.base),
        segment_agrees(s, a, g),
    ensures
        segment_agrees(s, a, v),
{
    lemma_compared_observed(s, a.attributes);
    lemma_mask_within(g.attributes, v.attributes, observed(s), compared(s, a.attributes));
}

/// What VMLOAD loads of a segment that VMSAVE wrote agrees with what the processor held, if the
/// processor held a canonical base, as it does for FS, GS, LDTR, and TR.
pub proof fn lemma_load_after_save(caps: SvmCaps, s: SegmentReg, g: Segment, v: Segment, h: Segment)
    requires
        segment_agrees(s, v, g),
        segment_loaded(caps, s, v, h),
        vmrun_segment(s) || canonical(caps, g.base),
    ensures
        segment_agrees(s, h, g),
{
    lemma_compared_observed(s, v.attributes);
    if !(s is Cs || s is Tr) {
        lemma_mask_within(h.attributes, v.attributes, observed(s), 0x80);
    }
    assert(compared(s, h.attributes) == compared(s, v.attributes));
    lemma_mask_within(h.attributes, v.attributes, observed(s), compared(s, v.attributes));
}

/// A guest that exits with the state that VMRUN loaded (`g`, at the load and at the exit), so
/// before it runs an instruction and before an injected event's delivery changes RIP, RSP, or CPL,
/// leaves its VMCB's guest state, as the registers hold it, as VMRUN found it, if the CPL field is
/// the one that VMRUN gives the guest and the GDTR and IDTR bases are canonical: what software
/// writes there for the guest reads back. It needs an exit that leaves the saved state and RIP
/// defined (`exit::save_defined`, `exit::rip_defined`).
pub proof fn lemma_round_trip(caps: SvmCaps, v: Vmcb, g: Vmcb, after: Vmcb)
    requires
        rip_defined(after.control.exit_code),
        vmrun_loaded(caps, v, g),
        vmexit_written(v, g, after),
        v.save.cpl == vmrun_cpl(v.save),
        canonical(caps, v.save.gdtr.base),
        canonical(caps, v.save.idtr.base),
    ensures
        switched_agree(after, v),
{
    lemma_saved_after_load(caps, SegmentReg::Es, v.save.es, g.save.es, after.save.es);
    lemma_saved_after_load(caps, SegmentReg::Cs, v.save.cs, g.save.cs, after.save.cs);
    lemma_saved_after_load(caps, SegmentReg::Ss, v.save.ss, g.save.ss, after.save.ss);
    lemma_saved_after_load(caps, SegmentReg::Ds, v.save.ds, g.save.ds, after.save.ds);
}

/// VMSAVE, then VMLOAD from what it wrote, gives the processor back what VMSAVE saved, as the
/// registers hold it, if the processor held canonical FS, GS, LDTR, and TR bases, KernelGsBase,
/// LSTAR, and CSTAR, as the instructions that load them require.
pub proof fn lemma_vmsave_vmload(caps: SvmCaps, before: Save, g: Save, v: Save, h: Save)
    requires
        vmsave_written(before, g, v),
        vmload_loaded(caps, v, h),
        canonical(caps, g.fs.base),
        canonical(caps, g.gs.base),
        canonical(caps, g.tr.base),
        canonical(caps, g.ldtr.base),
        canonical(caps, g.kernel_gs_base),
        canonical(caps, g.lstar),
        canonical(caps, g.cstar),
    ensures
        vmsave_agree(h, g),
{
    lemma_load_after_save(caps, SegmentReg::Fs, g.fs, v.fs, h.fs);
    lemma_load_after_save(caps, SegmentReg::Gs, g.gs, v.gs, h.gs);
    lemma_load_after_save(caps, SegmentReg::Tr, g.tr, v.tr, h.tr);
    lemma_load_after_save(caps, SegmentReg::Ldtr, g.ldtr, v.ldtr, h.ldtr);
}

} // verus!
