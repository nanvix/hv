// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's writes to the current VMCS, and its record of them, which a VM entry requires (T8).
//!
//! Outside this file, `write_fields` is the only way to a record, and to a write: the rest is
//! private, and the trust report lets no other file of hv-vmx name VMWRITE (docs/TRUSTED.md,
//! "Restricted names"). It writes every field of a shadow, so no record leaves one out, and it takes
//! the CPU's check, which buys one entry (T4), so hv writes the VMCS once for each entry.
//!
//! The writes go through the processor's hold on the hardware (`cpu::Hold`), whose record of them
//! then holds the controls that the shadow passed the checks with, which its next VM entry requires
//! (`hardware::machine::entry_ready`).

#[cfg(verus_keep_ghost)]
use hv_hwspec::vmx::controls::{VmcsControls, controls_modeled};
use hv_hwspec::vmx::guest::Segment;
#[cfg(verus_keep_ghost)]
use hv_intrinsics::hardware::field_mask;
#[cfg(verus_keep_ghost)]
use hv_intrinsics::hardware::machine::{entry_ready, tracked_field, written_controls};
#[cfg(verus_keep_ghost)]
use hv_intrinsics::vmx;
use hv_intrinsics::vmx::VmFail;
use hv_virt::flush::Refreshed;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::spec;
use crate::cpu::Hold;
use crate::vmcs::{ENCLS_EXITING, Vmcs, field};

verus! {

/// What the current VMCS holds, field by field: whatever it held before hv's first write, and hv's
/// writes since.
tracked struct Writes {
    #[allow(dead_code)]
    ghost fields: Map<u32, u64>,
}

impl Writes {
    /// The record before hv's first write, of which hv knows nothing.
    proof fn begin() -> (tracked w: Writes) {
        Writes { fields: arbitrary() }
    }
}

/// Writes `value` to the field of the current VMCS whose encoding is `encoding`, a whole field that
/// keeps what hv writes to it, through the processor's hold, `hold`, and adds the write to its
/// record, `w`.
///
/// # Safety
///
/// As for `run`.
unsafe fn put(hold: &mut Hold, Tracked(w): Tracked<Writes>, encoding: u32, value: u64) -> (r:
    Result<Tracked<Writes>, VmFail>)
    requires
        encoding % 2 == 0,
        tracked_field(encoding),
    ensures
        final(hold).spec_index() == old(hold).spec_index(),
        final(hold).core.written() == if r is Ok {
            old(hold).core.written().insert(encoding, value & field_mask(encoding))
        } else {
            old(hold).core.written()
        },
        r matches Ok(n) ==> n@.fields == w.fields.insert(encoding, value),
        r is Ok ==> vmx::wrote(encoding, value),
{
    proof {
        use_type_invariant(&*hold);
        assert(encoding & 1 == 0) by (bit_vector)
            requires
                encoding % 2 == 0,
        ;
    }
    // SAFETY: the caller guarantees that the value is sound.
    unsafe { hold.core.vmwrite(encoding, value)? };
    Ok(Tracked(Writes { fields: w.fields.insert(encoding, value) }))
}

/// Writes guest segment register `s`, at index `index` in `field`'s order, to the current VMCS,
/// after the writes `w`.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_segment(hold: &mut Hold, w: Tracked<Writes>, index: u32, s: &Segment) -> (r: Result<
    Tracked<Writes>,
    VmFail,
>)
    requires
        index < 8,
    ensures
        final(hold).spec_index() == old(hold).spec_index(),
        r is Ok ==> final(hold).core.written() == segment_written(
            old(hold).core.written(),
            index,
            *s,
        ),
        r matches Ok(n) ==> n@.fields == spec::segment_writes(w@.fields, index, *s),
{
    proof {
        reveal(spec::segment_writes);
    }
    // SAFETY: the caller guarantees that the values are sound.
    unsafe {
        let w = put(hold, w, field::GUEST_ES_SELECTOR + 2 * index, s.selector as u64)?;
        let w = put(hold, w, field::GUEST_ES_BASE + 2 * index, s.base)?;
        let w = put(hold, w, field::GUEST_ES_LIMIT + 2 * index, s.limit as u64)?;
        put(hold, w, field::GUEST_ES_ACCESS_RIGHTS + 2 * index, s.access_rights as u64)
    }
}

/// Fields `w` of the processor's record (`hardware::machine::Core::written`) after the writes that
/// `write_segment` makes for guest segment register `s`, at index `index` in `field`'s order.
spec fn segment_written(w: Map<u32, u64>, index: u32, s: Segment) -> Map<u32, u64> {
    let (e0, e1, e2, e3) = (
        (field::GUEST_ES_SELECTOR + 2 * index) as u32,
        (field::GUEST_ES_BASE + 2 * index) as u32,
        (field::GUEST_ES_LIMIT + 2 * index) as u32,
        (field::GUEST_ES_ACCESS_RIGHTS + 2 * index) as u32,
    );
    let w = w.insert(e0, s.selector as u64 & field_mask(e0));
    let w = w.insert(e1, s.base & field_mask(e1));
    let w = w.insert(e2, s.limit as u64 & field_mask(e2));
    w.insert(e3, s.access_rights as u64 & field_mask(e3))
}

/// Writes every field of `v` to the current VMCS, after the writes `w` (`spec::writes`).
///
/// # Safety
///
/// As for `run`.
unsafe fn write_from(hold: &mut Hold, w: Tracked<Writes>, v: &Vmcs) -> (r: Result<
    Tracked<Writes>,
    VmFail,
>)
    ensures
        final(hold).spec_index() == old(hold).spec_index(),
        r matches Ok(n) ==> n@.fields == spec::writes(w@.fields, *v),
        r is Ok ==> controls_held(final(hold).core.written(), v.checked.controls),
{
    proof {
        reveal(spec::control_writes);
        reveal(spec::host_writes);
        reveal(spec::guest_writes);
        lemma_masks(v.checked.controls);
    }
    let (c, h, g, u) = (&v.checked.controls, &v.checked.host, &v.checked.guest, &v.unchecked);
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        let w = put(hold, w, field::PIN_CONTROLS, c.pin as u64)?;
        let w = put(hold, w, field::PROC_CONTROLS, c.proc1 as u64)?;
        let w = put(hold, w, field::PROC_CONTROLS2, c.proc2 as u64)?;
        let w = put(hold, w, field::EXIT_CONTROLS, c.exit as u64)?;
        let w = put(hold, w, field::ENTRY_CONTROLS, c.entry as u64)?;
        let w = put(hold, w, field::CR3_TARGET_COUNT, c.cr3_target_count as u64)?;
        let w = put(hold, w, field::IO_BITMAP_A, c.io_bitmap_a)?;
        let w = put(hold, w, field::IO_BITMAP_B, c.io_bitmap_b)?;
        let w = put(hold, w, field::MSR_BITMAP, c.msr_bitmap)?;
        let w = put(hold, w, field::TSC_OFFSET, u.tsc_offset)?;
        let w = put(hold, w, field::VPID, c.vpid as u64)?;
        let w = put(hold, w, field::EPT_POINTER, c.eptp)?;
        let w = put(hold, w, field::EXIT_MSR_STORE_COUNT, c.exit_msr_store_count as u64)?;
        let w = put(hold, w, field::EXIT_MSR_LOAD_COUNT, c.exit_msr_load_count as u64)?;
        let w = put(hold, w, field::ENTRY_MSR_LOAD_COUNT, c.entry_msr_load_count as u64)?;
        let w = put(hold, w, field::ENTRY_INTERRUPTION_INFO, c.event as u64)?;
        let w = put(hold, w, field::ENTRY_EXCEPTION_ERROR_CODE, c.event_error_code as u64)?;
        let w = put(hold, w, field::ENTRY_INSTRUCTION_LENGTH, c.entry_instruction_length as u64)?;
        let w = put(hold, w, field::EXCEPTION_BITMAP, u.exception_bitmap as u64)?;
        let w = put(hold, w, field::PF_ERROR_CODE_MASK, u.pf_error_code_mask as u64)?;
        let w = put(hold, w, field::PF_ERROR_CODE_MATCH, u.pf_error_code_match as u64)?;
        let w = put(hold, w, field::CR0_GUEST_HOST_MASK, u.cr0_mask)?;
        let w = put(hold, w, field::CR0_READ_SHADOW, u.cr0_read_shadow)?;
        let w = put(hold, w, field::CR4_GUEST_HOST_MASK, u.cr4_mask)?;
        let w = put(hold, w, field::CR4_READ_SHADOW, u.cr4_read_shadow)?;
        // With "use TSC scaling", the guest's TSC reads scale by the multiplier, which the check
        // reads (§27.6.5). The field exists only where that control can be 1.
        let w = if c.proc2 & 0x200_0000 != 0 {
            put(hold, w, field::TSC_MULTIPLIER, c.tsc_multiplier)?
        } else {
            w
        };
        // With "enable ENCLS exiting", ENCLS exits at the leaves whose bits the ENCLS-exiting
        // bitmap sets (§27.6.16, §28.1.3): every leaf, as hv's bitmap sets them all. The field
        // exists only where that control can be 1 (Appendix B.2.1).
        let w = if c.proc2 & 0x8000 != 0 {
            put(hold, w, field::ENCLS_EXIT_BITMAP, ENCLS_EXITING)?
        } else {
            w
        };
        // The controls are held here, after the optional writes: without this, the solver doesn't
        // carry them across those to the end.
        proof {
            assert(controls_held(hold.core.written(), v.checked.controls));
        }
        let w = put(hold, w, field::HOST_CR0, h.cr0)?;
        let w = put(hold, w, field::HOST_CR3, h.cr3)?;
        let w = put(hold, w, field::HOST_CR4, h.cr4)?;
        let w = put(hold, w, field::HOST_RIP, h.rip)?;
        let w = put(hold, w, field::HOST_CS_SELECTOR, h.cs as u64)?;
        let w = put(hold, w, field::HOST_SS_SELECTOR, h.ss as u64)?;
        let w = put(hold, w, field::HOST_DS_SELECTOR, h.ds as u64)?;
        let w = put(hold, w, field::HOST_ES_SELECTOR, h.es as u64)?;
        let w = put(hold, w, field::HOST_FS_SELECTOR, h.fs as u64)?;
        let w = put(hold, w, field::HOST_GS_SELECTOR, h.gs as u64)?;
        let w = put(hold, w, field::HOST_TR_SELECTOR, h.tr as u64)?;
        let w = put(hold, w, field::HOST_FS_BASE, h.fs_base)?;
        let w = put(hold, w, field::HOST_GS_BASE, h.gs_base)?;
        let w = put(hold, w, field::HOST_TR_BASE, h.tr_base)?;
        let w = put(hold, w, field::HOST_GDTR_BASE, h.gdtr_base)?;
        let w = put(hold, w, field::HOST_IDTR_BASE, h.idtr_base)?;
        let w = put(hold, w, field::HOST_SYSENTER_CS, u.host_sysenter_cs as u64)?;
        let w = put(hold, w, field::HOST_SYSENTER_ESP, h.sysenter_esp)?;
        let w = put(hold, w, field::HOST_SYSENTER_EIP, h.sysenter_eip)?;
        let w = put(hold, w, field::HOST_PAT, h.pat)?;
        let w = put(hold, w, field::HOST_EFER, h.efer)?;
        let w = put(hold, w, field::GUEST_CR0, g.cr0)?;
        let w = put(hold, w, field::GUEST_CR3, g.cr3)?;
        let w = put(hold, w, field::GUEST_CR4, g.cr4)?;
        let w = put(hold, w, field::GUEST_DR7, g.dr7)?;
        let w = put(hold, w, field::GUEST_RSP, u.rsp)?;
        let w = put(hold, w, field::GUEST_RIP, g.rip)?;
        let w = put(hold, w, field::GUEST_RFLAGS, g.rflags)?;
        let w = put(hold, w, field::GUEST_GDTR_BASE, g.gdtr_base)?;
        let w = put(hold, w, field::GUEST_GDTR_LIMIT, g.gdtr_limit as u64)?;
        let w = put(hold, w, field::GUEST_IDTR_BASE, g.idtr_base)?;
        let w = put(hold, w, field::GUEST_IDTR_LIMIT, g.idtr_limit as u64)?;
        let w = put(hold, w, field::GUEST_DEBUGCTL, g.debugctl)?;
        let w = put(hold, w, field::GUEST_SYSENTER_CS, u.guest_sysenter_cs as u64)?;
        let w = put(hold, w, field::GUEST_SYSENTER_ESP, g.sysenter_esp)?;
        let w = put(hold, w, field::GUEST_SYSENTER_EIP, g.sysenter_eip)?;
        let w = put(hold, w, field::GUEST_PAT, g.pat)?;
        let w = put(hold, w, field::GUEST_EFER, g.efer)?;
        let w = put(hold, w, field::GUEST_ACTIVITY, g.activity as u64)?;
        let w = put(hold, w, field::GUEST_INTERRUPTIBILITY, g.interruptibility as u64)?;
        let w = put(hold, w, field::GUEST_PENDING_DEBUG, g.pending_debug)?;
        let w = put(hold, w, field::LINK_POINTER, g.link_pointer)?;
        let w = put(hold, w, field::GUEST_PDPTE0, g.pdpte0)?;
        let w = put(hold, w, field::GUEST_PDPTE1, g.pdpte1)?;
        let w = put(hold, w, field::GUEST_PDPTE2, g.pdpte2)?;
        let w = put(hold, w, field::GUEST_PDPTE3, g.pdpte3)?;
        let w = write_segment(hold, w, 0, &g.es)?;
        let w = write_segment(hold, w, 1, &g.cs)?;
        let w = write_segment(hold, w, 2, &g.ss)?;
        let w = write_segment(hold, w, 3, &g.ds)?;
        let w = write_segment(hold, w, 4, &g.fs)?;
        let w = write_segment(hold, w, 5, &g.gs)?;
        let w = write_segment(hold, w, 6, &g.ldtr)?;
        let w = write_segment(hold, w, 7, &g.tr)?;
        // With "enable XSAVES/XRSTORS", XSAVES and XRSTORS exit only for the components that both
        // IA32_XSS and the XSS-exiting bitmap enable (§27.6.20). The field exists only where that
        // control can be 1.
        if c.proc2 & 0x10_0000 != 0 {
            put(hold, w, field::XSS_EXIT_BITMAP, u.xss_exiting)
        } else {
            Ok(w)
        }
    }
}

/// The record of hv's writes of one shadow to the current VMCS (`Writes`), and the CPU's check for
/// which hv made them. One check makes one of these, and an entry uses it up (`Prepared`), since the
/// run after it changes the VMCS: so what an entry finds is what hv wrote last.
pub tracked struct Written<'a> {
    #[allow(dead_code)]
    writes: Writes,
    #[allow(dead_code)]
    check: Refreshed<'a>,
}

impl<'a> Written<'a> {
    /// The value of each field, by encoding.
    pub closed spec fn fields(self) -> Map<u32, u64> {
        self.writes.fields
    }

    /// The CPU's check of the tables that the guest runs on (T4).
    pub closed spec fn check(self) -> Refreshed<'a> {
        self.check
    }
}

/// Writes every field of `v` to the current VMCS, for the one entry that `check` buys, and returns
/// the record of what it holds then (`spec::holds`). The processor's record of the writes then
/// holds `v`'s controls where the entry reads them, as `hardware::machine::entry_ready` and
/// `interrupts_ready` do.
///
/// # Safety
///
/// As for `run`.
pub unsafe fn write_fields<'a>(
    hold: &mut Hold,
    v: &Vmcs,
    Tracked(check): Tracked<Refreshed<'a>>,
) -> (r: Result<Tracked<Written<'a>>, VmFail>)
    requires
        controls_modeled(v.checked.controls),
    ensures
        final(hold).spec_index() == old(hold).spec_index(),
        r is Ok ==> entry_ready(final(hold).spec_written()),
        r is Ok ==> written_controls(final(hold).spec_written()).pin == v.checked.controls.pin,
        r is Ok ==> written_controls(final(hold).spec_written()).proc1 == v.checked.controls.proc1,
        r matches Ok(n) ==> spec::holds(n@.fields(), *v) && n@.check() == check,
{
    let tracked begun = Writes::begin();
    // SAFETY: as the caller guarantees.
    let Tracked(writes) = unsafe { write_from(hold, Tracked(begun), v)? };
    proof {
        lemma_ready(hold.core.written(), v.checked.controls);
    }
    Ok(Tracked(Written { writes, check }))
}

/// Whether fields `w` hold controls `c` in each field that a VM entry requires written
/// (`hardware::machine::entry_ready`).
spec fn controls_held(w: Map<u32, u64>, c: VmcsControls) -> bool {
    &&& w.contains_key(field::PIN_CONTROLS) && w[field::PIN_CONTROLS] == c.pin as u64
    &&& w.contains_key(field::PROC_CONTROLS) && w[field::PROC_CONTROLS] == c.proc1 as u64
    &&& w.contains_key(field::PROC_CONTROLS2) && w[field::PROC_CONTROLS2] == c.proc2 as u64
    &&& w.contains_key(field::EXIT_CONTROLS) && w[field::EXIT_CONTROLS] == c.exit as u64
    &&& w.contains_key(field::ENTRY_CONTROLS) && w[field::ENTRY_CONTROLS] == c.entry as u64
    &&& w.contains_key(field::EPT_POINTER) && w[field::EPT_POINTER] == c.eptp
    &&& w.contains_key(field::EXIT_MSR_STORE_COUNT) && w[field::EXIT_MSR_STORE_COUNT]
        == c.exit_msr_store_count as u64
    &&& w.contains_key(field::EXIT_MSR_LOAD_COUNT) && w[field::EXIT_MSR_LOAD_COUNT]
        == c.exit_msr_load_count as u64
    &&& w.contains_key(field::ENTRY_MSR_LOAD_COUNT) && w[field::ENTRY_MSR_LOAD_COUNT]
        == c.entry_msr_load_count as u64
}

/// A write of control `c`'s fields that a VM entry requires written keeps each whole: each takes
/// the bits that its field holds (`field_mask`).
proof fn lemma_masks(c: VmcsControls)
    ensures
        c.pin as u64 & field_mask(field::PIN_CONTROLS) == c.pin as u64,
        c.proc1 as u64 & field_mask(field::PROC_CONTROLS) == c.proc1 as u64,
        c.proc2 as u64 & field_mask(field::PROC_CONTROLS2) == c.proc2 as u64,
        c.exit as u64 & field_mask(field::EXIT_CONTROLS) == c.exit as u64,
        c.entry as u64 & field_mask(field::ENTRY_CONTROLS) == c.entry as u64,
        c.eptp & field_mask(field::EPT_POINTER) == c.eptp,
        c.exit_msr_store_count as u64 & field_mask(field::EXIT_MSR_STORE_COUNT)
            == c.exit_msr_store_count as u64,
        c.exit_msr_load_count as u64 & field_mask(field::EXIT_MSR_LOAD_COUNT)
            == c.exit_msr_load_count as u64,
        c.entry_msr_load_count as u64 & field_mask(field::ENTRY_MSR_LOAD_COUNT)
            == c.entry_msr_load_count as u64,
{
    assert(field_mask(0x4000) == 0xffff_ffff) by (compute);
    assert(field_mask(0x4002) == 0xffff_ffff) by (compute);
    assert(field_mask(0x401e) == 0xffff_ffff) by (compute);
    assert(field_mask(0x400c) == 0xffff_ffff) by (compute);
    assert(field_mask(0x4012) == 0xffff_ffff) by (compute);
    assert(field_mask(0x201a) == 0xffff_ffff_ffff_ffff) by (compute);
    assert(field_mask(0x400e) == 0xffff_ffff) by (compute);
    assert(field_mask(0x4010) == 0xffff_ffff) by (compute);
    assert(field_mask(0x4014) == 0xffff_ffff) by (compute);
    assert(forall|x: u32| #[trigger] (x as u64 & 0xffff_ffff) == x as u64) by (bit_vector);
    let e = c.eptp;
    assert(e & 0xffff_ffff_ffff_ffff == e) by (bit_vector);
}

/// Fields that hold controls `c` where a VM entry requires them written, which are within the
/// model, are ready for the entry, and hold `c`'s pin-based and primary processor-based controls.
proof fn lemma_ready(w: Map<u32, u64>, c: VmcsControls)
    requires
        controls_held(w, c),
        controls_modeled(c),
    ensures
        entry_ready(w),
        written_controls(w).pin == c.pin,
        written_controls(w).proc1 == c.proc1,
{
    let d = written_controls(w);
    assert(d.pin == c.pin && d.proc1 == c.proc1 && d.proc2 == c.proc2);
    assert(d.exit == c.exit && d.entry == c.entry && d.eptp == c.eptp);
    assert(d.exit_msr_store_count == c.exit_msr_store_count);
    assert(d.exit_msr_load_count == c.exit_msr_load_count);
    assert(d.entry_msr_load_count == c.entry_msr_load_count);
}

} // verus!
