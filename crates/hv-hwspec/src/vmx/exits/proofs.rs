// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the layout of the MSR and I/O bitmaps.

use vstd::prelude::*;

use super::*;

verus! {

/// The four MSR bitmaps start at offsets 0, 400H, 800H, and C00H of the MSR-bitmap page.
pub proof fn lemma_msr_bitmap_offsets()
    ensures
        msr_bitmap_offset(0x10, false) == 0,
        msr_bitmap_offset(0xc000_0080, false) == 0x400,
        msr_bitmap_offset(0x10, true) == 0x800,
        msr_bitmap_offset(0xc000_0080, true) == 0xc00,
{
}

/// The bit of an MSR that the bitmaps cover lies in the 1-KByte bitmap for its range and kind of
/// access, so the four bitmaps tile the MSR-bitmap page.
pub proof fn lemma_msr_bit_in_bitmap(msr: u32, write: bool)
    requires
        msr_in_bitmaps(msr),
    ensures
        msr_bitmap_offset(msr, write) % 0x400 == 0,
        msr_bitmap_offset(msr, write) < 0x1000,
        (msr & 0x1fff) as u64 / 64 * 8 + 8 <= 0x400,
{
    assert(msr & 0x1fff <= 0x1fff) by (bit_vector);
}

/// The bit of every I/O port lies in its 4-KByte I/O bitmap.
pub proof fn lemma_io_bit_in_bitmap(port: u16)
    ensures
        port < 0x8000 ==> port as u64 / 64 * 8 + 8 <= 0x1000,
        port >= 0x8000 ==> (port - 0x8000) as u64 / 64 * 8 + 8 <= 0x1000,
{
}

/// A guest that writes CR4 without a VM exit reads back what it wrote: the masks and shadows
/// hide the bits that the host owns. The same holds for CR0 with a source that MOV to CR0 writes
/// unchanged; `cr::proofs::lemma_guest_cr0_reads_back` covers the other CR0 sources.
pub proof fn lemma_write_reads_back(mask: u64, shadow: u64, cr: u64, value: u64)
    requires
        !mov_to_cr_exits(mask, shadow, value),
    ensures
        guest_cr_read(mask, shadow, guest_cr_write(mask, cr, value)) == value,
{
    assert((value ^ shadow) & mask == 0 ==> (shadow & mask) | (((cr & mask) | (value & !mask))
        & !mask) == value) by (bit_vector);
}

/// A handler that completes an exiting write of `value` by setting the read shadow to `value`
/// and the register's bits outside the mask to `value`'s, while the bits under the mask keep
/// the host's values `owned`, makes the guest read back `value`. A handler that emulates MOV to
/// CR0 passes what that instruction writes, `cr::cr0_after_mov` of the source.
pub proof fn lemma_emulated_write_reads_back(mask: u64, owned: u64, value: u64)
    ensures
        guest_cr_read(mask, value, (owned & mask) | (value & !mask)) == value,
        !mov_to_cr_exits(mask, value, value),
{
    assert((value & mask) | (((owned & mask) | (value & !mask)) & !mask) == value) by (bit_vector);
    assert((value ^ value) & mask == 0) by (bit_vector);
}

/// Within `controls_modeled`, "VMCS shadowing", "enable PCONFIG", "enable VM functions", and
/// "activate tertiary controls" are 0. So VMREAD and VMWRITE always exit, and PCONFIG, VMFUNC,
/// RDMSRLIST, and WRMSRLIST raise #UD.
pub proof fn lemma_modeled_controls_off(c: VmcsControls)
    requires
        controls_modeled(c),
    ensures
        !c.vmcs_shadowing(),
        !c.enable_pconfig(),
        !c.enable_vmfunc(),
        !bit(c.proc1 as u64, 17),
{
    let p1 = c.proc1 as u64;
    let p2 = c.proc2_in_effect();
    assert(p2 & !0x4619_9ceeu64 == 0 ==> p2 & (1u64 << 13u64) == 0 && p2 & (1u64 << 14u64) == 0
        && p2 & (1u64 << 27u64) == 0) by (bit_vector);
    assert(p1 & !0xffd9_fffeu64 == 0 ==> p1 & (1u64 << 17u64) == 0) by (bit_vector);
}

/// With "enable ENCLS exiting" and an all-ones ENCLS-exiting bitmap, every leaf of ENCLS causes
/// a VM exit, so software in VMX non-root operation can't run any of them.
pub proof fn lemma_encls_all_exit(c: VmcsControls, xss_exiting: u64, eax: u32)
    requires
        c.encls_exiting(),
    ensures
        instruction_exits(c, xss_exiting, u64::MAX, Instruction::Encls { eax }),
{
    let i: u64 = if eax < 63 {
        eax as u64
    } else {
        63
    };
    assert(i < 64 ==> u64::MAX & (1u64 << i) != 0) by (bit_vector);
}

/// The SDM's two uses of the page-fault fields (§28.2): with mask and match 0, every exception exits
/// by its bit alone, page faults among them; with mask 0 and match FFFFFFFFH, a set bit 14 makes no
/// page fault exit.
pub proof fn lemma_page_fault_fields(bitmap: u32, vector: u64, error_code: u32)
    ensures
        exception_exits(
            ExceptionControls { bitmap, pf_error_code_mask: 0, pf_error_code_match: 0 },
            vector,
            error_code,
        ) == bit(bitmap as u64, vector),
        bit(bitmap as u64, 14) ==> !exception_exits(
            ExceptionControls { bitmap, pf_error_code_mask: 0, pf_error_code_match: 0xffff_ffff },
            14,
            error_code,
        ),
{
    assert(error_code & 0 == 0) by (bit_vector);
}

} // verus!
