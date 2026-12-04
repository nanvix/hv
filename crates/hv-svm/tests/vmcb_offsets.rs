// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMCB's layout in `vmcb` against APM Vol. 2 Appendix B. The tables here give each field's
//! offset and width a second time, apart from `vmcb`, so that a typo in either one shows: Table
//! B-1's for the control area, from the VMCB's start, and Table B-2's for the state save area, from
//! the area's start at 400h. The reserved areas are rows too, so that the layout has no gap. A
//! field that `vmcb` gains goes in its table.

use core::mem::{align_of, offset_of, size_of};

use hv_svm::vmcb::{Control, Save, Segment, Vmcb};

/// The width of the field that `field` takes, without an instance.
fn width<A, F>(_field: fn(&A) -> &F) -> usize {
    size_of::<F>()
}

/// A field's name, its offset and width in `vmcb`, and its offset and width in the table.
type Row = (&'static str, usize, usize, usize, usize);

macro_rules! row {
    ($area:ident, $field:ident, $offset:expr, $width:expr) => {
        (
            stringify!($field),
            offset_of!($area, $field),
            width(|area: &$area| &area.$field),
            $offset,
            $width,
        )
    };
}

/// Table B-1.
fn control() -> Vec<Row> {
    vec![
        row!(Control, intercept_cr, 0x000, 4),
        row!(Control, intercept_dr, 0x004, 4),
        row!(Control, intercept_exceptions, 0x008, 4),
        row!(Control, intercept_misc1, 0x00c, 4),
        row!(Control, intercept_misc2, 0x010, 4),
        row!(Control, intercept_misc3, 0x014, 4),
        row!(Control, reserved_018, 0x018, 0x24),
        row!(Control, pause_filter_threshold, 0x03c, 2),
        row!(Control, pause_filter_count, 0x03e, 2),
        row!(Control, iopm_base_pa, 0x040, 8),
        row!(Control, msrpm_base_pa, 0x048, 8),
        row!(Control, tsc_offset, 0x050, 8),
        row!(Control, guest_asid, 0x058, 4),
        row!(Control, tlb_control, 0x05c, 1),
        row!(Control, reserved_05d, 0x05d, 3),
        row!(Control, virtual_interrupt, 0x060, 8),
        row!(Control, interrupt_state, 0x068, 8),
        row!(Control, exit_code, 0x070, 8),
        row!(Control, exit_info1, 0x078, 8),
        row!(Control, exit_info2, 0x080, 8),
        row!(Control, exit_int_info, 0x088, 8),
        row!(Control, nested_control, 0x090, 8),
        row!(Control, avic_apic_bar, 0x098, 8),
        row!(Control, ghcb_gpa, 0x0a0, 8),
        row!(Control, event_injection, 0x0a8, 8),
        row!(Control, nested_cr3, 0x0b0, 8),
        row!(Control, virtualization_extensions, 0x0b8, 8),
        row!(Control, vmcb_clean, 0x0c0, 4),
        row!(Control, reserved_0c4, 0x0c4, 4),
        row!(Control, next_rip, 0x0c8, 8),
        row!(Control, bytes_fetched, 0x0d0, 1),
        row!(Control, guest_instruction_bytes, 0x0d1, 15),
        row!(Control, reserved_0e0, 0x0e0, 0x320),
    ]
}

/// Table B-2.
fn save() -> Vec<Row> {
    vec![
        row!(Save, es, 0x000, 16),
        row!(Save, cs, 0x010, 16),
        row!(Save, ss, 0x020, 16),
        row!(Save, ds, 0x030, 16),
        row!(Save, fs, 0x040, 16),
        row!(Save, gs, 0x050, 16),
        row!(Save, gdtr, 0x060, 16),
        row!(Save, ldtr, 0x070, 16),
        row!(Save, idtr, 0x080, 16),
        row!(Save, tr, 0x090, 16),
        row!(Save, reserved_0a0, 0x0a0, 0x2b),
        row!(Save, cpl, 0x0cb, 1),
        row!(Save, reserved_0cc, 0x0cc, 4),
        row!(Save, efer, 0x0d0, 8),
        row!(Save, reserved_0d8, 0x0d8, 0x70),
        row!(Save, cr4, 0x148, 8),
        row!(Save, cr3, 0x150, 8),
        row!(Save, cr0, 0x158, 8),
        row!(Save, dr7, 0x160, 8),
        row!(Save, dr6, 0x168, 8),
        row!(Save, rflags, 0x170, 8),
        row!(Save, rip, 0x178, 8),
        row!(Save, reserved_180, 0x180, 0x58),
        row!(Save, rsp, 0x1d8, 8),
        row!(Save, s_cet, 0x1e0, 8),
        row!(Save, ssp, 0x1e8, 8),
        row!(Save, isst_addr, 0x1f0, 8),
        row!(Save, rax, 0x1f8, 8),
        row!(Save, star, 0x200, 8),
        row!(Save, lstar, 0x208, 8),
        row!(Save, cstar, 0x210, 8),
        row!(Save, sfmask, 0x218, 8),
        row!(Save, kernel_gs_base, 0x220, 8),
        row!(Save, sysenter_cs, 0x228, 8),
        row!(Save, sysenter_esp, 0x230, 8),
        row!(Save, sysenter_eip, 0x238, 8),
        row!(Save, cr2, 0x240, 8),
        row!(Save, reserved_248, 0x248, 0x20),
        row!(Save, g_pat, 0x268, 8),
        row!(Save, dbgctl, 0x270, 8),
        row!(Save, br_from, 0x278, 8),
        row!(Save, br_to, 0x280, 8),
        row!(Save, last_excp_from, 0x288, 8),
        row!(Save, last_excp_to, 0x290, 8),
        row!(Save, reserved_298, 0x298, 0x48),
        row!(Save, spec_ctrl, 0x2e0, 8),
    ]
}

/// Checks that `rows` match their table, and that they tile the area from 0 to `size` without a
/// gap or an overlap.
fn check(rows: Vec<Row>, size: usize) {
    let mut end = 0;
    for (name, offset, width, table_offset, table_width) in rows {
        assert_eq!((offset, width), (table_offset, table_width), "{name}");
        assert_eq!(offset, end, "{name} doesn't follow the field before it");
        end = offset + width;
    }
    assert_eq!(end, size);
}

#[test]
fn the_control_area_matches_table_b1() {
    check(control(), size_of::<Control>());
    assert_eq!(size_of::<Control>(), 0x400);
}

#[test]
fn the_state_save_area_matches_table_b2() {
    check(save(), size_of::<Save>());
    let segment = vec![
        row!(Segment, selector, 0, 2),
        row!(Segment, attributes, 2, 2),
        row!(Segment, limit, 4, 4),
        row!(Segment, base, 8, 8),
    ];
    check(segment, size_of::<Segment>());
}

#[test]
fn the_vmcb_is_one_aligned_page_with_its_areas_at_000h_and_400h() {
    assert_eq!(offset_of!(Vmcb, control), 0);
    assert_eq!(offset_of!(Vmcb, save), 0x400);
    assert_eq!(offset_of!(Vmcb, reserved_6e8), 0x400 + size_of::<Save>());
    assert_eq!((size_of::<Vmcb>(), align_of::<Vmcb>()), (0x1000, 0x1000));
}
