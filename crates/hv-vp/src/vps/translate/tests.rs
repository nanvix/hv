// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TranslateGva's walk over a test memory, in each paging mode, with each result code, and the
//! registers that it takes from a VP's record.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use hv_abi_verus::event::{translate_flags as check, translate_result as code};
use hv_guest::memo::RawReader;
use hv_guest::regs::Features;
use hv_virt::caps::Intercepts;
use hv_virt::event::{Interruptibility, Plan};
use hv_virt::guest::{Activity, Fixed, Owned, Reg, Segment};
use vstd::prelude::Tracked;
use vstd::raw_ptr::PointsTo;

use super::*;
use crate::mitigation::tests::vendor;

/// A child's memory that holds the words written to it and 0 elsewhere, in the guest frames that
/// its address space maps, some of which it may not read.
#[derive(Default)]
struct Memory {
    words: BTreeMap<u64, u64>,
    mapped: BTreeSet<u64>,
    unreadable: BTreeSet<u64>,
}

impl Memory {
    /// Writes the 8-byte word at `gpa`, whose frame the space then maps.
    fn write(&mut self, gpa: u64, value: u64) {
        self.mapped.insert(gpa >> 12);
        self.words.insert(gpa, value);
    }

    /// Writes the 4-byte entry at `gpa`, which is 4-byte aligned, as 32-bit paging reads it: half
    /// of the 8-byte word that holds it.
    fn write32(&mut self, gpa: u64, value: u32) {
        self.mapped.insert(gpa >> 12);
        let word = self.words.entry(gpa & !7).or_insert(0);
        let shift = (gpa & 4) * 8;
        *word = (*word & !(0xffff_ffff << shift)) | ((value as u64) << shift);
    }
}

impl RawReader for Memory {
    fn read(&self, gpa: u64) -> Option<u64> {
        assert_eq!(gpa & 7, 0);
        let frame = gpa >> 12;
        (self.mapped.contains(&frame) && !self.unreadable.contains(&frame))
            .then(|| self.words.get(&gpa).copied().unwrap_or(0))
    }
}

impl ChildMemory for Memory {
    fn mapped(&self, gpa: u64) -> bool {
        self.mapped.contains(&(gpa >> 12))
    }
}

const FEATURES: Features = Features {
    maxphyaddr: 46,
    page_1g: true,
    pse36: true,
    amd: false,
};

/// The features of `FEATURES` on AMD's CPUs.
const AMD: Features = Features {
    amd: true,
    ..FEATURES
};

/// Paging-structure entries' present, writable, user, and execute-disable flags.
const P: u64 = 1;
const RW: u64 = 1 << 1;
const US: u64 = 1 << 2;
const XD: u64 = 1 << 63;

/// The guest-virtual page that the tests translate.
const PAGE: u64 = 0x7_0123;

/// A VP in 4-level paging, at CPL `cpl`, with CR0.WP and IA32_EFER.NXE set, whose PML4 is at
/// 0x1000.
fn long_mode(cpl: u64) -> VpRegs {
    VpRegs {
        cr0: 0x8001_0011,
        cr3: 0x1000,
        cr4: 1 << 5,
        efer: 0xd00,
        ss: 0x93 | (cpl << 5),
        rflags: 0x2,
        pkru: 0,
    }
}

/// 4-level tables at 0x1000 to 0x4000 that map guest-virtual page `PAGE` to guest-physical page
/// 0xabc with the leaf's flags `leaf`, through entries that permit every access.
fn tables(leaf: u64) -> Memory {
    let mut m = Memory::default();
    let index = |level: u64| (PAGE >> (9 * level)) & 0x1ff;
    m.write(0x1000 + 8 * index(3), 0x2000 | P | RW | US);
    m.write(0x2000 + 8 * index(2), 0x3000 | P | RW | US);
    m.write(0x3000 + 8 * index(1), 0x4000 | P | RW | US);
    m.write(0x4000 + 8 * index(0), 0xa_bc000 | leaf);
    m
}

#[test]
fn a_mapped_page_translates_to_its_guest_physical_page() {
    let m = tables(P | RW | US);
    assert_eq!(
        translate_gva(&FEATURES, &m, &long_mode(0), PAGE, 0),
        (code::SUCCESS.0, 0xabc)
    );
    assert_eq!(
        translate_gva(&FEATURES, &m, &long_mode(0), PAGE + 1, 0),
        (code::PAGE_NOT_PRESENT.0, 0)
    );
}

#[test]
fn a_mapped_page_translates_in_32_bit_paging() {
    // CR0.PG without CR4.PAE: a page directory at CR3's 0x1000 and a page table at 0x2000, whose
    // 4-byte entries for `PAGE` lie at 0x1700 and 0x248c.
    let vp = VpRegs {
        cr4: 0,
        efer: 0,
        ..long_mode(0)
    };
    let la = PAGE << 12;
    let mut m = Memory::default();
    m.write32(0x1000 + 4 * (la >> 22), 0x2000 | (P | RW | US) as u32);
    m.write32(
        0x2000 + 4 * ((la >> 12) & 0x3ff),
        0xab_c000 | (P | RW | US) as u32,
    );
    assert_eq!(
        translate_gva(&FEATURES, &m, &vp, PAGE, 0),
        (code::SUCCESS.0, 0xabc)
    );
    assert_eq!(
        translate_gva(&FEATURES, &m, &vp, PAGE + 1, 0),
        (code::PAGE_NOT_PRESENT.0, 0)
    );
}

#[test]
fn a_mapped_page_translates_in_5_level_paging() {
    // CR4.LA57: a PML5 at CR3's 0x1000, whose entry 1 maps the page, so a 4-level walk, which
    // would read entry 0 of a PML4 there, can't translate it.
    let vp = VpRegs {
        cr4: (1 << 5) | (1 << 12),
        ..long_mode(0)
    };
    let page = (1 << 36) | PAGE;
    let index = |level: u64| (page >> (9 * level)) & 0x1ff;
    assert_eq!(index(4), 1);
    let mut m = Memory::default();
    m.write(0x1000 + 8 * index(4), 0x2000 | P | RW | US);
    m.write(0x2000 + 8 * index(3), 0x3000 | P | RW | US);
    m.write(0x3000 + 8 * index(2), 0x4000 | P | RW | US);
    m.write(0x4000 + 8 * index(1), 0x5000 | P | RW | US);
    m.write(0x5000 + 8 * index(0), 0xa_bc000 | P | RW | US);
    assert_eq!(
        translate_gva(&FEATURES, &m, &vp, page, 0),
        (code::SUCCESS.0, 0xabc)
    );
    let four_level = VpRegs { cr4: 1 << 5, ..vp };
    assert_ne!(
        translate_gva(&FEATURES, &m, &four_level, page, 0).0,
        code::SUCCESS.0
    );
}

#[test]
fn without_paging_a_page_is_its_low_32_bits() {
    let vp = VpRegs {
        cr0: 0x11,
        ..long_mode(0)
    };
    let m = Memory::default();
    assert_eq!(
        translate_gva(&FEATURES, &m, &vp, 0x12_3456, 0),
        (code::SUCCESS.0, 0x2_3456)
    );
}

#[test]
fn a_page_past_52_bits_is_not_present() {
    let m = tables(P | RW | US);
    let r = translate_gva(&FEATURES, &m, &long_mode(0), 1 << 52, 0);
    assert_eq!(r, (code::PAGE_NOT_PRESENT.0, 0));
}

#[test]
fn a_reserved_bit_fails_the_walk() {
    let m = tables(P | RW | US | (1 << 50));
    let r = translate_gva(&FEATURES, &m, &long_mode(0), PAGE, 0);
    assert_eq!(r, (code::INVALID_PAGE_TABLE_FLAGS.0, 0));
}

#[test]
fn amds_cpus_reserve_bit_8_of_the_pml4e_and_the_pml5e() {
    const G: u64 = 1 << 8;
    let success = (code::SUCCESS.0, 0xabc);
    let invalid = (code::INVALID_PAGE_TABLE_FLAGS.0, 0);
    // `tables`' PML4E for `PAGE`, and the PDPTE and the PDE below it, each with bit 8 set.
    let entry = |table: u64, level: u64| table + 8 * ((PAGE >> (9 * level)) & 0x1ff);
    for (at, next, on_amd) in [
        (entry(0x1000, 3), 0x2000, invalid),
        (entry(0x2000, 2), 0x3000, success),
        (entry(0x3000, 1), 0x4000, success),
    ] {
        let mut m = tables(P | RW | US);
        m.write(at, next | P | RW | US | G);
        assert_eq!(translate_gva(&AMD, &m, &long_mode(0), PAGE, 0), on_amd);
        assert_eq!(
            translate_gva(&FEATURES, &m, &long_mode(0), PAGE, 0),
            success
        );
    }
    // With CR4.LA57, a PML5E at CR3's 0x5000 above those tables.
    let five_level = VpRegs {
        cr3: 0x5000,
        cr4: (1 << 5) | (1 << 12),
        ..long_mode(0)
    };
    let mut m = tables(P | RW | US);
    m.write(0x5000, 0x1000 | P | RW | US | G);
    assert_eq!(translate_gva(&AMD, &m, &five_level, PAGE, 0), invalid);
    assert_eq!(translate_gva(&FEATURES, &m, &five_level, PAGE, 0), success);
}

#[test]
fn amds_and_hygons_vendor_strings_select_amds_paging() {
    for (name, amd) in [
        (b"AuthenticAMD", true),
        (b"HygonGenuine", true),
        (b"GenuineIntel", false),
    ] {
        let [ebx, edx, ecx] = vendor(name);
        assert_eq!(amd_vendor(ebx, edx, ecx), amd, "{}", name.escape_ascii());
    }
}

#[test]
fn an_entry_that_cant_be_read_tells_unmapped_from_unreadable() {
    let mut m = tables(P | RW | US);
    m.unreadable.insert(0x3);
    let r = translate_gva(&FEATURES, &m, &long_mode(0), PAGE, 0);
    assert_eq!(r, (code::GPA_NO_READ_ACCESS.0, 0));
    m.mapped.remove(&0x3);
    assert_eq!(
        translate_gva(&FEATURES, &m, &long_mode(0), PAGE, 0),
        (code::GPA_UNMAPPED.0, 0)
    );
}

#[test]
fn the_checks_follow_the_access_mode_and_the_rights() {
    let user = tables(P | US);
    let supervisor = tables(P | RW | XD);
    let read = check::VALIDATE_READ.0;
    let write = check::VALIDATE_WRITE.0;
    let execute = check::VALIDATE_EXECUTE.0;
    let success = (code::SUCCESS.0, 0xabc);
    let violation = (code::PRIVILEGE_VIOLATION.0, 0);
    // A read-only page refuses writes, even at CPL 0, since CR0.WP is set.
    assert_eq!(
        translate_gva(&FEATURES, &user, &long_mode(3), PAGE, read),
        success
    );
    assert_eq!(
        translate_gva(&FEATURES, &user, &long_mode(3), PAGE, read | write),
        violation
    );
    assert_eq!(
        translate_gva(&FEATURES, &user, &long_mode(0), PAGE, write),
        violation
    );
    // A supervisor page refuses CPL 3, and an execute-disable page refuses fetches.
    assert_eq!(
        translate_gva(&FEATURES, &supervisor, &long_mode(3), PAGE, read),
        violation
    );
    assert_eq!(
        translate_gva(&FEATURES, &supervisor, &long_mode(0), PAGE, read | write),
        success
    );
    assert_eq!(
        translate_gva(&FEATURES, &supervisor, &long_mode(0), PAGE, execute),
        violation
    );
    // Privilege exempt makes the access a supervisor one.
    let exempt = read | check::PRIVILEGE_EXEMPT.0;
    assert_eq!(
        translate_gva(&FEATURES, &supervisor, &long_mode(3), PAGE, exempt),
        success
    );
}

#[test]
fn smap_follows_rflags_ac_unless_exempt() {
    let m = tables(P | RW | US);
    let smap = VpRegs {
        cr4: (1 << 5) | (1 << 21),
        ..long_mode(0)
    };
    let ac = VpRegs {
        rflags: 0x2 | (1 << 18),
        ..smap
    };
    let read = check::VALIDATE_READ.0;
    let success = (code::SUCCESS.0, 0xabc);
    assert_eq!(
        translate_gva(&FEATURES, &m, &smap, PAGE, read),
        (code::PRIVILEGE_VIOLATION.0, 0)
    );
    assert_eq!(translate_gva(&FEATURES, &m, &ac, PAGE, read), success);
    let exempt = read | check::PRIVILEGE_EXEMPT.0;
    assert_eq!(translate_gva(&FEATURES, &m, &smap, PAGE, exempt), success);
}

#[test]
fn pae_paging_reads_the_pdptes_from_the_table_that_cr3_locates() {
    // PDPTE 0 at CR3's 0x5020, a page directory at 0x6000, and a page table at 0x7000.
    let vp = VpRegs {
        cr3: 0x5020,
        efer: 0,
        ..long_mode(0)
    };
    let mut m = Memory::default();
    m.write(0x5020, 0x6000 | P);
    m.write(0x6000, 0x7000 | P | RW | US);
    m.write(0x7000 + 8 * 3, 0xa_bc000 | P | RW | US);
    assert_eq!(
        translate_gva(&FEATURES, &m, &vp, 3, 0),
        (code::SUCCESS.0, 0xabc)
    );
    m.mapped.remove(&0x5);
    assert_eq!(
        translate_gva(&FEATURES, &m, &vp, 3, 0),
        (code::GPA_UNMAPPED.0, 0)
    );
}

#[test]
fn pae_paging_refuses_the_pdptes_that_mov_to_cr3_refuses() {
    // As above, PDPTE 0 maps page 3; then present PDPTE 1 sets bit 1, which PDPTEs reserve.
    let vp = VpRegs {
        cr3: 0x5020,
        efer: 0,
        ..long_mode(0)
    };
    let mut m = Memory::default();
    m.write(0x5020, 0x6000 | P);
    m.write(0x6000, 0x7000 | P | RW | US);
    m.write(0x7000 + 8 * 3, 0xa_bc000 | P | RW | US);
    m.write(0x5028, 0x8000 | P | RW);
    assert_eq!(
        translate_gva(&FEATURES, &m, &vp, 3, 0),
        (code::INVALID_PAGE_TABLE_FLAGS.0, 0)
    );
    m.write(0x5028, 0x8000 | P);
    assert_eq!(
        translate_gva(&FEATURES, &m, &vp, 3, 0),
        (code::SUCCESS.0, 0xabc)
    );
}

/// A control block that holds the registers written to it, and hv's ownership of CR0's and CR4's
/// bits.
pub(crate) struct Block {
    pub(crate) regs: Vec<(Reg, u64)>,
    pub(crate) owned: (Owned, Owned),
}

impl ControlBlock for Block {
    type Filter = ();

    fn fixed() -> Fixed {
        Fixed {
            cr0: 0x20,
            cr4: 0x2000,
            efer: 0,
        }
    }

    fn syscall_in_block() -> bool {
        false
    }

    fn reg(&self, r: Reg) -> u64 {
        self.regs.iter().find(|e| e.0 == r).map_or(0, |e| e.1)
    }

    fn set_reg(&mut self, r: Reg, v: u64) {
        self.regs.retain(|e| e.0 != r);
        self.regs.push((r, v));
    }

    fn activity(&self) -> Activity {
        Activity::Active
    }

    fn set_activity(&mut self, _: Activity) {}

    fn interruptibility(&self) -> Interruptibility {
        Interruptibility {
            interrupt_flag: false,
            shadow: false,
            nmi_blocked: false,
        }
    }

    fn set_blocking(&mut self, _: bool, _: bool) {}

    fn set_plan(&mut self, _: Plan) {}

    fn set_intercepts(&mut self, _: Intercepts) {}

    fn set_filter(&mut self, _: &()) {}

    fn cr_ownership(&self) -> (Owned, Owned) {
        self.owned
    }

    fn set_cr_ownership(&mut self, cr0: Owned, cr4: Owned) {
        self.owned = (cr0, cr4);
    }

    fn set_timer(&mut self, _: Option<u64>) {}

    fn nested_root(&self) -> u64 {
        0
    }

    fn vp_tag(&self) -> u64 {
        0
    }

    fn set_translation(&mut self, _: u64, _: u64) {}

    fn set_tsc_offset(&mut self, _: u64) {}
}

/// Test records, whose areas the paging registers' reads don't touch.
struct Heap;

impl Records<Record<Block>> for Heap {
    fn exec_page<T>(frame: u64) -> *mut T {
        frame as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

#[test]
fn a_dirty_field_replaces_the_vp_s_own() {
    let dirty = [(name::RFLAGS.0, 0x40002), (name::SS.0, 0xf3u128 << 112)];
    assert_eq!(dirty_value(&dirty, name::SS.0), Some(0xf3 << 112));
    assert_eq!(dirty_value(&dirty, name::RFLAGS.0), Some(0x40002));
    assert_eq!(dirty_value(&dirty[..1], name::SS.0), None);
}

#[test]
fn a_vps_paging_registers_come_from_its_record_or_the_dirty_fields() {
    // hv owns CR0.NE and CR4.VMXE, which the VP reads from their shadows, here clear.
    let clear = |mask| Owned { mask, shadow: 0 };
    let mut block = Block {
        regs: Vec::new(),
        owned: (clear(0x20), clear(0x2000)),
    };
    for (r, v) in [
        (Reg::Cr0, 0x8001_0031),
        (Reg::Cr3, 0x1000),
        (Reg::Cr4, 0x2020),
        (Reg::Efer, 0xd00),
        (Reg::Rflags, 0x2),
        (Reg::Attributes(Segment::Ss), 0x93),
    ] {
        block.set_reg(r, v);
    }
    let rec = Record::new(
        block,
        Tracked::assume_new(),
        [0; 2],
        0,
        Tracked::assume_new(),
        0,
        Tracked::assume_new(),
        false,
    );
    let own = VpRegs {
        cr0: 0x8001_0011,
        cr3: 0x1000,
        cr4: 0x20,
        efer: 0xd00,
        ss: 0x93,
        rflags: 0x2,
        pkru: 0x55,
    };
    assert_eq!(VpRegs::of::<Block, Heap>(&rec, 0x55, &[]), own);
    // RFLAGS and SS from the dirty fields, the last pair for a register winning, and the rest from
    // the record.
    let dirty = [
        (name::RFLAGS.0, 0x202),
        (name::SS.0, 0xf3u128 << 112),
        (name::RFLAGS.0, 0x4_0202),
    ];
    let vp = VpRegs::of::<Block, Heap>(&rec, 0x55, &dirty);
    assert_eq!(
        vp,
        VpRegs {
            rflags: 0x4_0202,
            ss: 0xf3,
            ..own
        }
    );
}
