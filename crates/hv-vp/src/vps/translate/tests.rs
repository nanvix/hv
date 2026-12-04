// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TranslateGva's walk over a test memory, in each paging mode, with each result code.

use alloc::collections::{BTreeMap, BTreeSet};

use hv_abi_verus::event::{translate_flags as check, translate_result as code};
use hv_guest::memo::RawReader;
use hv_guest::regs::Features;

use super::*;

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

#[test]
fn a_dirty_field_replaces_the_vp_s_own() {
    let dirty = [(name::RFLAGS.0, 0x40002), (name::SS.0, 0xf3u128 << 112)];
    assert_eq!(dirty_value(&dirty, name::SS.0), Some(0xf3 << 112));
    assert_eq!(dirty_value(&dirty, name::RFLAGS.0), Some(0x40002));
    assert_eq!(dirty_value(&dirty[..1], name::SS.0), None);
}
