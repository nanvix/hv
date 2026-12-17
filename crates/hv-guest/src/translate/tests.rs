// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::access::{Access, AccessKind};
use crate::testing::TestMemory;

const PG: u64 = 1 << 31;
const PAE: u64 = 1 << 5;
const LA57: u64 = 1 << 12;
const LME: u64 = 1 << 8;
const LA: u64 = 0x00a5_4321_9876_5432;
const FEATURES: Features = Features {
    maxphyaddr: 46,
    page_1g: true,
    pse36: true,
    amd: false,
};

fn regs(cr0: u64, cr4: u64, efer: u64) -> Regs {
    let pdptes = [0x5001; 4];
    Regs {
        cr0,
        cr3: 0x1000,
        cr4,
        efer,
        pdptes,
        pkru: 0,
        pkrs: 0,
    }
}

/// The outcome of translating `LA` with these registers when no guest memory is readable: every
/// paging mode fails at the address of the first entry it reads.
fn first_read(cr0: u64, cr4: u64, efer: u64) -> Result<Mapping, Fault> {
    walk(
        &TestMemory::unreadable(),
        &FEATURES,
        &regs(cr0, cr4, efer),
        LA,
    )
}

#[test]
fn paging_off_maps_the_32_bit_linear_address() {
    assert_eq!(first_read(0, PAE, LME), Ok(Mapping::Unpaged(0x9876_5432)));
}

#[test]
fn the_registers_select_the_paging_mode() {
    let pde_32 = (0x1000 + 4 * ((LA >> 22) & 0x3ff)) & !7;
    assert_eq!(first_read(PG, 0, LME), Err(Fault::Unreadable(pde_32)));
    let pde_pae = 0x5000 + 8 * ((LA >> 21) & 0x1ff);
    assert_eq!(first_read(PG, PAE, 0), Err(Fault::Unreadable(pde_pae)));
    let pml5e = 0x1000 + 8 * ((LA >> 48) & 0x1ff);
    assert_eq!(
        first_read(PG, PAE | LA57, LME),
        Err(Fault::Unreadable(pml5e))
    );
    assert_eq!(first_read(PG, PAE, LME), Err(Fault::NonCanonical));
    let canonical = LA & 0x0000_ffff_ffff_ffff;
    let pml4e = 0x1000 + 8 * ((canonical >> 39) & 0x1ff);
    let r = walk(
        &TestMemory::unreadable(),
        &FEATURES,
        &regs(PG, PAE, LME),
        canonical,
    );
    assert_eq!(r, Err(Fault::Unreadable(pml4e)));
}

#[test]
fn translate_gives_the_address_in_the_page_if_the_access_is_permitted() {
    let mut mem = TestMemory::default();
    let pde = 0x5000 + 8 * ((LA >> 21) & 0x1ff);
    mem.write(pde, 0x8_1220_0000 | (1 << 7) | 0b101);
    let translate_la = |regs: &Regs, kind| {
        let a = Access {
            kind,
            cpl3: true,
            implicit: false,
            ac: false,
        };
        translate(&mem, &FEATURES, regs, LA, &a)
    };
    let pae = regs(PG, PAE, 0);
    let gpa = 0x8_1220_0000 | (LA & 0x1f_ffff);
    assert_eq!(translate_la(&pae, AccessKind::Read), Ok(gpa));
    assert_eq!(translate_la(&pae, AccessKind::Write), Err(Fault::Denied));
    assert_eq!(
        translate_la(&regs(0, 0, 0), AccessKind::Write),
        Ok(0x9876_5432)
    );
}
