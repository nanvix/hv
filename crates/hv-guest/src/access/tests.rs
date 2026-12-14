// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::translation::{PageSize, Rights};

const WP: u64 = 1 << 16;
const SMEP: u64 = 1 << 20;
const SMAP: u64 = 1 << 21;
const PKE: u64 = 1 << 22;
const PKS: u64 = 1 << 24;
const NXE: u64 = 1 << 11;
const FEATURES: Features = Features {
    maxphyaddr: 46,
    page_1g: true,
    pse36: true,
    amd: false,
};
const W: u8 = 1;
const U: u8 = 2;
const XD: u8 = 4;

/// 4-level paging with these CR0 and CR4 bits and protection-key registers.
fn regs(cr0: u64, cr4: u64, pkru: u32, pkrs: u64) -> Regs {
    let (cr0, cr4, efer) = (cr0 | (1 << 31), cr4 | (1 << 5), NXE | (1 << 8));
    Regs {
        cr0,
        cr3: 0,
        cr4,
        efer,
        pdptes: [0; 4],
        pkru,
        pkrs,
    }
}

/// A translation with the rights in `flags` and protection key `pkey`.
fn page(flags: u8, pkey: u64) -> Translation {
    let (writable, user, execute_disable) = (flags & W != 0, flags & U != 0, flags & XD != 0);
    let rights = Rights {
        writable,
        user,
        execute_disable,
    };
    let (size, pat_index, global) = (PageSize::Size4K, 0, false);
    Translation {
        page: 0x5000,
        size,
        rights,
        pat_index,
        global,
        pkey,
    }
}

fn at(kind: AccessKind, cpl: u8, ac: bool) -> Access {
    Access {
        kind,
        cpl3: cpl == 3,
        implicit: false,
        ac,
    }
}

#[test]
fn accesses_are_permitted_as_the_rights_and_keys_say() {
    use AccessKind::{Execute, Read, Write};
    let implicit = Access {
        implicit: true,
        ..at(Read, 3, true)
    };
    let mut pae = regs(WP, PKE, 1 << 6, 0);
    pae.efer = NXE;
    let cases = [
        // U/S and R/W, with and without CR0.WP.
        (regs(WP, 0, 0, 0), page(U, 0), at(Read, 3, false), true),
        (regs(WP, 0, 0, 0), page(W, 0), at(Read, 3, false), false),
        (regs(WP, 0, 0, 0), page(U, 0), at(Write, 0, false), false),
        (regs(0, 0, 0, 0), page(0, 0), at(Write, 0, false), true),
        (regs(0, 0, 0, 0), page(U, 0), at(Write, 3, false), false),
        // XD, SMEP, and SMAP, which an explicit access with EFLAGS.AC = 1 overrides.
        (
            regs(WP, 0, 0, 0),
            page(W | U | XD, 0),
            at(Execute, 3, false),
            false,
        ),
        (
            regs(0, 0, 0, 0),
            page(W | U, 0),
            at(Execute, 0, false),
            true,
        ),
        (
            regs(0, SMEP, 0, 0),
            page(W | U, 0),
            at(Execute, 0, false),
            false,
        ),
        (
            regs(0, SMAP, 0, 0),
            page(W | U, 0),
            at(Read, 0, false),
            false,
        ),
        (regs(0, SMAP, 0, 0), page(W | U, 0), at(Read, 0, true), true),
        (regs(0, SMAP, 0, 0), page(W | U, 0), implicit, false),
        // The AD (bit 6) and WD (bit 7) bits of key 3, in PKRU and in IA32_PKRS.
        (
            regs(WP, PKE, 1 << 6, 0),
            page(W | U, 3),
            at(Read, 3, false),
            false,
        ),
        (
            regs(WP, PKE, 1 << 6, 0),
            page(W | U, 3),
            at(Execute, 3, false),
            true,
        ),
        (
            regs(0, PKE, 1 << 7, 0),
            page(W | U, 3),
            at(Write, 3, false),
            false,
        ),
        (
            regs(0, PKE, 1 << 7, 0),
            page(W | U, 3),
            at(Write, 0, false),
            true,
        ),
        (
            regs(WP, PKE, 1 << 7, 0),
            page(W | U, 3),
            at(Write, 0, false),
            false,
        ),
        (
            regs(WP, PKE, 1 << 6, 0),
            page(W, 3),
            at(Read, 0, false),
            true,
        ),
        (
            regs(WP, PKS, 0, 1 << 6),
            page(W, 3),
            at(Read, 0, false),
            false,
        ),
        // PAE paging has no protection keys.
        (pae, page(W | U, 3), at(Read, 3, false), true),
    ];
    for (i, (regs, t, a, expected)) in cases.into_iter().enumerate() {
        assert_eq!(permitted(&FEATURES, &regs, &t, &a), expected, "case {i}");
    }
}
