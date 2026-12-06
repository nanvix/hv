// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_iommu::drhd::Drhd;
use hv_mm::region::{Region, RegionKind};
use hv_mm::table::build::Range;
use hv_mm::table::iommu::Unit;

use super::*;

/// QEMU's unit at 0xfed90000 (hv-iommu's fixtures), but with 4-KByte pages alone: CAP_REG.SSLPS
/// clear.
fn units() -> Vec<(Caps, VtdUnit)> {
    let unit = VtdUnit {
        base: 0xfed9_0000,
        cap: 0x80d2_008c_222f_0606 & !(0xf << 34),
        ecap: 0xf42,
        ver: 0x10,
        ..VtdUnit::default()
    };
    vec![(Caps::new(38, unit.ver, unit.cap, unit.ecap), unit)]
}

fn dmar() -> Dmar {
    Dmar {
        haw: 38,
        units: vec![Drhd {
            base: 0xfed9_0000,
            segment: 0,
            flags: 1,
        }],
        windows: vec![Unit {
            base: 0xfed9_0000,
            size: 0,
        }],
        rmrrs: Vec::new(),
        identity_end: 1 << 32,
    }
}

#[test]
fn builds_the_identity_domain_within_the_hosts_budget() {
    // RAM below 4 GiB, and a boot pool of 0x1000 frames at 16 MiB: the domain over the frames
    // below 4 GiB, with 4-KByte pages, takes some 0x800 tables.
    let regions = [Region {
        start: 0,
        pages: 1 << 20,
        kind: RegionKind::Ram,
    }];
    let hv = [Range {
        start: 0x1000,
        pages: 0x1000,
    }];
    let table = FrameTable::boot(&regions, 1 << 20, &hv, &[], &[]).unwrap();
    let check = |spare, budget| {
        let pool = Pool {
            start: 0x1000,
            spare,
        };
        within(Ok(&units()), &dmar(), &table, 1 << 20, pool, budget)
    };
    let Err(Fail::Unknown(why)) = check(0x1000, BUDGET) else {
        panic!("the pool spares the tables");
    };
    assert!(
        why.starts_with("VT-d's status words, queues, and tables take 0x8"),
        "{why}"
    );
    let Err(Fail::Refuse(None, Some(_))) = check(0x400, BUDGET) else {
        panic!("the pool runs out");
    };
    let Err(Fail::Unknown(why)) = check(0x1000, 0x100) else {
        panic!("the budget runs out first");
    };
    let budget = "the identity domain's tables take more than the replay's host budget of 0x100";
    assert!(why.starts_with(budget), "{why}");
}
