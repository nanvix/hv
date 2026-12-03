// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::Ghost;

use crate::partition::tests::table;
use crate::ports::vps::{CpuidEntry, Vps};

#[test]
fn supported_cpuid_gives_nothing_in_the_hypervisor_leaves() {
    let t = table(4, 0);
    let mut results = [[u32::MAX; 4]; 4];
    t.get_supported_cpuid(&[(0, 0), (7, 1), (0x4000_0000, 0)], &mut results);
    assert_eq!(results, [[0; 4], [7, 1, 0, 0], [0; 4], [u32::MAX; 4]]);
}

/// XFEM's register name (hv-abi's `RegisterName::XFEM`).
const XFEM: u32 = 0x0004_0005;

/// Leaf 0Dh's subleaf 0, or every subleaf if not `exact`, with EAX `eax`: the XSAVE components
/// that a table enables.
fn xsave_leaf(exact: bool, eax: u32) -> CpuidEntry {
    CpuidEntry {
        leaf: 0xd,
        subleaf: 0,
        significant: exact,
        result: [eax, 0, 0, 0],
    }
}

#[test]
fn the_doubles_table_resets_xfem_when_the_xsave_components_change() {
    let mut t = table(4, 5);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    assert_eq!(
        t.create_vp(1, 0, [0x30, 0x31], Ghost::assume_new()).0,
        Ok(())
    );
    let entries = [xsave_leaf(false, 7)];
    assert_eq!(t.vps.set_cpuid(&mut t.frames, 1, 0, &entries), Ok(()));
    t.vps.set(1, 0, XFEM, 7);
    // The same components, now from the subleaf's own entry, keep XFEM.
    let entries = [xsave_leaf(true, 7)];
    assert_eq!(t.vps.set_cpuid(&mut t.frames, 1, 0, &entries), Ok(()));
    assert_eq!(t.vps.get(1, 0, XFEM), 7);
    // Fewer components reset it.
    let entries = [xsave_leaf(true, 3)];
    assert_eq!(t.vps.set_cpuid(&mut t.frames, 1, 0, &entries), Ok(()));
    assert_eq!(t.vps.get(1, 0, XFEM), 1);
}
