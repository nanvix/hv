// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::vec::Vec;

use super::*;
use crate::doubles::vps::{HIDDEN_LEAF, XMM0, reset_state};
use crate::partition::tests::{Table, table};

/// An entry for leaf `leaf`, for subleaf `subleaf` if there's one, whose EAX is `eax`.
fn entry(leaf: u32, subleaf: Option<u32>, eax: u32) -> CpuidEntry {
    CpuidEntry {
        leaf,
        subleaf: subleaf.unwrap_or(0),
        significant: subleaf.is_some(),
        result: [eax, 0, 0, 0],
    }
}

fn set_vp_cpuid(t: &mut Table, p: u64, index: u32, entries: &[CpuidEntry]) -> Result<(), Error> {
    t.set_vp_cpuid(p, index, entries, Ghost::assume_new()).0
}

/// A table with child 1 in setup and its VP 0, whose pool has `pool` frames left.
fn vp(pool: u64) -> Table {
    let mut t = table(4, pool + 4);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    let created = t.create_vp(1, 0, [0x30, 0x31], Ghost::assume_new());
    assert_eq!(created.0, Ok(()));
    t
}

/// VP 0's CPUID table: each key, with the result's EAX.
fn table_of(t: &Table) -> Vec<((u32, Option<u32>), u32)> {
    match t.vps.cpuid.get(&(1, 0)) {
        Some(table) => table
            .iter()
            .map(|(&key, result)| (key, result[0]))
            .collect(),
        None => Vec::new(),
    }
}

#[test]
fn supported_cpuid_gives_nothing_in_the_hypervisor_leaves() {
    let t = vp(0);
    let mut results = [[u32::MAX; 4]; 4];
    t.get_supported_cpuid(&[(0, 0), (7, 1), (0x4000_0000, 0)], &mut results);
    assert_eq!(results, [[0; 4], [7, 1, 0, 0], [0; 4], [u32::MAX; 4]]);
}

#[test]
fn entries_merge_into_the_vps_table() {
    let mut t = vp(1);
    let first = [entry(1, None, 1), entry(7, Some(0), 2)];
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &first), Ok(()));
    // The VMM's hypervisor leaves take any results.
    let second = [
        entry(1, None, 3),
        entry(7, Some(1), 4),
        entry(0x4000_0000, None, 5),
    ];
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &second), Ok(()));
    assert_eq!(
        table_of(&t),
        [
            ((1, None), 3),
            ((7, Some(0)), 2),
            ((7, Some(1)), 4),
            ((0x4000_0000, None), 5)
        ]
    );
}

#[test]
fn a_table_that_finds_no_pool_frame_changes_nothing() {
    let mut t = vp(0);
    assert_eq!(
        set_vp_cpuid(&mut t, 1, 0, &[entry(1, None, 1)]),
        Err(Error::InsufficientMemory)
    );
    assert!(table_of(&t).is_empty());
}

#[test]
fn entries_refuse_features_that_hv_cannot_virtualize() {
    let mut t = vp(1);
    let hidden = [entry(1, None, 1), entry(HIDDEN_LEAF, None, 0)];
    assert_eq!(
        set_vp_cpuid(&mut t, 1, 0, &hidden),
        Err(Error::Invalid(Reason::Cpuid))
    );
    // AMX's tile data (XTILEDATA), an XSAVE component that hv doesn't switch.
    assert_eq!(
        set_vp_cpuid(&mut t, 1, 0, &[entry(0xd, Some(0), 1 << 18)]),
        Err(Error::Invalid(Reason::CpuidXsave))
    );
    assert!(table_of(&t).is_empty());
}

/// An entry for leaf 7's subleaf 0 that reports protection keys (CPUID.(07H,0):ECX.PKU).
fn pku() -> CpuidEntry {
    CpuidEntry {
        leaf: 7,
        subleaf: 0,
        significant: true,
        result: [0, 0, 1 << 3, 0],
    }
}

#[test]
fn a_table_with_protection_keys_has_the_pkru_component() {
    let mut t = vp(1);
    let refused = Err(Error::Invalid(Reason::CpuidXsave));
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &[pku()]), refused);
    assert!(table_of(&t).is_empty());
    // XSAVE's PKRU component, component 9, in the same call, or already in the table.
    let pkru = entry(0xd, Some(0), 1 << 9 | 3);
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &[pku(), pkru]), Ok(()));
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &[pku()]), Ok(()));
    // A later call can't drop the component while the table reports protection keys.
    let dropped = [entry(0xd, Some(0), 3)];
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &dropped), refused);
    assert_eq!(
        table_of(&t),
        [((7, Some(0)), 0), ((0xd, Some(0)), 1 << 9 | 3)]
    );
    let without_pku = CpuidEntry {
        result: [0; 4],
        ..pku()
    };
    assert_eq!(
        set_vp_cpuid(&mut t, 1, 0, &[without_pku, dropped[0]]),
        Ok(())
    );
}

#[test]
fn tables_are_set_while_a_child_is_in_setup() {
    let mut t = vp(1);
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            set_vp_cpuid(&mut t, p, 0, &[]),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    for index in [1, MAX_VPS, u32::MAX] {
        assert_eq!(
            set_vp_cpuid(&mut t, 1, index, &[]),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    assert_eq!(
        set_vp_cpuid(&mut t, 1, 0, &[entry(1, None, 1)]),
        Err(Error::Invalid(Reason::State))
    );
    assert!(table_of(&t).is_empty());
}

/// XFEM's register name (hv-abi's `RegisterName::XFEM`).
const XFEM: u32 = 0x0004_0005;

#[test]
fn a_change_in_the_xsave_components_resets_xfem_and_the_rest_of_the_xsave_state() {
    let mut t = vp(1);
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &[entry(0xd, None, 7)]), Ok(()));
    t.vps.set(1, 0, XFEM, 7);
    t.vps.set(1, 0, XMM0, 3);
    t.vps.states.insert((1, 0), reset_state());
    // The same components, now from the subleaf's own entry, keep XFEM and the state.
    let same = [entry(0xd, Some(0), 7)];
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &same), Ok(()));
    assert_eq!(t.vps.get(1, 0, XFEM), 7);
    assert!(t.vps.states.contains_key(&(1, 0)));
    // Fewer components reset them, but not the XMM registers.
    let fewer = [entry(0xd, Some(0), 3)];
    assert_eq!(set_vp_cpuid(&mut t, 1, 0, &fewer), Ok(()));
    assert_eq!(t.vps.get(1, 0, XFEM), 1);
    assert!(!t.vps.states.contains_key(&(1, 0)));
    assert_eq!(t.vps.get(1, 0, XMM0), 3);
}
