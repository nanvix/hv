// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use crate::partition::tests::table;

#[test]
fn supported_cpuid_gives_nothing_in_the_hypervisor_leaves() {
    let t = table(4, 0);
    let mut results = [[u32::MAX; 4]; 4];
    t.get_supported_cpuid(&[(0, 0), (7, 1), (0x4000_0000, 0)], &mut results);
    assert_eq!(results, [[0; 4], [7, 1, 0, 0], [0; 4], [u32::MAX; 4]]);
}
