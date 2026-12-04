// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn a_cpu_keeps_the_translations_of_the_vp_that_it_ran_last() {
    let mut cpu = Binding { cpu: 1, last: None };
    assert!(cpu.stale(7, None), "a CPU that ran no child");
    cpu.last = Some(7);
    assert!(!cpu.stale(7, Some(1)));
    assert!(cpu.stale(8, Some(1)), "another VP ran here last");
    assert!(cpu.stale(7, Some(2)), "the VP ran elsewhere since");
    assert!(cpu.stale(7, None), "the VP's registers were set");
}
