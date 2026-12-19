// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::siblings_possible;

#[test]
fn needs_no_cookie_where_the_cpus_have_no_smt_siblings_for_good() {
    // As sysfs writes them, with a newline.
    assert!(!siblings_possible(Some("notsupported\n")));
    assert!(!siblings_possible(Some("forceoff\n")));
}

#[test]
fn needs_a_cookie_where_smt_siblings_may_run() {
    // SMT off can be turned back on, and an architecture without SMT control may still have
    // siblings, as may a CPU with a number of threads per core instead of `on`.
    for control in ["on\n", "off\n", "notimplemented\n", "2\n"] {
        assert!(siblings_possible(Some(control)), "{control:?}");
    }
    // A control that hvctl can't read tells it nothing.
    assert!(siblings_possible(None));
}
