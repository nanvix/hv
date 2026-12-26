// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{isolate_with, siblings_possible};
use std::io;

#[test]
fn needs_no_cookie_where_the_cpus_have_no_smt_siblings_for_good() {
    // As sysfs writes them, with a newline.
    assert!(!siblings_possible(Some("notsupported\n")));
    assert!(!siblings_possible(Some("forceoff\n")));
    isolate_with(Some("notsupported\n"), || unreachable!("no cookie needed")).unwrap();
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

#[test]
fn creates_the_cookie_where_smt_siblings_may_run() {
    let mut created = false;
    isolate_with(Some("on\n"), || {
        created = true;
        Ok(())
    })
    .unwrap();
    assert!(created);
}

#[test]
fn stops_the_vmm_without_a_cookie_where_smt_siblings_may_run() {
    // As Linux answers with every sibling offline (`off`): no cookie without one online.
    let result = isolate_with(Some("off\n"), || {
        Err(io::Error::from_raw_os_error(libc::ENODEV))
    });
    assert!(result.is_err());
}
