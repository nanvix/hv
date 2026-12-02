// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::ffi::OsString;

use super::threads;

fn var(value: &str) -> Option<OsString> {
    Some(OsString::from(value))
}

#[test]
fn threads_come_from_the_flag_then_the_variable() {
    assert_eq!(threads(Some(2), var("5")).unwrap(), Some(2));
    assert_eq!(threads(Some(2), var("not a number")).unwrap(), Some(2));
    assert_eq!(threads(None, var("5")).unwrap(), Some(5));
}

#[test]
fn threads_default_to_verus_without_flag_or_variable() {
    assert_eq!(threads(None, None).unwrap(), None);
    assert_eq!(threads(None, var("")).unwrap(), None);
}

#[test]
fn threads_reject_a_variable_that_isnt_a_positive_integer() {
    for value in ["0", "-1", "four", "4.5", " 5"] {
        let error = threads(None, var(value)).unwrap_err().to_string();
        assert!(error.contains("HV_VERUS_THREADS"), "{value:?}: {error}");
    }
}
