// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{BROADCAST, RootCpus};

#[test]
fn distinct_ids_with_parked_siblings_are_accepted() {
    let ids = [Some(0), None, Some(2), None, Some(0x10)];
    let cpus = RootCpus::new(&ids).expect("valid table");
    assert_eq!(cpus.ids(), &ids);
}

#[test]
fn an_empty_table_is_accepted() {
    assert!(RootCpus::new(&[]).is_some());
}

#[test]
fn a_shared_id_is_refused() {
    assert!(RootCpus::new(&[Some(4), None, Some(4)]).is_none());
    assert!(RootCpus::new(&[None, Some(7), Some(7)]).is_none());
}

#[test]
fn the_broadcast_id_is_refused() {
    assert!(RootCpus::new(&[Some(0), Some(BROADCAST)]).is_none());
}
