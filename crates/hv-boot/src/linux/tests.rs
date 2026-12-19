// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::string::ToString;

use super::NoRoot;

/// The line that hv logs when it can't boot the root kernel, whatever the reason.
#[test]
fn says_that_hv_runs_no_root() {
    let line = NoRoot("x").to_string();
    assert_eq!(line, "the root kernel can't boot: x; hv runs no root");
}
