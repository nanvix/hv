// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Started, offline_root};

const ROOT_ONLINE: Started = Started {
    root: true,
    online: true,
};
const ROOT_OFFLINE: Started = Started {
    root: true,
    online: false,
};
const SIBLING_ONLINE: Started = Started {
    root: false,
    online: true,
};
const SIBLING_OFFLINE: Started = Started {
    root: false,
    online: false,
};

/// hv starts where every CPU that runs a root vCPU came online, whether or not the SMT siblings
/// did.
#[test]
fn starts_when_every_root_cpu_is_online() {
    assert_eq!(offline_root(&[ROOT_ONLINE]), None);
    assert_eq!(
        offline_root(&[ROOT_ONLINE, ROOT_ONLINE, SIBLING_OFFLINE, SIBLING_ONLINE]),
        None
    );
}

/// hv refuses to start where a CPU that runs a root vCPU stayed offline, and names the first one,
/// past any sibling that stayed offline too.
#[test]
fn refuses_when_a_root_cpu_stays_offline() {
    assert_eq!(offline_root(&[ROOT_ONLINE, ROOT_OFFLINE]), Some(1));
    assert_eq!(
        offline_root(&[
            ROOT_ONLINE,
            ROOT_ONLINE,
            ROOT_OFFLINE,
            ROOT_OFFLINE,
            SIBLING_OFFLINE
        ]),
        Some(2)
    );
    assert_eq!(
        offline_root(&[SIBLING_OFFLINE, ROOT_ONLINE, ROOT_OFFLINE]),
        Some(2)
    );
}
