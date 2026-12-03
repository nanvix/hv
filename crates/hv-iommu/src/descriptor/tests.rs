// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn encodes_hvs_descriptors() {
    assert_eq!(context_global(), Descriptor { lo: 0x11, hi: 0 });
    assert_eq!(iotlb_global(), Descriptor { lo: 0xd2, hi: 0 });
    assert_eq!(
        iotlb_domain(1),
        Descriptor {
            lo: 0x1_00e2,
            hi: 0
        }
    );
    assert_eq!(
        wait(0x1234_5678, 0xcafe),
        Descriptor {
            lo: 0xcafe_0000_0025,
            hi: 0x1234_5678
        }
    );
}
