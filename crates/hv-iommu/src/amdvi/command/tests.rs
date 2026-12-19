// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn each_command_has_its_opcode_and_fields() {
    // COMPLETION_WAIT (01h) with s set, its store address in bits 51:3 and its data in bytes 8-15.
    assert_eq!(
        completion_wait(0x000f_ffff_ffff_fff8, 0x1234),
        Command {
            lo: 0x100f_ffff_ffff_fff9,
            hi: 0x1234,
        }
    );
    // INVALIDATE_DEVTAB_ENTRY (02h) with the DeviceID in bits 15:0.
    assert_eq!(
        devtab(0xbeef),
        Command {
            lo: 0x2000_0000_0000_beef,
            hi: 0,
        }
    );
    // INVALIDATE_IOMMU_PAGES (03h) with the DomainID in bits 47:32, and S and PDE set.
    assert_eq!(
        domain_pages(1),
        Command {
            lo: 0x3000_0001_0000_0000,
            hi: 0x7fff_ffff_ffff_f003,
        }
    );
    // INVALIDATE_IOMMU_ALL (08h).
    assert_eq!(
        all(),
        Command {
            lo: 0x8000_0000_0000_0000,
            hi: 0,
        }
    );
}
