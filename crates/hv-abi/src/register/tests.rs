// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn pending_interruptions_encode_the_tlfs_fields() {
    let nmi = PendingInterruption::new(PendingInterruption::NMI, 2);
    assert_eq!(nmi.0, 0x0002_0005);
    assert!(nmi.is_pending());
    assert_eq!((nmi.kind(), nmi.vector()), (PendingInterruption::NMI, 2));
    let interrupt = PendingInterruption::new(PendingInterruption::EXTERNAL_INTERRUPT, 0x30);
    assert_eq!(interrupt.0, 0x0030_0001);
}
