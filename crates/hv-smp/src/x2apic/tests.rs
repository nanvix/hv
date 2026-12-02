// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{DeliveryMode, Icr, Shorthand};

#[test]
fn composed_ipis_have_the_sdm_encodings() {
    assert_eq!(Icr::nmi(5), Icr(0x5_0000_0400));
    assert_eq!(Icr::init(1), Icr(0x1_0000_c500));
    assert_eq!(Icr::startup(2, 0x9f), Icr(0x2_0000_069f));
}

#[test]
fn decoding_reads_every_field() {
    let icr = Icr::startup(0xdead_beef, 0x08);
    assert_eq!(icr.mode(), DeliveryMode::StartUp);
    assert_eq!(icr.vector(), 0x08);
    assert_eq!(icr.destination(), 0xdead_beef);
    assert_eq!(icr.shorthand(), Shorthand::Destination);
    assert!(!icr.is_logical() && icr.is_valid());
    // The SDM's broadcast INIT: all but self, asserted, edge-triggered.
    let broadcast = Icr(0x000c_4500);
    assert_eq!(broadcast.mode(), DeliveryMode::Init);
    assert_eq!(broadcast.shorthand(), Shorthand::AllButSelf);
    assert_eq!(Icr(0x0800).shorthand(), Shorthand::Destination);
    assert!(Icr(0x0800).is_logical());
    assert_eq!(Icr(0x0300).mode(), DeliveryMode::Reserved);
}

#[test]
fn reserved_bits_are_invalid() {
    // The delivery status bit, which x2APIC mode reserves.
    assert!(!Icr(0x1000).is_valid());
    assert!(!Icr(0x1_0000).is_valid());
    assert!(!Icr(0x8000_0000).is_valid());
    assert!(Icr(0xffff_ffff_000c_c7ff).is_valid());
}
