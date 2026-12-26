// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{DeliveryMode, Icr, Shorthand};
use crate::startup::{InitSent, init_others};

/// hv's INIT, sent nowhere.
fn sent() -> InitSent {
    init_others(|_| ())
}

#[test]
fn composed_ipis_have_the_sdm_encodings() {
    assert_eq!(Icr::nmi(5), Icr(0x5_0000_0400));
    assert_eq!(Icr::startup(sent(), 2, 0x9f), Icr(0x2_0000_069f));
    assert_eq!(Icr::fixed(0xfe, 0xec), Icr(0xfe_0000_00ec));
    assert_eq!(Icr::fixed(3, 0xec).mode(), DeliveryMode::Fixed);
}

#[test]
fn decoding_reads_every_field() {
    let icr = Icr::startup(sent(), 0xdead_beef, 0x08);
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
    assert!(!Icr(0x2000).is_valid());
    assert!(!Icr(0x1_0000).is_valid());
    assert!(!Icr(0x8000_0000).is_valid());
    // x2APIC mode ignores the xAPIC's delivery status bit on writes.
    assert!(Icr(0x1400).is_valid());
    assert!(Icr(0xffff_ffff_000c_d7ff).is_valid());
}
