// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Registers, logical_id};
use crate::regs::{Lvt, Reg, VERSION};

#[test]
fn power_up_reads() {
    let r = Registers::power_up(0x123);
    assert_eq!(r.read(Reg::Id, true), 0x123);
    assert_eq!(r.read(Reg::Id, false), 0x23 << 24);
    assert_eq!(r.read(Reg::Version, false), VERSION as u64);
    assert_eq!(r.read(Reg::Ldr, false), 0);
    assert_eq!(r.read(Reg::Dfr, false), 0xffff_ffff);
    assert_eq!(r.read(Reg::Svr, true), 0xff);
    assert_eq!(r.read(Reg::Ppr, true), 0);
    assert_eq!(r.read(Reg::Irr(7), true), 0);
    assert_eq!(r.read(Reg::Lvt(Lvt::Lint0), true), 0x1_0000);
    assert_eq!(r.read(Reg::Icr, false), 0);
}

#[test]
fn logical_ids_hold_cluster_and_bit() {
    assert_eq!(logical_id(0), 1);
    assert_eq!(logical_id(0x123), 0x0012_0008);
    assert_eq!(logical_id(0xf_ffff), 0xffff_8000);
}
