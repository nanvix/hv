// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use super::{Reserved, Sink, logical_ids, write};

/// CPUs 0, 2, 4, and 5 run root vCPUs: x2APIC IDs 0 and 2 in cluster 0, and 10h and 12h in
/// cluster 1. CPUs 1, 3, and 6 are parked SMT siblings, with IDs 1, 3, and 11h.
const CPUS: [Option<u32>; 7] = [Some(0), None, Some(2), None, Some(0x10), Some(0x12), None];

#[derive(Debug, PartialEq, Eq)]
enum Done {
    Send(u64),
    Init(usize),
    Sipi(usize, u8),
}

#[derive(Default)]
struct Log(Vec<Done>);

impl Sink for Log {
    fn send(&mut self, icr: u64) {
        self.0.push(Done::Send(icr));
    }

    fn init(&mut self, cpu: usize) {
        self.0.push(Done::Init(cpu));
    }

    fn sipi(&mut self, cpu: usize, vector: u8) {
        self.0.push(Done::Sipi(cpu, vector));
    }
}

/// What hv does for the write of `icr` by the root vCPU of CPU `sender`, on an AMD processor if
/// `amd`, which the write must pass.
fn emulate_on(amd: bool, sender: usize, icr: u64) -> Vec<Done> {
    let mut log = Log::default();
    assert_eq!(write(&CPUS, sender, icr, amd, &mut log), Ok(()));
    log.0
}

fn emulate(sender: usize, icr: u64) -> Vec<Done> {
    emulate_on(false, sender, icr)
}

fn to(id: u64) -> u64 {
    id << 32
}

#[test]
fn linux_starts_an_ap_with_init_deassert_and_two_sipis() {
    assert_eq!(emulate(0, 0xc500 | to(2)), vec![Done::Init(2)]);
    assert_eq!(emulate(0, 0x8500 | to(2)), vec![]);
    assert_eq!(emulate(0, 0x0600 | 0x9a | to(2)), vec![Done::Sipi(2, 0x9a)]);
    assert_eq!(emulate(0, 0x0600 | 0x9a | to(2)), vec![Done::Sipi(2, 0x9a)]);
}

#[test]
fn edge_triggered_init_is_an_init() {
    assert_eq!(emulate(0, 0x0500 | to(0x12)), vec![Done::Init(5)]);
}

#[test]
fn init_all_excluding_self_from_an_ap_reaches_the_bsp() {
    assert_eq!(
        emulate(2, 0xc_0000 | 0xc500),
        vec![Done::Init(0), Done::Init(4), Done::Init(5)]
    );
}

#[test]
fn sipi_all_excluding_self_skips_the_siblings() {
    assert_eq!(
        emulate(0, 0xc_0000 | 0x0600 | 0x10),
        vec![
            Done::Sipi(2, 0x10),
            Done::Sipi(4, 0x10),
            Done::Sipi(5, 0x10)
        ]
    );
}

#[test]
fn physical_ipi_to_a_root_vcpu_is_sent_unchanged() {
    assert_eq!(emulate(0, 0xfb | to(2)), vec![Done::Send(0xfb | to(2))]);

    assert_eq!(emulate(4, 0xc030 | to(2)), vec![Done::Send(0xc030 | to(2))]);
}

#[test]
fn ipis_to_siblings_or_absent_ids_are_dropped() {
    assert_eq!(emulate(0, 0xfb | to(1)), vec![]);
    assert_eq!(emulate(0, 0x400 | to(0x11)), vec![]);
    assert_eq!(emulate(0, 0xfb | to(0x40)), vec![]);
    assert_eq!(emulate(0, 0x0600 | 0x9a | to(3)), vec![]);
}

#[test]
fn nmi_all_excluding_self_is_expanded_over_root_vcpus() {
    assert_eq!(
        emulate(0, 0xc_0000 | 0x402),
        vec![
            Done::Send(0x402 | to(2)),
            Done::Send(0x402 | to(0x10)),
            Done::Send(0x402 | to(0x12)),
        ]
    );
}

#[test]
fn all_including_self_and_broadcast_reach_every_root_vcpu() {
    let every = |vector: u64| {
        vec![
            Done::Send(vector | to(0)),
            Done::Send(vector | to(2)),
            Done::Send(vector | to(0x10)),
            Done::Send(vector | to(0x12)),
        ]
    };
    assert_eq!(emulate(2, 0x8_0000 | 0xfd), every(0xfd));
    assert_eq!(emulate(2, 0xf0 | to(0xffff_ffff)), every(0xf0));
    assert_eq!(emulate(2, 0x800 | 0xf1 | to(0xffff_ffff)), every(0xf1));
}

#[test]
fn self_ipi_goes_to_the_sender() {
    assert_eq!(
        emulate(4, 0x4_0000 | 0xfc),
        vec![Done::Send(0xfc | to(0x10))]
    );
}

#[test]
fn logical_destinations_name_clusters_and_skip_siblings() {
    let cluster_1 = 0x800 | 0xef | to(1 << 16 | 0b111);
    assert_eq!(
        emulate(0, cluster_1),
        vec![Done::Send(0xef | to(0x10)), Done::Send(0xef | to(0x12))]
    );
    let cluster_0 = 0x800 | 0xee | to(0b0101);
    assert_eq!(
        emulate(4, cluster_0),
        vec![Done::Send(0xee | to(0)), Done::Send(0xee | to(2))]
    );
    assert_eq!(emulate(0, 0x800 | 0xee | to(2 << 16 | 1)), vec![]);
}

#[test]
fn reserved_bits_raise_gp_and_do_nothing() {
    for icr in [
        0x2000 | 0xfb | to(2),
        0x10_0000 | 0xc500 | to(2),
        0x2_0000 | 0x402,
    ] {
        for amd in [false, true] {
            let mut log = Log::default();
            assert_eq!(write(&CPUS, 0, icr, amd, &mut log), Err(Reserved));
            assert_eq!(log.0, vec![]);
        }
    }
}

#[test]
fn delivery_status_bit_raises_gp_on_amd() {
    for icr in [0x1000 | 0xfb | to(2), 0x1000 | 0xc500 | to(2)] {
        let mut log = Log::default();
        assert_eq!(write(&CPUS, 0, icr, true, &mut log), Err(Reserved));
        assert_eq!(log.0, vec![]);
    }
    assert_eq!(
        emulate_on(true, 0, 0xfb | to(2)),
        vec![Done::Send(0xfb | to(2))]
    );
    assert_eq!(emulate_on(true, 0, 0xc500 | to(2)), vec![Done::Init(2)]);
}

#[test]
fn delivery_status_bit_is_ignored_and_not_forwarded() {
    assert_eq!(
        emulate(0, 0x1000 | 0xfb | to(2)),
        vec![Done::Send(0xfb | to(2))]
    );
    assert_eq!(emulate(0, 0x1000 | 0xc500 | to(2)), vec![Done::Init(2)]);
}

#[test]
fn reserved_delivery_modes_are_dropped() {
    for mode in [0x100, 0x300, 0x700] {
        assert_eq!(emulate(0, mode | 0x30 | to(2)), vec![]);
    }
}

#[test]
fn smis_are_dropped_whomever_they_address() {
    let shorthands = [0x4_0000, 0x8_0000, 0xc_0000];
    let destinations = [to(2), to(0xffff_ffff), 0x800 | to(0b0101)];
    for destination in destinations.into_iter().chain(shorthands) {
        assert_eq!(emulate(0, 0x200 | destination), vec![]);
    }
}

#[test]
fn only_logical_destinations_name_logical_ids() {
    // What hv refuses with #GP where a root CPU's LDR differs from the derivation (`logical_ids`):
    // a logical-mode IPI without a shorthand to a destination other than the broadcast.
    assert!(logical_ids(0x800 | 0xef | to(1 << 16 | 0b111)));
    assert!(logical_ids(0x800 | 0xc500 | to(0b0101)));
    for icr in [
        0xfb | to(2),
        0xfb | to(0xffff_ffff),
        0x800 | 0xf1 | to(0xffff_ffff),
        0x800 | 0x4_0000 | 0xfc,
        0x800 | 0x8_0000 | 0xfd,
        0x800 | 0xc_0000 | 0xc500,
    ] {
        assert!(!logical_ids(icr), "{icr:#x}");
    }
}
