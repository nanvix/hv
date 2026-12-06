// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The message rule on the messages that Linux writes, and on each one that hv refuses.

use super::*;

/// Root vCPUs on CPUs 0, 1, and 3, with x2APIC IDs 0, 2, and 6. CPU 2, a parked sibling, has none.
const CPUS: [Option<u32>; 4] = [Some(0), Some(2), None, Some(6)];

/// The address of Linux's messages to x2APIC ID `id`: on x86-64 since 6.12, always in physical
/// destination mode, with the vector as the data, for fixed delivery and edge triggering.
fn linux(id: u64) -> u64 {
    0xfee0_0000 | id << 12
}

/// hv sends Linux's messages to the root vCPUs that they name, as fixed IPIs with their vectors.
#[test]
fn sends_linuxs_messages() {
    let cpus = RootCpus::new(&CPUS).unwrap();
    let sent = |destination, vector| {
        Some(Ipi {
            destination,
            vector,
        })
    };
    assert_eq!(ipi(linux(2), 0x21, &cpus), sent(2, 0x21));
    assert_eq!(ipi(linux(6), 0xff, &cpus), sent(6, 0xff));
    assert_eq!(ipi(linux(0), 0x10, &cpus), sent(0, 0x10));
    // A lowest-priority message names one destination, so it goes there as a fixed IPI.
    assert_eq!(ipi(linux(0), 0x121, &cpus), sent(0, 0x21));
    // The redirection hint, the address's bits 1:0, and the bits of Message Data that a fixed,
    // edge-triggered message doesn't use, are ignored.
    assert_eq!(ipi(linux(2) | 0xb, 0x30, &cpus), sent(2, 0x30));
    assert_eq!(ipi(linux(2), 0xffff_4030, &cpus), sent(2, 0x30));
}

/// Destination FFh names a root vCPU with x2APIC ID FFh, as Linux addresses CPU 255 (FEEF_F000h),
/// and never every CPU: without such a vCPU, hv sends nothing.
#[test]
fn never_broadcasts() {
    let cpus = RootCpus::new(&[Some(0), Some(0xff)]).unwrap();
    assert_eq!(
        ipi(0xfeef_f000, 0x21, &cpus),
        Some(Ipi {
            destination: 0xff,
            vector: 0x21
        })
    );
    let cpus = RootCpus::new(&CPUS).unwrap();
    assert_eq!(ipi(0xfeef_f000, 0x21, &cpus), None);
}

/// hv sends nothing for a message to a CPU without a root vCPU, or in any other format: reset's
/// address and data, logical destination mode, the remappable format, an extended destination ID,
/// another address, another delivery mode, level triggering, or a vector below 16.
#[test]
fn refuses_other_messages() {
    let cpus = RootCpus::new(&CPUS).unwrap();
    let refused = [
        (linux(4), 0x21),
        (linux(0xff), 0x21),
        (0, 0),
        (linux(2) | 0x4, 0x21),
        (linux(2) | 0x10, 0x21),
        (linux(2) | 0x20, 0x21),
        (linux(2) | 0x800, 0x21),
        (0xfef0_2000, 0x21),
        (0x1_fee0_2000, 0x21),
        (linux(2), 0x221),
        (linux(2), 0x321),
        (linux(2), 0x421),
        (linux(2), 0x521),
        (linux(2), 0x621),
        (linux(2), 0x721),
        (linux(2), 0x8021),
        (linux(2), 0x0f),
    ];
    for (address, data) in refused {
        assert_eq!(ipi(address, data, &cpus), None, "{address:#x}, {data:#x}");
    }
}
