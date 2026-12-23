// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_vlapic::count::Counter;
use hv_vlapic::registers::Effect;
use hv_vlapic::vlapic::Vlapic;
use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use super::{Access, IA32_APIC_BASE, IA32_TSC_DEADLINE, Outcome, apply, page_index};
use crate::apic::{Local, LocalCell, LocalPred};

/// Serves `access` from `v`, with a stopped timer whose clock is at 0.
fn serve(v: &mut Vlapic, access: Access, operand: u64, width: u64) -> Outcome {
    super::serve(v, &mut Counter::power_up(), access, operand, width, 0)
}

/// The guest-physical address of register `index` of the xAPIC page at power-up.
fn at(index: u64) -> u64 {
    0xfee0_0000 + 16 * index
}

/// A VP's vLAPIC at power-up, then in x2APIC mode, software-enabled.
fn x2apic(index: u32) -> Vlapic {
    let mut v = Vlapic::power_up(index, index == 0);
    let base = v.apic_base() | 0x400;
    assert_eq!(
        serve(&mut v, Access::Write(IA32_APIC_BASE), base, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        serve(&mut v, Access::Write(0x80f), 0x1ff, 39),
        Outcome::Written(Effect::None)
    );
    v
}

#[test]
fn the_x2apic_registers_fault_outside_x2apic_mode() {
    let mut v = Vlapic::power_up(3, false);
    assert_eq!(
        serve(&mut v, Access::Read(IA32_APIC_BASE), 0, 39),
        Outcome::Read(0xfee0_0800)
    );
    assert_eq!(serve(&mut v, Access::Read(0x802), 0, 39), Outcome::Fault);
    assert_eq!(
        serve(&mut v, Access::Write(0x808), 0x20, 39),
        Outcome::Fault
    );
    // In x2APIC mode, the ID register reads the x2APIC ID.
    let mut v = x2apic(3);
    assert_eq!(serve(&mut v, Access::Read(0x802), 0, 39), Outcome::Read(3));
}

#[test]
fn ia32_apic_base_faults_where_the_sdm_says() {
    let mut v = Vlapic::power_up(0, true);
    // A reserved bit above MAXPHYADDR, and a change from xAPIC mode straight to the invalid mode.
    assert_eq!(
        serve(
            &mut v,
            Access::Write(IA32_APIC_BASE),
            0xfee0_0900 | 1 << 40,
            39
        ),
        Outcome::Fault
    );
    assert_eq!(
        serve(&mut v, Access::Write(IA32_APIC_BASE), 0xfee0_0500, 39),
        Outcome::Fault
    );
    assert_eq!(v.apic_base(), 0xfee0_0900);
}

#[test]
fn cr8_is_the_tpr_class_whatever_the_mode() {
    let mut v = Vlapic::power_up(0, true);
    assert_eq!(serve(&mut v, Access::Cr8Write, 0x10, 39), Outcome::Fault);
    assert_eq!(
        serve(&mut v, Access::Cr8Write, 0x5, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(serve(&mut v, Access::Cr8Read, 0, 39), Outcome::Read(5));
    let mut v = x2apic(1);
    assert_eq!(
        serve(&mut v, Access::Write(0x808), 0x90, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(serve(&mut v, Access::Cr8Read, 0, 39), Outcome::Read(9));
}

#[test]
fn ia32_tsc_deadline_arms_only_in_tsc_deadline_mode() {
    let mut v = x2apic(0);
    // The LVT timer entry's mode is one-shot at power-up, which ignores the write.
    assert_eq!(
        serve(&mut v, Access::Write(IA32_TSC_DEADLINE), 1000, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        serve(&mut v, Access::Read(IA32_TSC_DEADLINE), 0, 39),
        Outcome::Read(0)
    );
    // TSC-deadline mode (bits 18:17 = 10b), with vector 30H, arms it.
    assert_eq!(
        serve(&mut v, Access::Write(0x832), 0x4_0030, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        serve(&mut v, Access::Write(IA32_TSC_DEADLINE), 1000, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        serve(&mut v, Access::Read(IA32_TSC_DEADLINE), 0, 39),
        Outcome::Read(1000)
    );
}

#[test]
fn a_level_triggered_eoi_is_broadcast() {
    let mut v = x2apic(0);
    v.assert_fixed(0x51, true);
    v.assert_fixed(0x40, false);
    v.dispatch(0x51);
    assert_eq!(
        serve(&mut v, Access::Write(0x80b), 0, 39),
        Outcome::Written(Effect::EoiBroadcast(0x51))
    );
    v.dispatch(0x40);
    assert_eq!(
        serve(&mut v, Access::Write(0x80b), 0, 39),
        Outcome::Written(Effect::None)
    );
}

/// A slot's lock that holds `local`.
fn lock(local: Option<Local>) -> RwLock<LocalCell, LocalPred> {
    RwLock::new(
        LocalCell {
            local,
            clock: Tracked::assume_new(),
        },
        Ghost::assume_new(),
    )
}

/// Applies `access`, with `operand`, to the APIC side in `lock`, on a VP with 39-bit physical
/// addresses, when the root's TSC is `tsc`.
fn apply_at(
    lock: &RwLock<LocalCell, LocalPred>,
    access: Access,
    operand: u64,
    tsc: u64,
) -> Outcome {
    apply(
        lock,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Ghost::assume_new(),
        access,
        operand,
        39,
        tsc,
    )
    .0
}

/// `apply_at`, at a TSC of 0.
fn apply_to(lock: &RwLock<LocalCell, LocalPred>, access: Access, operand: u64) -> Outcome {
    apply_at(lock, access, operand, 0)
}

#[test]
fn writes_change_the_apic_side_and_reads_and_faults_leave_it() {
    let lock = lock(Some(Local::power_up(1)));
    let written = Outcome::Written(Effect::None);
    assert_eq!(
        apply_to(&lock, Access::Write(IA32_APIC_BASE), 0xfee0_0c00),
        written
    );
    assert_eq!(apply_to(&lock, Access::Write(0x80f), 0x1ff), written);
    assert_eq!(apply_to(&lock, Access::Write(0x808), 0x90), written);
    assert_eq!(apply_to(&lock, Access::Cr8Read, 0), Outcome::Read(9));
    // The ID register is read-only in x2APIC mode, and CR8 takes bits 3:0 only.
    assert_eq!(apply_to(&lock, Access::Write(0x802), 0), Outcome::Fault);
    assert_eq!(apply_to(&lock, Access::Cr8Write, 0x10), Outcome::Fault);
    assert_eq!(apply_to(&lock, Access::Read(0x802), 0), Outcome::Read(1));
    assert_eq!(apply_to(&lock, Access::Read(0x808), 0), Outcome::Read(0x90));
    let handle = lock.acquire_read();
    let l = handle.borrow().local.as_ref().expect("an APIC side");
    assert_eq!(l.vlapic.apic_base(), 0xfee0_0c00);
    handle.release_read();
}

#[test]
fn an_icr_write_records_the_send_error_before_any_receiver_is_visited() {
    let mut l = Local::power_up(0);
    l.vlapic = x2apic(0);
    let lock = lock(Some(l));
    let write = |msr, v| apply_to(&lock, Access::Write(msr), v);
    let read = |msr| apply_to(&lock, Access::Read(msr), 0);
    assert_eq!(write(0x837, 0xfe), Outcome::Written(Effect::None));

    // VP 1 is absent. An NMI ignores its vector; a fixed send of the same vector is illegal.
    let fixed = (1_u64 << 32) | 5;
    let nmi = fixed | 0x400;
    assert_eq!(write(0x830, nmi), Outcome::Written(Effect::Ipi(nmi)));
    assert_eq!(read(0x827), Outcome::Read(0));
    assert_eq!(write(0x830, fixed), Outcome::Written(Effect::Ipi(fixed)));
    assert_eq!(read(0x827), Outcome::Read(1 << 30));
    assert_eq!(write(0x828, 0), Outcome::Written(Effect::None));
    assert_eq!(read(0x828), Outcome::Read(0x20));
}

#[test]
fn an_eoi_that_the_vlapic_broadcasts_is_a_write_of_the_apic_side() {
    let mut l = Local::power_up(0);
    l.vlapic = x2apic(0);
    l.vlapic.assert_fixed(0x51, true);
    l.vlapic.dispatch(0x51);
    let lock = lock(Some(l));
    assert_eq!(
        apply_to(&lock, Access::Write(0x80b), 0),
        Outcome::Written(Effect::EoiBroadcast(0x51))
    );
    assert_eq!(apply_to(&lock, Access::Read(0x812), 0), Outcome::Read(0));
}

#[test]
fn a_slot_without_an_apic_side_serves_no_access() {
    let lock = lock(None);
    for access in [
        Access::Read(0x802),
        Access::Write(0x808),
        Access::Cr8Read,
        Access::Cr8Write,
        Access::PageRead(at(0x8)),
        Access::PageWrite(at(0x8)),
    ] {
        assert_eq!(apply_to(&lock, access, 0), Outcome::Gone);
    }
    let handle = lock.acquire_read();
    assert!(handle.borrow().local.is_none());
    handle.release_read();
}

#[test]
fn the_xapic_page_serves_32_bit_registers_in_xapic_mode() {
    let mut v = Vlapic::power_up(3, false);
    let written = Outcome::Written(Effect::None);
    // SVR, then the TPR, of which a store's low 32 bits count.
    assert_eq!(
        serve(&mut v, Access::PageWrite(at(0xf)), 0x1ff, 39),
        written
    );
    assert_eq!(
        serve(
            &mut v,
            Access::PageWrite(at(0x8)),
            0xffff_ffff_0000_0090,
            39
        ),
        written
    );
    assert_eq!(
        serve(&mut v, Access::PageRead(at(0x8)), 0, 39),
        Outcome::Read(0x90)
    );
    assert_eq!(serve(&mut v, Access::Cr8Read, 0, 39), Outcome::Read(9));
    // The xAPIC ID is bits 31:24 of the ID register.
    assert_eq!(
        serve(&mut v, Access::PageRead(at(0x2)), 0, 39),
        Outcome::Read(3 << 24)
    );
    // A reserved offset reads 0 and ignores a store.
    assert_eq!(
        serve(&mut v, Access::PageRead(at(0x0)), 0, 39),
        Outcome::Read(0)
    );
    assert_eq!(
        serve(&mut v, Access::PageWrite(at(0x0)), 0x1234, 39),
        written
    );
    assert_eq!(
        serve(&mut v, Access::PageRead(at(0x28)), 0, 39),
        Outcome::Read(0)
    );
}

#[test]
fn the_xapic_page_is_unclaimed_outside_xapic_mode() {
    let lock = lock(Some(Local::power_up(1)));
    let written = Outcome::Written(Effect::None);
    assert_eq!(
        apply_to(&lock, Access::Write(IA32_APIC_BASE), 0xfee0_0c00),
        written
    );
    assert_eq!(
        apply_to(&lock, Access::PageRead(at(0x2)), 0),
        Outcome::Unclaimed
    );
    assert_eq!(
        apply_to(&lock, Access::PageWrite(at(0x8)), 0x90),
        Outcome::Unclaimed
    );
    assert_eq!(apply_to(&lock, Access::Cr8Read, 0), Outcome::Read(0));
    // Globally disabled, the APIC has no page either.
    assert_eq!(
        apply_to(&lock, Access::Write(IA32_APIC_BASE), 0xfee0_0000),
        written
    );
    assert_eq!(
        apply_to(&lock, Access::PageRead(at(0x2)), 0),
        Outcome::Unclaimed
    );
}

#[test]
fn an_xapic_icr_write_records_the_send_error_before_any_receiver_is_visited() {
    let lock = lock(Some(Local::power_up(0)));
    let write = |index, v| apply_to(&lock, Access::PageWrite(at(index)), v);
    let read = |index| apply_to(&lock, Access::PageRead(at(index)), 0);
    assert_eq!(write(0xf, 0x1ff), Outcome::Written(Effect::None));
    assert_eq!(write(0x37, 0xfe), Outcome::Written(Effect::None));

    // VP 1 is absent, and a fixed send of vector 5 is illegal. The ICR's high half holds the
    // destination, in bits 63:56 of the IPI's ICR value.
    assert_eq!(write(0x31, 1 << 24), Outcome::Written(Effect::None));
    let icr = (1_u64 << 56) | 5;
    assert_eq!(write(0x30, 5), Outcome::Written(Effect::Ipi(icr)));
    assert_eq!(read(0x27), Outcome::Read(1 << 30));
    assert_eq!(write(0x28, 0), Outcome::Written(Effect::None));
    assert_eq!(read(0x28), Outcome::Read(0x20));
}

#[test]
fn the_xapic_page_is_the_one_that_ia32_apic_base_gives() {
    let lock = lock(Some(Local::power_up(1)));
    // Register 8, the TPR, at the next page, and at the last bytes of a register.
    assert_eq!(page_index(at(0x8) + 0xc), 0x8);
    assert_eq!(page_index(at(0xff) + 0xf), 0xff);
    assert_eq!(
        apply_to(&lock, Access::PageRead(at(0x8) + 0x1000), 0),
        Outcome::Unclaimed
    );
    assert_eq!(
        apply_to(&lock, Access::PageWrite(at(0x8) - 0x1000), 0x90),
        Outcome::Unclaimed
    );
    assert_eq!(apply_to(&lock, Access::Cr8Read, 0), Outcome::Read(0));
    // Moved one page up, the APIC's page is the next one.
    assert_eq!(
        apply_to(&lock, Access::Write(IA32_APIC_BASE), 0xfee0_1800),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        apply_to(&lock, Access::PageWrite(at(0x8) + 0x1000), 0x90),
        Outcome::Written(Effect::None)
    );
    assert_eq!(apply_to(&lock, Access::Cr8Read, 0), Outcome::Read(9));
    assert_eq!(
        apply_to(&lock, Access::PageRead(at(0x8)), 0),
        Outcome::Unclaimed
    );
}

#[test]
fn a_write_of_ia32_apic_base_stops_the_timers_count_where_the_apic_resets() {
    let mut l = Local::power_up(1);
    l.start_count();
    let lock = lock(Some(l));
    let write = |base| {
        assert_eq!(
            apply_to(&lock, Access::Write(IA32_APIC_BASE), base),
            Outcome::Written(Effect::None)
        );
        let handle = lock.acquire_read();
        let counts = handle.borrow().local.as_ref().map(Local::counts);
        handle.release_read();
        counts.expect("an APIC side")
    };
    // A new page and x2APIC mode keep the timer's registers, and the disabled state doesn't.
    assert_eq!(write(0xfee0_1800), [10, 10]);
    assert_eq!(write(0xfee0_1c00), [10, 10]);
    assert_eq!(write(0xfee0_1000), [0, 0]);
}

#[test]
fn the_timers_count_stops_as_its_entry_selects_tsc_deadline_mode() {
    let mut l = Local::power_up(1);
    (l.vlapic, l.rate) = (x2apic(1), 1 << 63);
    l.start_count();
    let lock = lock(Some(l));
    let write = |entry| {
        assert_eq!(
            apply_to(&lock, Access::Write(0x832), entry),
            Outcome::Written(Effect::None)
        );
        let handle = lock.acquire_read();
        let counts = handle.borrow().local.as_ref().map(Local::counts);
        handle.release_read();
        counts.expect("an APIC side")
    };
    // Periodic mode, and the mask, leave the count as it is. TSC-deadline mode stops it, and the
    // one-shot mode doesn't bring it back.
    assert_eq!(write(0x2_0030), [10, 10]);
    assert_eq!(write(0x3_0030), [10, 10]);
    assert_eq!(write(0x4_0030), [0, 0]);
    assert_eq!(write(0x30), [0, 0]);
}

/// How a guest reaches a register of its APIC, given its index in the xAPIC page.
type Interface = fn(u64) -> (Access, Access);

/// The two interfaces, each with the IA32_APIC_BASE that selects it: the xAPIC page and the x2APIC
/// MSRs.
const INTERFACES: [(u64, Interface); 2] = [
    (0xfee0_0800, |i| {
        (Access::PageRead(at(i)), Access::PageWrite(at(i)))
    }),
    (0xfee0_0c00, |i| {
        let msr = 0x800 + i as u32;
        (Access::Read(msr), Access::Write(msr))
    }),
];

/// The index of the LVT timer entry in the xAPIC page, and of the timer's initial count, current
/// count, and divide configuration register.
const TIMER: [u64; 4] = [0x32, 0x38, 0x39, 0x3e];

/// A slot's lock with the APIC side of a VP whose IA32_APIC_BASE is `base`, and whose timer's clock
/// has rate `rate`.
fn timer(base: u64, rate: u64) -> RwLock<LocalCell, LocalPred> {
    let mut l = Local::power_up(1);
    l.rate = rate;
    let lock = lock(Some(l));
    let written = Outcome::Written(Effect::None);
    assert_eq!(
        apply_to(&lock, Access::Write(IA32_APIC_BASE), base),
        written
    );
    lock
}

#[test]
fn a_periodic_count_runs_on_the_timers_clock_through_either_interface() {
    let [entry, initial, current, divide] = TIMER;
    for (base, reg) in INTERFACES {
        // The clock ticks once every 4 cycles of the root's TSC.
        let lock = timer(base, 1 << 62);
        let write = |i, v, tsc| apply_at(&lock, reg(i).1, v, tsc);
        let read = |i, tsc| apply_at(&lock, reg(i).0, 0, tsc);
        // The software-enabled APIC's timer, periodic, with vector 30H. It divides its clock by 1.
        assert!(matches!(write(0xf, 0x1ff, 0), Outcome::Written(_)));
        assert!(matches!(write(entry, 0x2_0030, 0), Outcome::Written(_)));
        assert!(matches!(write(divide, 0xb, 0), Outcome::Written(_)));
        assert!(matches!(write(initial, 10, 1000), Outcome::Written(_)));
        assert_eq!(read(divide, 1000), Outcome::Read(0xb));
        assert_eq!(read(initial, 1000), Outcome::Read(10));
        assert_eq!(read(current, 1000), Outcome::Read(10));
        assert_eq!(read(current, 1000 + 12), Outcome::Read(7));
        // From the end of the first period on, an interrupt is due, and the count reads 1 until the
        // timer raises it.
        assert_eq!(read(current, 1000 + 60), Outcome::Read(1));
        // Masked, it goes on without them: after 88 cycles, it's 2 ticks into its third period.
        assert!(matches!(
            write(entry, 0x3_0030, 1000 + 60),
            Outcome::Written(_)
        ));
        assert_eq!(read(current, 1000 + 88), Outcome::Read(8));
    }
}

#[test]
fn a_clock_that_stands_still_keeps_what_the_guest_wrote() {
    let [entry, initial, current, divide] = TIMER;
    for (base, reg) in INTERFACES {
        let lock = timer(base, 0);
        for (i, value) in [(entry, 0x2_0030), (divide, 0xb), (initial, 10)] {
            assert!(matches!(
                apply_at(&lock, reg(i).1, value, 1000),
                Outcome::Written(_)
            ));
        }
        for tsc in [1000, u64::MAX] {
            let read = |i| apply_at(&lock, reg(i).0, 0, tsc);
            assert_eq!(
                [initial, current, divide].map(read),
                [10, 10, 0xb].map(Outcome::Read)
            );
        }
    }
}
