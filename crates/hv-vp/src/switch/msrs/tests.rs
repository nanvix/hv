// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// A CPU's `SWITCHED_MSRS`, which records the places that were read and written, by bit.
struct Cpu {
    held: [u64; 7],
    reads: u8,
    writes: u8,
}

impl Cpu {
    fn new(held: [u64; 7]) -> Self {
        Self {
            held,
            reads: 0,
            writes: 0,
        }
    }
}

impl Msrs for Cpu {
    fn read(&mut self, slot: usize) -> u64 {
        self.reads |= 1 << slot;
        self.held[slot]
    }

    fn write(&mut self, slot: usize, value: u64) {
        self.writes |= 1 << slot;
        self.held[slot] = value;
    }
}

const ROOT: [u64; 7] = [
    0x0023_0010_0000_0000,
    0xffff_8000_0000_1000,
    0,
    0x4_7700,
    0,
    1,
    0,
];
const VP: [u64; 7] = [
    0x0001_0002_0000_0000,
    0,
    0,
    0x4_7700,
    0x7fff_0000_3000,
    0,
    0,
];

#[test]
fn enter_reads_each_msr_and_writes_lstar_cstar_and_those_whose_values_differ() {
    let mut cpu = Cpu::new(ROOT);
    let mut root = [0xdead; 7];
    enter(&mut cpu, 0, &VP, &mut root);
    assert_eq!((cpu.held, root), (VP, ROOT));
    assert_eq!(cpu.reads, 0b111_1111);
    assert_eq!(
        cpu.writes, 0b011_0111,
        "STAR, LSTAR, CSTAR, KERNEL_GS_BASE, and TSC_AUX"
    );
}

#[test]
fn leave_reads_each_msr_but_ia32_xss_and_writes_lstar_cstar_and_those_whose_values_differ() {
    let mut ran = VP;
    ran[2] = 0x7fff_0000_2000;
    let mut cpu = Cpu::new(ran);
    let mut vp = VP;
    leave(&mut cpu, 0, &ROOT, &mut vp);
    assert_eq!(cpu.held, ROOT);
    assert_eq!(vp, ran, "the VP keeps the CSTAR that it wrote natively");
    assert_eq!(cpu.reads, 0b011_1111, "no RDMSR of IA32_XSS");
    assert_eq!(
        cpu.writes, 0b011_0111,
        "STAR, LSTAR, CSTAR, KERNEL_GS_BASE, and TSC_AUX"
    );
}

#[test]
fn lstar_and_cstar_are_written_both_ways_where_the_roots_and_the_vps_are_equal() {
    let mut vp = ROOT;
    vp[0] = VP[0];
    let mut cpu = Cpu::new(ROOT);
    let mut root = [0; 7];
    enter(&mut cpu, 0, &vp, &mut root);
    assert_eq!(
        cpu.writes, 0b000_0111,
        "STAR, which differs, and LSTAR and CSTAR"
    );
    let mut cpu = Cpu::new(vp);
    let mut saved = vp;
    leave(&mut cpu, 0, &ROOT, &mut saved);
    assert_eq!(cpu.writes, 0b000_0111);
    assert_eq!((cpu.held, saved), (ROOT, vp));
}

#[test]
fn ia32_xss_is_switched_where_the_roots_differs() {
    let mut root = ROOT;
    root[XSS_SLOT] = 0x100;
    let mut cpu = Cpu::new(root);
    let mut saved = [0; 7];
    enter(&mut cpu, 0, &VP, &mut saved);
    assert_eq!((saved[XSS_SLOT], cpu.held[XSS_SLOT]), (0x100, 0));
    let mut vp = VP;
    leave(&mut cpu, 0, &saved, &mut vp);
    assert_eq!((vp[XSS_SLOT], cpu.held[XSS_SLOT]), (0, 0x100));
    assert_eq!(cpu.writes & (1 << XSS_SLOT), 1 << XSS_SLOT);
}

#[test]
fn the_places_that_the_world_switch_loads_stay_untouched() {
    let mut cpu = Cpu::new(ROOT);
    let mut root = [0xdead; 7];
    enter(&mut cpu, 5, &VP, &mut root);
    let mut vp = VP;
    leave(&mut cpu, 5, &ROOT, &mut vp);
    assert_eq!((cpu.reads | cpu.writes) & 0b1_1111, 0);
    assert_eq!(root[..5], [0xdead; 5]);
    assert_eq!((cpu.held, vp), (ROOT, VP));
}
