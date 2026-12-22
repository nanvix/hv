// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The fetch of the instruction at a VP's CS:RIP, over a test memory, through the segmentation,
//! the paging, and the CPL that the VP's control block holds.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::cell::RefCell;

use hv_guest::fetch::MAX_INSTRUCTION_LEN;
use hv_guest::memo::RawReader;
use hv_guest::regs::Features;
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Owned, Reg, Segment};

use super::{fetch, pae_mode};
use crate::vps::translate::tests::Block;

/// A processor with a 46-bit physical-address width, whose paging is Intel's.
const FEATURES: Features = Features {
    maxphyaddr: 46,
    page_1g: true,
    pse36: true,
    amd: false,
};

/// CR0's PE (bit 0), ET (4), and PG (31).
const PAGED: u64 = 0x8000_0011;

/// The linear address of the tests' code page, and the guest-physical address of the frame that
/// the tests' paging maps it to.
const CODE: u64 = 0x40_0000;
const FRAME: u64 = 0x5000;

/// The bytes of the tests' instruction stream: 0, 1, 2, and so on.
const BYTES: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

/// A partition's guest-physical memory, which holds the 8-byte words written to it and 0
/// elsewhere, with words that can't be read, which counts its reads of each word.
#[derive(Default)]
struct Memory {
    words: BTreeMap<u64, u64>,
    hidden: BTreeSet<u64>,
    reads: RefCell<BTreeMap<u64, usize>>,
}

impl Memory {
    fn write(&mut self, gpa: u64, value: u64) {
        self.words.insert(gpa, value);
    }

    fn write_bytes(&mut self, gpa: u64, bytes: &[u8]) {
        for (i, &byte) in bytes.iter().enumerate() {
            let a = gpa + i as u64;
            let shift = (a & 7) * 8;
            let word = self.words.entry(a & !7).or_insert(0);
            *word = (*word & !(0xff << shift)) | (u64::from(byte) << shift);
        }
    }
}

impl RawReader for Memory {
    fn read(&self, gpa: u64) -> Option<u64> {
        assert_eq!(gpa & 7, 0);
        *self.reads.borrow_mut().entry(gpa).or_insert(0) += 1;
        (!self.hidden.contains(&gpa)).then(|| self.words.get(&gpa).copied().unwrap_or(0))
    }
}

/// A block with CS's attributes `cs` and SS's DPL `cpl`.
fn block(cs: u64, cpl: u64) -> Block {
    let clear = Owned { mask: 0, shadow: 0 };
    let mut b = Block {
        regs: Vec::new(),
        owned: (clear, clear),
    };
    b.set_reg(Reg::Attributes(Segment::Cs), cs);
    b.set_reg(Reg::Attributes(Segment::Ss), 0x93 | cpl << 5);
    b
}

/// A guest in 64-bit code at CPL `cpl`, whose 4-level paging maps `CODE` to `FRAME` with the
/// rights `flags` at every level, and the page after it not at all. Its code segment is
/// conforming, of DPL 0, which VMX allows at any CPL, so the CPL, SS's DPL, can differ from CS's.
fn long_mode(memory: &mut Memory, flags: u64, cpl: u64) -> Block {
    let mut b = block(0x209f, cpl);
    b.set_reg(Reg::Cr0, PAGED);
    b.set_reg(Reg::Cr3, 0x1000);
    b.set_reg(Reg::Cr4, 0x20);
    b.set_reg(Reg::Efer, 0xd01);
    memory.write(0x1000, 0x2000 | flags);
    memory.write(0x2000, 0x3000 | flags);
    memory.write(0x3000 + 8 * (CODE >> 21), 0x4000 | flags);
    memory.write(0x4000, FRAME | flags);
    b
}

#[test]
fn long_mode_walks_the_guest_tables_up_to_an_unmapped_page() {
    let mut memory = Memory::default();
    let mut b = long_mode(&mut memory, 3, 0);
    memory.write_bytes(FRAME, &BYTES);
    b.set_reg(Reg::Rip, CODE);
    let r = fetch(&b, &memory, &FEATURES);
    assert_eq!(r.len, MAX_INSTRUCTION_LEN);
    assert_eq!(r.bytes, BYTES[..15]);
    // The instruction runs into the next page, which isn't mapped.
    memory.write_bytes(FRAME + 0xffa, &BYTES[..6]);
    b.set_reg(Reg::Rip, CODE + 0xffa);
    let r = fetch(&b, &memory, &FEATURES);
    assert_eq!(r.len, 6);
    assert_eq!(r.bytes[..6], BYTES[..6]);
    assert!(r.bytes[6..].iter().all(|&byte| byte == 0));
    // A page-table word that the memory can't read stops the fetch too.
    memory.hidden.insert(0x4000);
    b.set_reg(Reg::Rip, CODE);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, 0);
}

#[test]
fn the_fetch_reads_each_word_once() {
    let mut memory = Memory::default();
    let mut b = long_mode(&mut memory, 3, 0);
    memory.write_bytes(FRAME, &BYTES);
    b.set_reg(Reg::Rip, CODE);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, MAX_INSTRUCTION_LEN);
    // The 4 levels of the walk and the 2 words of the bytes, each once, though 15 bytes are read.
    assert_eq!(memory.reads.borrow().len(), 6);
    assert!(memory.reads.borrow().values().all(|&n| n == 1));
}

#[test]
fn the_cpl_is_ss_s_dpl() {
    // Supervisor pages: a fetch at CPL 3 fails, and one at CPL 0 doesn't.
    let mut memory = Memory::default();
    let mut b = long_mode(&mut memory, 3, 3);
    memory.write_bytes(FRAME, &BYTES);
    b.set_reg(Reg::Rip, CODE);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, 0);
    b.set_reg(Reg::Attributes(Segment::Ss), 0x93);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, MAX_INSTRUCTION_LEN);
    // User pages: a fetch at CPL 3 succeeds.
    let mut b = long_mode(&mut memory, 7, 3);
    b.set_reg(Reg::Rip, CODE);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, MAX_INSTRUCTION_LEN);
}

#[test]
fn outside_64_bit_code_the_fetch_adds_cs_base_and_stops_at_its_limit() {
    let mut memory = Memory::default();
    memory.write_bytes(0x1_0000 + 0xfff0, &BYTES);
    // 32-bit protected mode without paging: CS.L is clear and CS.D is set.
    let mut b = block(0x409b, 0);
    b.set_reg(Reg::Cr0, 0x11);
    b.set_reg(Reg::Base(Segment::Cs), 0x1_0000);
    b.set_reg(Reg::Limit(Segment::Cs), 0xffff);
    b.set_reg(Reg::Rip, 0xfff0);
    let r = fetch(&b, &memory, &FEATURES);
    assert_eq!(r.len, MAX_INSTRUCTION_LEN);
    assert_eq!(r.bytes, BYTES[..15]);
    // The limit ends the fetch after offset FFFFh.
    b.set_reg(Reg::Rip, 0xfffa);
    let r = fetch(&b, &memory, &FEATURES);
    assert_eq!(r.len, 6);
    assert_eq!(r.bytes[..6], BYTES[10..]);
}

#[test]
fn pae_mode_is_the_processor_s_or_the_walker_s() {
    let mut b = block(0xc09b, 0);
    b.set_reg(Reg::Cr0, PAGED);
    b.set_reg(Reg::Cr4, 0x20);
    // 32-bit PAE paging: LME and LMA clear.
    assert!(pae_mode(&b));
    // IA-32e paging: LME and LMA set.
    b.set_reg(Reg::Efer, 0x500);
    assert!(!pae_mode(&b));
    // Either one clear is PAE paging to the processor or to the walker.
    b.set_reg(Reg::Efer, 0x400);
    assert!(pae_mode(&b));
    b.set_reg(Reg::Efer, 0x100);
    assert!(pae_mode(&b));
    // Without CR4.PAE, it's 32-bit paging.
    b.set_reg(Reg::Cr4, 0);
    assert!(!pae_mode(&b));
    // CR4.PAE without CR0.PG is no paging, which a VP can set before it enables paging.
    b.set_reg(Reg::Cr0, 0x11);
    b.set_reg(Reg::Cr4, 0x20);
    b.set_reg(Reg::Efer, 0);
    assert!(!pae_mode(&b));
}
