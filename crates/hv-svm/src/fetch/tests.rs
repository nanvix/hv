// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use hv_guest::fetch::{Fetched, MAX_INSTRUCTION_LEN};
use hv_guest::regs::Features;
use hv_paging::nested::{MemType, Nested, Rights};
use hv_paging::npt::{Attrs, Npt};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::Tracked;

use super::{Port, readable_type};
use crate::block::{Block, GuestBits};
use crate::cpu::Cpu;
use crate::filter::{Filter, Maps};
use crate::fixtures::{KEPT, handle};
use crate::vmcb::Vmcb;

/// What hv fetches for `b`'s guest over `memory`, on a processor with `features`.
fn fetch(b: &Block, memory: &Memory, features: &Features) -> Fetched {
    super::fetch(b, memory, features, &Cpu::enabled(0))
}

/// The nested root of the tests' partition.
const ROOT: u64 = 0x7000_0000;

/// A processor with a 48-bit physical-address width, whose paging is AMD's.
const FEATURES: Features = Features {
    maxphyaddr: 48,
    page_1g: true,
    pse36: true,
    amd: true,
};

/// CR0's PE (bit 0), ET (4), and PG (31).
const PAGED: u64 = 0x8000_0011;

/// The linear address of the tests' code page, and the guest-physical address of the frame that
/// the tests' paging maps it to.
const CODE: u64 = 0x40_0000;
const FRAME: u64 = 0x5000;

/// The bytes of the tests' instruction stream: 0, 1, 2, and so on.
const BYTES: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

/// One partition's guest-physical memory, which holds the 8-byte words written to it and 0
/// elsewhere, with words that can't be read. It checks that the fetch reads at the block's nested
/// root, and counts its reads of each word.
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

    fn hide(&mut self, gpa: u64) {
        self.hidden.insert(gpa);
    }
}

impl Port for Memory {
    fn read_u64(&self, root: u64, gpa: u64, _: &Cpu) -> Option<u64> {
        assert_eq!(root, ROOT);
        assert_eq!(gpa & 7, 0);
        *self.reads.borrow_mut().entry(gpa).or_insert(0) += 1;
        if self.hidden.contains(&gpa) {
            None
        } else {
            Some(self.words.get(&gpa).copied().unwrap_or(0))
        }
    }
}

/// A block over a VMCB that the test leaks, for the tests' partition, with CS's attributes `cs`
/// and SS's DPL `cpl`.
fn block(cs: u64, cpl: u64) -> Block {
    // SAFETY: the maps are integers, for which zero is a value.
    let maps: &'static Maps = Box::leak(Box::new(unsafe { core::mem::zeroed::<Maps>() }));
    // SAFETY: no processor reads the maps.
    let filter = unsafe { Filter::new(maps, 0x10_0000, KEPT) };
    // SAFETY: a VMCB is integers, for which zero is a value.
    let page = Box::into_raw(Box::new(unsafe { core::mem::zeroed::<Vmcb>() }));
    let bits = GuestBits {
        spec_ctrl: 0,
        efer: 0xd01,
    };
    let mut b = Block::new(
        page as u64,
        page,
        Tracked::assume_new(),
        handle(),
        &filter,
        false,
        false,
        bits,
    );
    b.set_translation(ROOT, 1);
    b.set_reg(Reg::Attributes(Segment::Cs), cs);
    b.set_reg(Reg::Attributes(Segment::Ss), 0x93 | cpl << 5);
    b
}

/// A guest in 64-bit code at CPL `cpl`, whose 4-level paging maps `CODE` to `FRAME` with the
/// rights `flags` at every level, and the page after it not at all.
fn long_mode(memory: &mut Memory, flags: u64, cpl: u64) -> Block {
    let mut b = block(0x209b, cpl);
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

/// A guest in 32-bit code with PAE paging at CPL 0, whose PDPT is at CR3 1020h, a 32-byte-aligned
/// address within a page, and whose paging maps `CODE` to `FRAME`.
fn pae(memory: &mut Memory) -> Block {
    let mut b = block(0xc09b, 0);
    b.set_reg(Reg::Base(Segment::Cs), 0);
    b.set_reg(Reg::Limit(Segment::Cs), 0xffff_ffff);
    b.set_reg(Reg::Cr0, PAGED);
    b.set_reg(Reg::Cr3, 0x1020);
    b.set_reg(Reg::Cr4, 0x20);
    b.set_reg(Reg::Efer, 0);
    memory.write(0x1020, 0x3001);
    memory.write(0x3000 + 8 * (CODE >> 21), 0x4003);
    memory.write(0x4000, FRAME | 3);
    b
}

#[test]
fn real_mode_fetches_from_cs_base_plus_ip_within_the_limit() {
    let mut memory = Memory::default();
    memory.write_bytes(0xf_fff0, &BYTES);
    let mut b = block(0x9b, 0);
    b.set_reg(Reg::Cr0, 0x10);
    b.set_reg(Reg::Base(Segment::Cs), 0xf_0000);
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
    assert!(r.bytes[6..].iter().all(|&byte| byte == 0));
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
    // A page-table word that the port can't read stops the fetch too.
    memory.hide(0x4000);
    b.set_reg(Reg::Rip, CODE);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, 0);
}

#[test]
fn a_fetch_at_cpl_3_needs_user_pages() {
    let mut memory = Memory::default();
    let mut b = long_mode(&mut memory, 3, 3);
    memory.write_bytes(FRAME, &BYTES);
    b.set_reg(Reg::Rip, CODE);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, 0);
    let mut b = long_mode(&mut memory, 7, 3);
    b.set_reg(Reg::Rip, CODE);
    let r = fetch(&b, &memory, &FEATURES);
    assert_eq!(r.len, MAX_INSTRUCTION_LEN);
    assert_eq!(r.bytes, BYTES[..15]);
}

#[test]
fn pae_reads_the_pdptes_at_cr3() {
    let mut memory = Memory::default();
    let mut b = pae(&mut memory);
    memory.write_bytes(FRAME, &BYTES);
    b.set_reg(Reg::Rip, CODE);
    let r = fetch(&b, &memory, &FEATURES);
    assert_eq!(r.len, MAX_INSTRUCTION_LEN);
    assert_eq!(r.bytes, BYTES[..15]);
    // A PDPTE that sets a reserved bit (bit 1) faults the walk, as the processor's would.
    memory.write(0x1020, 0x3003);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, 0);
    // One that the port can't read isn't present.
    memory.write(0x1020, 0x3001);
    memory.hide(0x1020);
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
    // Under PAE paging, the 4 PDPTEs too.
    let mut memory = Memory::default();
    let mut b = pae(&mut memory);
    memory.write_bytes(FRAME, &BYTES);
    b.set_reg(Reg::Rip, CODE);
    assert_eq!(fetch(&b, &memory, &FEATURES).len, MAX_INSTRUCTION_LEN);
    assert_eq!(memory.reads.borrow().len(), 8);
    assert!(memory.reads.borrow().values().all(|&n| n == 1));
}

#[test]
fn a_port_reads_every_type_of_hvs_npt_leaves_but_write_combining() {
    let rights = Rights {
        read: true,
        write: true,
        execute: true,
    };
    // Uncacheable is the type of every leaf of the root's NPT while the root's MTRRs are off.
    for (memtype, readable) in [
        (MemType::WriteBack, true),
        (MemType::WriteThrough, true),
        (MemType::WriteProtected, true),
        (MemType::Uncacheable, true),
        (MemType::WriteCombining, false),
    ] {
        let leaf = Npt::make_page(rights, memtype, true, false);
        assert_eq!(
            readable_type(Npt::memtype_of(leaf)),
            readable,
            "{memtype:?}"
        );
    }
    // Entry 2 of hv's PAT holds UC-, a type that no leaf of hv's has.
    let leaf = Attrs {
        writable: true,
        no_execute: false,
        pat: 2,
        mark: false,
    };
    assert!(!readable_type(Npt::memtype_of(leaf)));
}
