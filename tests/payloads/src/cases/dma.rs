// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A device's DMA reaches the root's RAM, and none of hv's frames (docs/PLAN.md sections 4.3 and
//! 9.4, `root-linux-boot`). The case drives QEMU's `edu` device, whose DMA engine copies between
//! its 4 KiB buffer and an address that the case names. It copies a page of the root's to another
//! through the buffer, then deposits the second page in hv's pool and aims a DMA read and a DMA
//! write at it. hv's identity domain no longer maps the page, so the IOMMU blocks both and records
//! the faults, VT-d in its fault-recording registers and AMD-Vi in its event log, which hv logs
//! after the root's next Stats or LogRead call: the case finds each report in hv's log, in either
//! vendor's words. The copy left the page's translation in the IOMMU's caches, so the faults also
//! show that the deposit invalidated it. Once withdrawn, the page takes the device's DMA again. The
//! case runs only on a machine with an `edu` device (`root-dma-isolation`,
//! `svm-root-dma-isolation`), and only under hv.

use core::cell::UnsafeCell;
use core::fmt::{self, Display, Write};

use hv_abi::diag::StatsScope;
use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};

use crate::harness::Harness;
use crate::hypercall::{self, WORDS};
use crate::{time, x86};

/// PCI configuration mechanism #1's address and data ports.
const CONFIG_ADDRESS: u16 = 0xcf8;
const CONFIG_DATA: u16 = 0xcfc;
/// edu's vendor and device IDs, configuration dword 0.
const EDU_ID: u32 = 0x11e8_1234;
/// The command register's memory space and bus master enables.
const MEMORY_SPACE: u32 = 1 << 1;
const BUS_MASTER: u32 = 1 << 2;
/// edu's DMA registers in BAR 0: the source and destination addresses, the byte count, and the
/// command, whose bit 0 runs the transfer until it clears, and whose bit 1 sends the buffer to RAM.
const DMA_SOURCE: u64 = 0x80;
const DMA_DESTINATION: u64 = 0x88;
const DMA_COUNT: u64 = 0x90;
const DMA_COMMAND: u64 = 0x98;
const RUN: u64 = 1 << 0;
const TO_RAM: u64 = 1 << 1;
/// edu's buffer, in the device's own addresses.
const BUFFER: u64 = 0x40000;
/// How long a transfer may take: edu starts one 100 ms after its command.
const DMA_TIMEOUT_US: u64 = 1_000_000;
/// The words of the page that the case copies, with each word's index in the low bits.
const PATTERN: u64 = 0x5a5a_5a5a_0000_0000;
/// The fault reasons of a read from a page that the second-level tables don't let the device read,
/// and of a write (VT-d §7.1.3).
const READ_FAULT: u8 = 0x6;
const WRITE_FAULT: u8 = 0x5;
/// How many LogRead calls a search of hv's log makes at most: the ring holds 64 KiB, and a call
/// returns up to 4,072 bytes.
const LOG_READS: usize = 32;
/// The offset of the log bytes in LogRead's output, after its header.
const LOG_BYTES: usize = 24;
/// The longest line that the case looks for in hv's log.
const LINE_MAX: usize = 128;
/// How many LogRead calls `settled_end` makes at most: an AMD IOMMU's event log, as hv sets it
/// up, holds 255 faults, which hv logs 64 at a time.
const SETTLE_READS: usize = 16;

#[repr(C, align(4096))]
struct Page([u64; WORDS]);

/// The page that the case copies, and the page that it copies to, then deposits.
struct Pages(UnsafeCell<[Page; 2]>);

// SAFETY: only the BSP runs the case, and its CPU touches the pages only while they're the root's.
unsafe impl Sync for Pages {}

static PAGES: Pages = Pages(UnsafeCell::new([const { Page([0; WORDS]) }; 2]));
const SOURCE: usize = 0;
const TARGET: usize = 1;

impl Pages {
    /// Word `i` of page `page`.
    fn word(&self, page: usize, i: usize) -> *mut u64 {
        assert!(page < 2 && i < WORDS);
        self.0.get().cast::<u64>().wrapping_add(page * WORDS + i)
    }

    /// The physical address of page `page`.
    fn address(&self, page: usize) -> u64 {
        hypercall::physical(self.word(page, 0))
    }

    /// Writes `word(i)` to each word `i` of page `page`.
    fn fill(&self, page: usize, word: impl Fn(u64) -> u64) {
        for i in 0..WORDS {
            // SAFETY: the page is the root's, and no transfer runs.
            unsafe { self.word(page, i).write_volatile(word(i as u64)) };
        }
    }

    /// Whether the target page holds the source page's words.
    fn copied(&self) -> bool {
        // SAFETY: the pages are the root's, and no transfer runs.
        (0..WORDS).all(|i| unsafe {
            self.word(TARGET, i).read_volatile() == self.word(SOURCE, i).read_volatile()
        })
    }
}

/// QEMU's edu device, function 0 of a slot on bus 0.
struct Edu {
    slot: u8,
    /// The physical address of BAR 0, which the boot page tables identity-map.
    registers: u64,
}

impl Edu {
    /// The slot on bus 0 of an edu device, if the machine has one.
    fn slot() -> Option<u8> {
        (0..32).find(|&slot| config_read(slot, 0) == EDU_ID)
    }

    /// The edu device in `slot`, once it answers at its BAR 0 and masters the bus.
    fn new(slot: u8) -> Result<Self, &'static str> {
        let bar = config_read(slot, 0x10);
        // edu's BAR 0 is a 32-bit memory BAR, under the 4 GiB that the boot page tables map.
        if bar & 0x7 != 0 || bar & !0xf == 0 {
            return Err("BAR 0 isn't an assigned 32-bit memory BAR");
        }
        // The command register only: the status register above it clears the bits written as 1.
        let command = config_read(slot, 0x04) & 0xffff;
        config_write(slot, 0x04, command | MEMORY_SPACE | BUS_MASTER);
        Ok(Self {
            slot,
            registers: u64::from(bar & !0xf),
        })
    }

    /// The requester ID of the device's DMA, which the IOMMU reports, as VT-d's source ID or
    /// AMD-Vi's DeviceID: bus 0, its slot, and function 0.
    fn source_id(&self) -> u16 {
        u16::from(self.slot) << 3
    }

    fn write(&self, register: u64, value: u64) {
        // SAFETY: the register is edu's, which the boot page tables identity-map. The transfers
        // that the case starts write only its target page.
        unsafe { ((self.registers + register) as *mut u64).write_volatile(value) };
    }

    fn read(&self, register: u64) -> u64 {
        // SAFETY: the register is edu's, which the boot page tables identity-map, and reading it
        // has no side effects.
        unsafe { ((self.registers + register) as *const u64).read_volatile() }
    }

    /// Copies the page at `ram` to edu's buffer by DMA, or the buffer to the page if `to_ram`, and
    /// returns whether the transfer ended in time. A transfer that the IOMMU blocks ends too.
    fn dma(&self, ram: u64, to_ram: bool) -> bool {
        let (source, destination) = if to_ram { (BUFFER, ram) } else { (ram, BUFFER) };
        self.write(DMA_SOURCE, source);
        self.write(DMA_DESTINATION, destination);
        self.write(DMA_COUNT, PAGE_SIZE as u64);
        self.write(DMA_COMMAND, RUN | if to_ram { TO_RAM } else { 0 });
        time::wait_for(DMA_TIMEOUT_US, || self.read(DMA_COMMAND) & RUN == 0)
    }

    /// Copies the source page to the target page through edu's buffer, and returns whether the
    /// target page then holds the source page's words.
    fn copy(&self) -> bool {
        PAGES.fill(SOURCE, |i| PATTERN | i);
        PAGES.fill(TARGET, |_| 0);
        self.dma(PAGES.address(SOURCE), false)
            && self.dma(PAGES.address(TARGET), true)
            && PAGES.copied()
    }
}

pub fn run(h: &mut Harness) {
    let Some(slot) = Edu::slot() else {
        h.skip("DMA isolation", "the machine has no edu device");
        return;
    };
    if !hypercall::ready(h, "DMA isolation") {
        return;
    }
    let edu = match Edu::new(slot) {
        Ok(edu) => edu,
        Err(error) => {
            h.check(format_args!("edu in slot {slot} answers ({error})"), false);
            return;
        }
    };
    let (id, target) = (edu.source_id(), PAGES.address(TARGET));
    // Either vendor's report of a fault by edu: VT-d's, or AMD-Vi's of any event.
    let any_fault = [
        Line::new(format_args!("by {id:#06x} faulted")),
        Line::new(format_args!("by {id:#06x}: ")),
    ];
    let start = settled_end();
    h.check(
        "edu copies a page of the root's RAM to another by DMA, through its buffer",
        edu.copy(),
    );
    h.check(
        "the IOMMU records no fault for the copy: the root's identity domain maps the root's RAM",
        start.and_then(|start| logged(start, &any_fault)) == Some(false),
    );
    // The pool starts empty, so that the withdrawal below returns this page.
    let drained = hypercall::drain();
    // SAFETY: the CPU leaves the page alone until the case withdraws it; only edu aims at it.
    let deposited = unsafe { hypercall::deposit(0, &[target >> 12]) };
    h.check(
        "DepositMemory moves the copy's target page to an empty pool",
        drained == Status::NO_RESOURCES && deposited == (Status::SUCCESS, 1),
    );
    if deposited != (Status::SUCCESS, 1) {
        return;
    }
    for (read, reason) in [(true, READ_FAULT), (false, WRITE_FAULT)] {
        let access = if read { "read" } else { "write" };
        // VT-d's report, with the access and its reason, or AMD-Vi's IO_PAGE_FAULT, whose request
        // QEMU's AMD IOMMU doesn't report as a read or a write, and whose address QEMU before 11.2
        // can write as 0 (docs/testing.md).
        let fault = [
            Line::new(format_args!(
                "DMA {access} of page {target:#x} by {id:#06x} faulted, reason {reason:#x}"
            )),
            Line::new(format_args!("IO_PAGE_FAULT at {target:#x} by {id:#06x}: ")),
            Line::new(format_args!("IO_PAGE_FAULT at 0x0 by {id:#06x}: ")),
        ];
        let position = settled_end();
        let ended = edu.dma(target, !read);
        h.check(
            format_args!(
                "a DMA {access} of the page in hv's pool faults, and hv logs the fault by {id:#06x}"
            ),
            ended && position.and_then(|position| logged(position, &fault)) == Some(true),
        );
    }
    // Until the root has the page back, the copy below would write one of hv's frames, which resets
    // the platform instead of failing a check.
    let withdrawn =
        hypercall::withdraw(1) == (Status::SUCCESS, 1) && hypercall::output(0) == target >> 12;
    h.check("WithdrawMemory returns the page", withdrawn);
    if !withdrawn {
        return;
    }
    let start = settled_end();
    h.check(
        "edu copies to the page again once the root has it back, and the IOMMU records no fault",
        edu.copy() && start.and_then(|start| logged(start, &any_fault)) == Some(false),
    );
}

/// Configuration dword `offset` of function 0 of `slot` on bus 0.
fn config_read(slot: u8, offset: u8) -> u32 {
    // SAFETY: configuration reads change nothing in the devices that QEMU emulates.
    unsafe {
        x86::outl(CONFIG_ADDRESS, config_address(slot, offset));
        x86::inl(CONFIG_DATA)
    }
}

/// Writes configuration dword `offset` of function 0 of `slot` on bus 0.
fn config_write(slot: u8, offset: u8, value: u32) {
    // SAFETY: the case writes only edu's command register, which lets edu answer at its BAR 0 and
    // master the bus: edu's transfers write only the case's target page.
    unsafe {
        x86::outl(CONFIG_ADDRESS, config_address(slot, offset));
        x86::outl(CONFIG_DATA, value);
    }
}

fn config_address(slot: u8, offset: u8) -> u32 {
    1 << 31 | u32::from(slot) << 11 | u32::from(offset & 0xfc)
}

/// A line of hv's log that the case looks for.
struct Line {
    bytes: [u8; LINE_MAX],
    len: usize,
}

impl Line {
    fn new(args: fmt::Arguments) -> Self {
        let mut line = Self {
            bytes: [0; LINE_MAX],
            len: 0,
        };
        assert!(
            line.write_fmt(args).is_ok(),
            "a log line longer than LINE_MAX"
        );
        line
    }

    fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl Write for Line {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let end = self.len + s.len();
        let room = self.bytes.get_mut(self.len..end).ok_or(fmt::Error)?;
        room.copy_from_slice(s.as_bytes());
        self.len = end;
        Ok(())
    }
}

impl Display for Line {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(core::str::from_utf8(self.bytes()).unwrap_or("?"))
    }
}

/// The end of hv's log, which LogRead returns for a position past it.
fn log_end() -> Option<u64> {
    read_log(u64::MAX).map(|(after, _)| after)
}

/// The end of hv's log once hv has logged the faults that the IOMMUs still held. hv logs up to 64
/// after each LogRead, and QEMU's AMD IOMMU logs a fault for each 4-byte access, so a refused page
/// leaves hundreds in its event log: the case reads the end until a read has logged nothing. Each
/// transfer's check starts there, so it finds only the faults of its own transfer.
fn settled_end() -> Option<u64> {
    let mut end = log_end()?;
    for _ in 0..SETTLE_READS {
        let next = log_end()?;
        if next == end {
            break;
        }
        end = next;
    }
    Some(end)
}

/// LogRead from `position`: the position after the bytes that it returned, and their number.
fn read_log(position: u64) -> Option<(u64, usize)> {
    // SAFETY: LogRead writes only the output page.
    let regs = unsafe { hypercall::paged(Control::simple(CallCode::LOG_READ), [position]) };
    (hypercall::outcome(regs) == (Status::SUCCESS, 0))
        .then(|| (hypercall::output(0), hypercall::output(2) as u32 as usize))
}

/// Log byte `i` of LogRead's output.
fn log_byte(i: usize) -> u8 {
    let offset = LOG_BYTES + i;
    (hypercall::output(offset / 8) >> (offset % 8 * 8)) as u8
}

/// Whether hv's log holds one of `lines` after `position`, or `None` if a call fails. hv logs the
/// faults that the IOMMUs recorded after each Stats or LogRead call, so a Stats call comes first.
fn logged(position: u64, lines: &[Line]) -> Option<bool> {
    let input = [0, u64::from(StatsScope::HV.0) << 32];
    // SAFETY: Stats writes only the output page.
    let stats = unsafe { hypercall::paged(Control::simple(CallCode::STATS), input) };
    if hypercall::outcome(stats) != (Status::SUCCESS, 0) {
        return None;
    }
    let longest = lines.iter().map(|line| line.len).max().unwrap_or(1);
    let mut position = position;
    for _ in 0..LOG_READS {
        let (after, length) = read_log(position)?;
        if lines.iter().any(|line| holds(length, line.bytes())) {
            return Some(true);
        }
        // Fewer bytes than the longest line: the log ends here, and the read before held them.
        if length < longest {
            return Some(false);
        }
        // The next read starts on this one's last bytes, where a line that ends in it may start.
        position = after - (longest as u64 - 1);
    }
    None
}

/// Whether the `length` log bytes of LogRead's output hold `line`.
fn holds(length: usize, line: &[u8]) -> bool {
    length >= line.len()
        && (0..=length - line.len()).any(|start| {
            line.iter()
                .enumerate()
                .all(|(i, &byte)| log_byte(start + i) == byte)
        })
}
