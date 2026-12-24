// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers of a remapping hardware unit (§11.4), and the trusted model of how the unit
//! responds to hv's accesses.
//!
//! Every access is a trusted wrapper (`external_body`), whose specification says how it changes
//! [`Hw`], the state of the unit that hv's proofs track. The wrappers reach the registers through
//! a [`Bus`]: [`Mmio`] on hardware, and a simulated unit in host tests.

use crate::descriptor::Descriptor;
use hv_paging::mem::TableMem;
use vstd::prelude::*;

mod sealed;
#[cfg(test)]
pub mod sim;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The offsets of the registers that hv accesses (§11.4).
pub const VER: usize = 0x00;

pub const CAP: usize = 0x08;

pub const ECAP: usize = 0x10;

pub const GCMD: usize = 0x18;

pub const GSTS: usize = 0x1c;

pub const RTADDR: usize = 0x20;

pub const FSTS: usize = 0x34;

pub const FECTL: usize = 0x38;

pub const PMEN: usize = 0x64;

pub const IQH: usize = 0x80;

pub const IQT: usize = 0x88;

pub const IQA: usize = 0x90;

/// The bytes of a unit's register set that hv maps: its first 4-KByte page, which every unit has
/// (§8.3).
pub const WINDOW: u64 = 0x1000;

/// FSTS_REG.PFO: the unit dropped faults because its fault-recording registers were full.
pub const PFO: u32 = 1 << 0;

/// GCMD_REG.TE and GSTS_REG.TES: translation enable.
pub const TE: u32 = 1 << 31;

/// GCMD_REG.SRTP and GSTS_REG.RTPS: set root table pointer.
pub const SRTP: u32 = 1 << 30;

/// GCMD_REG.QIE and GSTS_REG.QIES: queued invalidation enable.
pub const QIE: u32 = 1 << 26;

/// GCMD_REG.IRE and GSTS_REG.IRES: interrupt remapping enable.
pub const IRE: u32 = 1 << 25;

/// FECTL_REG.IM: the unit's fault events are masked.
pub const IM: u32 = 1 << 31;

/// PMEN_REG.EPM, which enables the protected memory regions, and PRS, which tells whether they're
/// enabled.
pub const EPM: u32 = 1 << 31;

pub const PRS: u32 = 1 << 0;

/// The number of descriptors in an invalidation queue of one 4-KByte frame (IQA_REG.QS = 0, with
/// 128-bit descriptors).
pub const SLOTS: u64 = 256;

/// The GSTS_REG bits that report enables, which every GCMD_REG write repeats; the others report
/// one-shot commands, which a write must leave 0 unless it issues them (§11.4.4).
pub const ENABLES: u32 = 0x96ff_ffff;

/// Access to the 32- and 64-bit registers of a remapping unit, by byte offset.
///
/// The trait is sealed: only [`Mmio`] and the simulated unit of host tests implement it, since
/// the trusted wrappers of [`Regs`] assume that a bus reaches a unit's registers.
pub trait Bus: sealed::Sealed {
    fn read32(&self, offset: usize) -> u32;

    fn read64(&self, offset: usize) -> u64;

    fn write32(&self, offset: usize, value: u32);

    fn write64(&self, offset: usize, value: u64);
}

/// The state of a unit that hv's proofs track (§11.4.1 to §11.4.5, §11.4.8.1).
pub struct Hw {
    /// VER_REG, CAP_REG, and ECAP_REG, which never change.
    pub ver: u32,
    pub cap: u64,
    pub ecap: u64,
    /// The platform's host address width, HAW: the DMAR's Host Address Width field plus one. The
    /// unit reaches no memory at or above 2^HAW: it ignores those bits of RTADDR_REG and IQA_REG
    /// (§11.4.5, §11.4.9.3), so hv keeps its root table, its queue, and its waits' status words
    /// below.
    pub haw: u64,
    /// RTADDR_REG.
    pub rtaddr: u64,
    /// The root table that the unit translates with: the RTADDR_REG value that the last
    /// completed "set root table pointer" latched.
    pub rta: u64,
    /// GSTS_REG.RTPS.
    pub rtps: bool,
    /// A "set root table pointer" is in progress.
    pub srtp: bool,
    /// GCMD_REG.TE as last written, and GSTS_REG.TES, which follows it.
    pub te: bool,
    pub tes: bool,
    /// GCMD_REG.QIE as last written, and GSTS_REG.QIES, which follows it.
    pub qie: bool,
    pub qies: bool,
    /// GCMD_REG.IRE as last written, and GSTS_REG.IRES, which follows it. hv never sets IRE.
    pub ire: bool,
    pub ires: bool,
    /// PMEN_REG.EPM as last written, and PMEN_REG.PRS, which follows it: whether the unit's
    /// protected memory regions are enabled, if it has any.
    pub epm: bool,
    pub prs: bool,
    /// IQA_REG's base: the frame of the invalidation queue.
    pub iqa: u64,
    /// IQT_REG: the slot after the last descriptor submitted.
    pub tail: u64,
    /// The descriptors that hv has submitted through these registers, in order, and how many of
    /// them the unit has completed, which it does in order (§6.5.2). Turning queued invalidation
    /// off keeps them, so that the status words that their waits wrote stay accounted for.
    pub submitted: Seq<Descriptor>,
    pub completed: nat,
}

/// The faults that hv has read from a unit's fault-recording registers (§7.2.1, §11.4.7.6).
pub struct Faults {
    /// The records that hv has read with F set and not cleared, by offset, with their low and
    /// high halves: the unit leaves a record alone while F is set.
    pub held: Map<u64, (u64, u64)>,
    /// The records that hv has cleared, in order: each one's offset and the halves that it held.
    pub taken: Seq<(u64, u64, u64)>,
}

/// The registers of a unit, and the unit's state.
pub struct Regs<B: Bus> {
    bus: B,
    /// The enables that hv's GCMD_REG writes repeat: GSTS_REG's when hv took the unit over, and
    /// hv's changes since.
    enables: u32,
    // Only ghost code reads the model, and plain builds erase it.
    #[allow(dead_code)]
    hw: Ghost<Hw>,
    #[allow(dead_code)]
    faults: Ghost<Faults>,
}

impl<B: Bus> Regs<B> {
    pub closed spec fn hw(&self) -> Hw {
        self.hw@
    }

    pub closed spec fn faults(&self) -> Faults {
        self.faults@
    }

    /// Takes over the unit whose registers `bus` reaches, on a platform whose host address width
    /// is `haw` bits. Firmware hands units over with no command of GCMD_REG in progress. It may
    /// leave a write of PMEN_REG pending, which `pmr_status` shows.
    #[verifier::external_body]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn new(bus: B, haw: u64) -> (regs: Self)
        requires
            12 <= haw <= 52,
        ensures
            spec::gcmd_idle(regs.hw()),
            regs.hw().haw == haw,
            regs.hw().submitted.len() == 0,
            regs.hw().completed == 0,
            regs.faults().held == Map::<u64, (u64, u64)>::empty(),
            regs.faults().taken.len() == 0,
    {
        let enables = bus.read32(GSTS) & ENABLES;
        Regs { bus, enables, hw: Ghost::assume_new(), faults: Ghost::assume_new() }
    }

    #[verifier::external_body]
    pub fn ver(&self) -> (ver: u32)
        ensures
            ver == self.hw().ver,
    {
        self.bus.read32(VER)
    }

    #[verifier::external_body]
    pub fn cap(&self) -> (cap: u64)
        ensures
            cap == self.hw().cap,
    {
        self.bus.read64(CAP)
    }

    #[verifier::external_body]
    pub fn ecap(&self) -> (ecap: u64)
        ensures
            ecap == self.hw().ecap,
    {
        self.bus.read64(ECAP)
    }

    /// Reads GSTS_REG, while the commands in progress may complete.
    #[verifier::external_body]
    pub fn status(&mut self) -> (gsts: u32)
        ensures
            spec::progress(old(self).hw(), final(self).hw()),
            (gsts & TE != 0) == final(self).hw().tes,
            (gsts & SRTP != 0) == final(self).hw().rtps,
            (gsts & QIE != 0) == final(self).hw().qies,
            (gsts & IRE != 0) == final(self).hw().ires,
    {
        self.bus.read32(GSTS)
    }

    /// Writes RTADDR_REG: the root table at `rta`, below 2^HAW, in legacy mode (TTM = 00b).
    #[verifier::external_body]
    pub fn set_rtaddr(&mut self, rta: u64)
        requires
            rta & 0xfff == 0,
            rta >> old(self).hw().haw == 0,
            !old(self).hw().srtp,
        ensures
            final(self).hw() == (Hw { rtaddr: rta, ..old(self).hw() }),
    {
        self.bus.write64(RTADDR, rta)
    }

    /// Issues "set root table pointer": RTPS clears, and reads 1 again once the unit has
    /// latched RTADDR_REG as its root table.
    #[verifier::external_body]
    pub fn set_root_table_pointer(&mut self)
        requires
            spec::idle(old(self).hw()),
        ensures
            final(self).hw() == (Hw { srtp: true, rtps: false, ..old(self).hw() }),
    {
        self.bus.write32(GCMD, self.enables | SRTP)
    }

    /// Sets GCMD_REG.TE; GSTS_REG.TES follows it.
    #[verifier::external_body]
    pub fn set_te(&mut self)
        requires
            spec::idle(old(self).hw()),
        ensures
            final(self).hw() == (Hw { te: true, ..old(self).hw() }),
    {
        self.enables |= TE;
        self.bus.write32(GCMD, self.enables)
    }

    /// Reads FSTS_REG, which the unit sets as it records faults (§11.4.7.1).
    #[verifier::external_body]
    pub fn fault_status(&self) -> u32 {
        self.bus.read32(FSTS)
    }

    /// Reads the 128-bit fault-recording register at `offset`: its low and high halves
    /// (§11.4.7.6). It reads the high half, which holds F, first: the unit sets F once it has
    /// filled the record, and leaves a record alone while F is set, so the low half that follows
    /// a set F is the same fault's. A record that holds a fault joins the ones that hv holds.
    #[verifier::external_body]
    pub fn fault_record(&mut self, offset: u64) -> (r: (u64, u64))
        requires
            crate::fault::spec::record(old(self).hw().cap, offset),
            offset + 16 <= WINDOW,
        ensures
            final(self).hw() == old(self).hw(),
            old(self).faults().held.contains_key(offset) ==> r == old(self).faults().held[offset],
            final(self).faults() == if r.1 & (1u64 << 63u64) != 0 {
                Faults { held: old(self).faults().held.insert(offset, r), ..old(self).faults() }
            } else {
                old(self).faults()
            },
    {
        let offset = offset as usize;
        let hi = self.bus.read64(offset + 8);
        (self.bus.read64(offset), hi)
    }

    /// Clears the fault in the fault-recording register at `offset`: writes 1 to its F bit
    /// (bit 127), which frees the register for the unit's next fault. hv clears only a record
    /// that it read with F set, and has then taken that record's fault.
    #[verifier::external_body]
    pub fn clear_fault(&mut self, offset: u64)
        requires
            crate::fault::spec::record(old(self).hw().cap, offset),
            offset + 16 <= WINDOW,
            old(self).faults().held.contains_key(offset),
        ensures
            final(self).hw() == old(self).hw(),
            final(self).faults() == (Faults {
                held: old(self).faults().held.remove(offset),
                taken: old(self).faults().taken.push(
                    (offset, old(self).faults().held[offset].0, old(self).faults().held[offset].1),
                ),
            }),
    {
        self.bus.write32(offset as usize + 12, 1 << 31)
    }

    /// Clears FSTS_REG.PFO.
    #[verifier::external_body]
    pub fn clear_overflow(&mut self)
        ensures
            final(self).hw() == old(self).hw(),
            final(self).faults() == old(self).faults(),
    {
        self.bus.write32(FSTS, PFO)
    }

    /// Masks the unit's fault events (FECTL_REG.IM), which firmware may have pointed anywhere:
    /// hv polls the fault-recording registers instead. The write keeps the reserved bits as they
    /// read (§11.2).
    #[verifier::external_body]
    pub fn mask_fault_events(&mut self)
        ensures
            final(self).hw() == old(self).hw(),
    {
        let fectl = self.bus.read32(FECTL);
        self.bus.write32(FECTL, fectl | IM)
    }

    /// Turns off the protected memory regions that firmware may have enabled (PMEN_REG.EPM):
    /// once translation is on, hv's tables protect its memory. PMEN_REG.PRS follows. The write is a
    /// command, so no other one may be in progress (§6.9), and it keeps the reserved bits as they
    /// read (§11.2).
    #[verifier::external_body]
    pub fn disable_pmr(&mut self)
        requires
            old(self).hw().tes,
            spec::idle(old(self).hw()),
        ensures
            final(self).hw() == (Hw { epm: false, ..old(self).hw() }),
    {
        let pmen = self.bus.read32(PMEN);
        self.bus.write32(PMEN, pmen & !EPM)
    }

    /// Reads PMEN_REG, which has no side effects, while PRS may follow EPM.
    #[verifier::external_body]
    pub fn pmr_status(&mut self) -> (pmen: u32)
        ensures
            spec::progress(old(self).hw(), final(self).hw()),
            (pmen & EPM != 0) == final(self).hw().epm,
            (pmen & PRS != 0) == final(self).hw().prs,
    {
        self.bus.read32(PMEN)
    }

    /// Clears GCMD_REG.IRE, which firmware may have set: hv doesn't remap interrupts.
    /// GSTS_REG.IRES follows.
    #[verifier::external_body]
    pub fn clear_ire(&mut self)
        requires
            spec::idle(old(self).hw()),
        ensures
            final(self).hw() == (Hw { ire: false, ..old(self).hw() }),
    {
        self.enables &= !IRE;
        self.bus.write32(GCMD, self.enables)
    }

    /// Reads IQH_REG and IQT_REG: the queue's head, the next descriptor that the unit fetches,
    /// and its tail, as byte offsets into the queue.
    #[verifier::external_body]
    pub fn queue_ends(&self) -> (u64, u64) {
        (self.bus.read64(IQH), self.bus.read64(IQT))
    }

    /// Reads IQA_REG: the queue's base, descriptor width (DW, bit 11), and size (QS, bits 2:0),
    /// as hv or firmware set them. It has no side effects.
    #[verifier::external_body]
    pub fn queue_address(&self) -> u64 {
        self.bus.read64(IQA)
    }

    /// Clears GCMD_REG.QIE once the unit has completed every descriptor that hv submitted, and
    /// fetched every descriptor of firmware's (`queue_ends`). A unit may still keep its queue on
    /// unless the last descriptor that it fetched was a wait, as QEMU's does: GSTS_REG.QIES then
    /// stays set, which the model allows, since QIES follows QIE only as the unit progresses.
    /// Otherwise QIES follows. The model keeps the descriptors that hv submitted, so that a
    /// status word that one of their waits wrote stays accounted for (`waited`); a new queue
    /// starts only on registers that have submitted none (`set_qie`).
    #[verifier::external_body]
    pub fn clear_qie(&mut self)
        requires
            spec::idle(old(self).hw()),
            old(self).hw().completed == old(self).hw().submitted.len(),
        ensures
            final(self).hw() == (Hw { qie: false, ..old(self).hw() }),
    {
        self.enables &= !QIE;
        self.bus.write32(GCMD, self.enables)
    }

    /// Writes IQA_REG, while queued invalidation is off: a queue of [`SLOTS`] 128-bit
    /// descriptors in the frame at `frame`, below 2^HAW (QS = 0, DW = 0).
    #[verifier::external_body]
    pub fn set_iqa(&mut self, frame: u64)
        requires
            frame & 0xfff == 0,
            frame >> old(self).hw().haw == 0,
            !old(self).hw().qie,
            !old(self).hw().qies,
        ensures
            final(self).hw() == (Hw { iqa: frame, ..old(self).hw() }),
    {
        self.bus.write64(IQA, frame)
    }

    /// Turns queued invalidation on: writes 0 to IQT_REG, then sets GCMD_REG.QIE. GSTS_REG.QIES
    /// follows, and the unit starts at slot 0 (§6.5.2).
    #[verifier::external_body]
    pub fn set_qie(&mut self)
        requires
            spec::idle(old(self).hw()),
            !old(self).hw().qie,
            old(self).hw().submitted.len() == 0,
        ensures
            final(self).hw() == (Hw { qie: true, tail: 0, completed: 0, ..old(self).hw() }),
    {
        self.bus.write64(IQT, 0);
        self.enables |= QIE;
        self.bus.write32(GCMD, self.enables)
    }

    /// Writes IQT_REG: hands the unit the descriptors that `queue` holds in the slots from the
    /// tail up to `tail`, each one that the model decodes. They must fit in the queue beside
    /// those it hasn't completed, and their waits must write status words below 2^HAW. A fence
    /// first orders hv's earlier writes to memory, queue and tables alike, before the write to
    /// IQT_REG, and on Intel's processors, their flushes too. On others, hv assumes that the units
    /// don't need the flushes (docs/TRUSTED.md).
    ///
    /// # Safety
    ///
    /// These registers turned queued invalidation on themselves (`set_qie`), with the queue that
    /// `set_iqa` gave the unit: a queue that firmware left on may hold descriptors that the model
    /// doesn't track. The unit reads what `queue` holds: it snoops, or `queue` flushed its writes
    /// from the CPU caches, as `VtdMem` does with `flush`. Until the unit has completed the
    /// descriptors, nothing changes their slots, and the frame stays the queue's. Every wait
    /// among them writes a status word that `Status::new` set up for the waits submitted through
    /// these registers alone, and hv uses the word for nothing else until the wait completes.
    #[verifier::external_body]
    pub unsafe fn submit<M: TableMem>(&mut self, queue: &M, tail: u64)
        requires
            old(self).hw().qie,
            old(self).hw().qies,
            tail < SLOTS,
            spec::holds_queue(queue, old(self).hw().iqa),
            spec::fits(old(self).hw(), tail),
            spec::waits_below(
                old(self).hw(),
                spec::queued(queue.contents()[old(self).hw().iqa], old(self).hw().tail, tail),
            ),
            forall|i: int|
                0 <= i < spec::slots(old(self).hw().tail, tail) ==> crate::descriptor::spec::decode(
                    #[trigger] spec::queued(
                        queue.contents()[old(self).hw().iqa],
                        old(self).hw().tail,
                        tail,
                    )[i],
                ) is Some,
        ensures
            final(self).hw() == (Hw {
                tail,
                submitted: old(self).hw().submitted + spec::queued(
                    queue.contents()[old(self).hw().iqa],
                    old(self).hw().tail,
                    tail,
                ),
                ..old(self).hw()
            }),
    {
        // The unit reads the queue itself, at IQA_REG.
        let _ = queue;
        core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
        self.bus.write64(IQT, tail << 4)
    }

    /// Reads the status word `status`, while the unit may complete descriptors. A value other
    /// than 0 is the data of one of this unit's completed waits.
    ///
    /// # Safety
    ///
    /// No wait names the word but those that hv submitted through these registers since
    /// `Status::new` zeroed it, and nothing else writes it.
    #[verifier::external_body]
    pub unsafe fn wait_status(&mut self, status: &Status) -> (value: u32)
        ensures
            spec::progress(old(self).hw(), final(self).hw()),
            value == 0 || spec::waited(final(self).hw(), status.spec_addr(), value),
    {
        status.read()
    }
}

/// A 4-byte status word in hv's memory, which a unit's wait descriptors write (§6.5.2.9).
pub struct Status {
    va: usize,
    addr: u64,
}

impl Status {
    pub closed spec fn spec_addr(&self) -> u64 {
        self.addr
    }

    /// The status word at the 4-byte-aligned physical address `addr`, which `va` maps; it
    /// starts at 0.
    ///
    /// # Safety
    ///
    /// `va` maps the word for as long as the status is used. The word lies in an hv frame that
    /// no device and no partition can write, and only the completions of the waits that hv
    /// submits from now on, all through one `Regs`, write it.
    #[verifier::external_body]
    pub unsafe fn new(va: usize, addr: u64) -> (status: Status)
        requires
            addr & 3 == 0,
        ensures
            status.spec_addr() == addr,
    {
        // SAFETY: the caller guarantees that `va` maps the word, which only hv and the unit
        // access.
        unsafe { core::ptr::write_volatile(va as *mut u32, 0) };
        Status { va, addr }
    }

    pub fn addr(&self) -> (addr: u64)
        ensures
            addr == self.spec_addr(),
    {
        self.addr
    }

    #[verifier::external_body]
    fn read(&self) -> u32 {
        // SAFETY: `new`'s caller guarantees that `va` maps the word.
        unsafe { core::ptr::read_volatile(self.va as *const u32) }
    }
}

/// The registers of a unit through memory-mapped I/O.
pub struct Mmio {
    base: usize,
}

/// Its constructor and its offset check, which Verus skips, as it does the accesses below
/// (docs/TRUSTED.md).
#[verifier::external]
impl Mmio {
    /// # Safety
    ///
    /// `base` is the virtual address of a unit's register set, mapped uncached at least for its
    /// first [`WINDOW`] bytes, and nothing else accesses the unit's registers.
    pub const unsafe fn new(base: usize) -> Self {
        Mmio { base }
    }

    /// The address of the register of `size` bytes at `offset`.
    ///
    /// # Panics
    ///
    /// Unless the register is aligned to its size and lies in the first [`WINDOW`] bytes, the
    /// ones that `new`'s caller mapped.
    fn register(&self, offset: usize, size: usize) -> usize {
        assert!(
            offset.is_multiple_of(size) && offset <= WINDOW as usize - size,
            "no {size}-byte VT-d register at {offset:#x}"
        );
        self.base + offset
    }
}

impl sealed::Sealed for Mmio {

}

/// Volatile accesses to the unit's registers, which Verus can't model (docs/TRUSTED.md).
#[verifier::external]
impl Bus for Mmio {
    fn read32(&self, offset: usize) -> u32 {
        // SAFETY: `register` checked that the register is aligned and lies in the bytes that
        // `new`'s caller mapped uncached for the unit.
        unsafe { core::ptr::read_volatile(self.register(offset, 4) as *const u32) }
    }

    fn read64(&self, offset: usize) -> u64 {
        // SAFETY: as for `read32`.
        unsafe { core::ptr::read_volatile(self.register(offset, 8) as *const u64) }
    }

    fn write32(&self, offset: usize, value: u32) {
        // SAFETY: as for `read32`; register writes change only the unit's state.
        unsafe { core::ptr::write_volatile(self.register(offset, 4) as *mut u32, value) }
    }

    fn write64(&self, offset: usize, value: u64) {
        // SAFETY: as for `write32`.
        unsafe { core::ptr::write_volatile(self.register(offset, 8) as *mut u64, value) }
    }
}

} // verus!
