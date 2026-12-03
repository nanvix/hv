// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers of a remapping hardware unit (§11.4), and the trusted model of how the unit
//! responds to hv's accesses.
//!
//! Every access is a trusted wrapper (`external_body`), whose specification says how it changes
//! [`Hw`], the state of the unit that hv's proofs track. The wrappers reach the registers through
//! a [`Bus`]: [`Mmio`] on hardware, and a simulated unit in host tests.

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

/// The bytes of a unit's register set that hv maps: its first 4-KByte page, which every unit has
/// (§8.3).
pub const WINDOW: u64 = 0x1000;

/// FSTS_REG.PFO: the unit dropped faults because its fault-recording registers were full.
pub const PFO: u32 = 1 << 0;

/// GCMD_REG.TE and GSTS_REG.TES: translation enable.
pub const TE: u32 = 1 << 31;

/// GCMD_REG.SRTP and GSTS_REG.RTPS: set root table pointer.
pub const SRTP: u32 = 1 << 30;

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

/// The state of a unit that hv's proofs track (§11.4.1 to §11.4.6).
pub struct Hw {
    /// VER_REG, CAP_REG, and ECAP_REG, which never change.
    pub ver: u32,
    pub cap: u64,
    pub ecap: u64,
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
}

impl<B: Bus> Regs<B> {
    pub closed spec fn hw(&self) -> Hw {
        self.hw@
    }

    /// Takes over the unit whose registers `bus` reaches. Firmware hands units over with no
    /// command in progress.
    #[verifier::external_body]
    pub fn new(bus: B) -> (regs: Self)
        ensures
            spec::idle(regs.hw()),
    {
        let enables = bus.read32(GSTS) & ENABLES;
        Regs { bus, enables, hw: Ghost::assume_new() }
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
    {
        self.bus.read32(GSTS)
    }

    /// Writes RTADDR_REG: the root table at `rta`, in legacy mode (TTM = 00b).
    #[verifier::external_body]
    pub fn set_rtaddr(&mut self, rta: u64)
        requires
            rta & 0xfff == 0,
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

    /// Reads FSTS_REG, which the unit sets as it records faults (§11.4.9).
    #[verifier::external_body]
    pub fn fault_status(&self) -> u32 {
        self.bus.read32(FSTS)
    }

    /// Reads the 128-bit fault-recording register at `offset`: its low and high halves
    /// (§11.4.14). It reads the high half, which holds F, first: the unit sets F once it has
    /// filled the record, and leaves a record alone while F is set, so the low half that follows
    /// a set F is the same fault's.
    #[verifier::external_body]
    pub fn fault_record(&self, offset: u64) -> (u64, u64)
        requires
            crate::fault::spec::record(self.hw().cap, offset),
            offset + 16 <= WINDOW,
    {
        let offset = offset as usize;
        let hi = self.bus.read64(offset + 8);
        (self.bus.read64(offset), hi)
    }

    /// Clears the fault in the fault-recording register at `offset`: writes 1 to its F bit
    /// (bit 127), which frees the register for the unit's next fault.
    #[verifier::external_body]
    pub fn clear_fault(&mut self, offset: u64)
        requires
            crate::fault::spec::record(old(self).hw().cap, offset),
            offset + 16 <= WINDOW,
        ensures
            final(self).hw() == old(self).hw(),
    {
        self.bus.write32(offset as usize + 12, 1 << 31)
    }

    /// Clears FSTS_REG.PFO.
    #[verifier::external_body]
    pub fn clear_overflow(&mut self)
        ensures
            final(self).hw() == old(self).hw(),
    {
        self.bus.write32(FSTS, PFO)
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
