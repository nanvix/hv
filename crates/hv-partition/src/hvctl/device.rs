// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's device (docs/architecture/hv-ctl.md, "How the root's accesses reach the emulation"):
//! the root's accesses to its segment's ECAM range and to its register window, which hv routes
//! here, and the entries that hv raises.
//! - In the ECAM range, function 0 of bus 0 is the configuration space, and every other function
//!   reads all ones and ignores writes, as one that doesn't exist does.
//! - The window is BAR0's registers while BAR0 holds the window's address and Memory Space Enable
//!   is set, and otherwise reads all ones and ignores writes, as an address that nothing decodes.
//! - hv refuses, with #GP in the root, an access whose size or alignment the range doesn't take:
//!   1, 2, or 4 bytes in the ECAM range, and 4 or 8 in the window, naturally aligned.
//! - After each write, hv sends what waits and may now be sent (`Msix::flush`).

use vstd::prelude::*;

use super::config::Config;
use super::message::Delivery;
use super::msix::Msix;
use crate::root::cpus::RootCpus;
use hv_abi_verus::hvctl::BAR0_SIZE;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use super::config::spec::gates_open;
#[cfg(verus_only)]
use super::msix::PBA_START;
#[cfg(verus_only)]
use super::msix::spec::dword as msix_dword;
#[cfg(verus_only)]
use super::msix::spec::{MsixView, delivery, settled, unmasked, with_pending};
#[cfg(verus_only)]
use hv_abi_verus::hvctl::MAX_ENTRIES;
#[cfg(verus_only)]
use spec::*;

verus! {

/// The bytes of the ECAM range: bus 0's, a page for each of its 32 devices' 8 functions.
pub const ECAM_BYTES: u64 = 0x10_0000;

/// The bytes of one function's configuration space in the ECAM range.
pub const PAGE: u64 = 0x1000;

/// An access that hv refuses with #GP in the root: its size or alignment isn't one that the range
/// takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused;

/// The device: its configuration space and BAR0's registers, at its ECAM range and its register
/// window.
pub struct Device {
    config: Config,
    msix: Msix,
    ecam: u64,
    window: u64,
}

impl Device {
    /// The device at reset, with its ECAM range at `ecam`, its register window at `window`, which
    /// BAR0 holds, and `entries` MSI-X entries. No message waits.
    pub fn new(ecam: u64, window: u64, entries: u16) -> (r: Device)
        requires
            placed(ecam, window),
            1 <= entries <= MAX_ENTRIES,
        ensures
            r@.ecam == ecam,
            r@.window == window,
            r@.config.entries == entries,
            settled(r@.msix, gates_open(r@.config)),
    {
        let config = Config::new(window, entries);
        let msix = Msix::new(entries);
        proof {
            lemma_reset_settled(msix@, gates_open(config@));
        }
        Device { config, msix, ecam, window }
    }

    /// Whether `addr` lies in the device's ECAM range or its register window: an address whose
    /// accesses hv routes here.
    pub fn contains(&self, addr: u64) -> (r: bool)
        ensures
            r == (in_ecam(self@, addr) || in_window(self@, addr)),
    {
        (addr >= self.ecam && addr - self.ecam < ECAM_BYTES) || (addr >= self.window && addr
            - self.window < BAR0_SIZE)
    }

    /// The root's read of `size` bytes at `addr`, in the ECAM range or the register window: what
    /// the access reaches, all ones where nothing decodes it, or `Refused`.
    pub fn read(&self, addr: u64, size: u8) -> (r: Result<u64, Refused>)
        requires
            in_ecam(self@, addr) || in_window(self@, addr),
        ensures
            r is Err == refused(self@, addr, size),
            r is Ok ==> r == Ok(reads(self@, addr, size)),
    {
        let Some((ecam, offset)) = self.locate(addr, size) else {
            return Err(Refused);
        };
        Ok(
            if !self.reached(addr) {
                ones(size)
            } else if ecam {
                self.config.read(offset as u16, size) as u64
            } else {
                self.msix.read(offset as u16, size)
            },
        )
    }

    /// The root's write of `value`'s low `size` bytes at `addr`, in the ECAM range or the register
    /// window, after which `out` delivers what may now be sent, among the root's vCPUs `cpus`. A
    /// write that nothing decodes changes nothing. Returns `Refused`, changing nothing, for an
    /// access that hv refuses.
    pub fn write<D: Delivery>(
        &mut self,
        addr: u64,
        size: u8,
        value: u64,
        cpus: &RootCpus,
        out: &mut D,
    ) -> (r: Result<(), Refused>)
        requires
            in_ecam(old(self)@, addr) || in_window(old(self)@, addr),
        ensures
            r is Err == refused(old(self)@, addr, size),
            r is Err || !reaches(old(self)@, addr) ==> {
                &&& final(self)@ == old(self)@
                &&& final(out).delivered() == old(out).delivered()
            },
            r is Ok && reaches(old(self)@, addr) ==> {
                &&& written(old(self)@, final(self)@, addr, size, value)
                &&& flushed_after(
                    old(self)@,
                    final(self)@,
                    cpus@,
                    old(out).delivered(),
                    final(out).delivered(),
                )
            },
            settled(old(self)@.msix, gates_open(old(self)@.config)) ==> settled(
                final(self)@.msix,
                gates_open(final(self)@.config),
            ),
    {
        let Some((ecam, offset)) = self.locate(addr, size) else {
            return Err(Refused);
        };
        if self.reached(addr) {
            let ghost before = self@;
            if ecam {
                self.config.write(offset as u16, size, value as u32);
            } else {
                self.msix.write(offset as u16, size, value);
            }
            let ghost mid = self@.msix;
            self.msix.flush(self.config.open(), cpus, out);
            proof {
                assert(mid == MsixView {
                    table: self@.msix.table,
                    pending: before.msix.pending,
                    entries: before.msix.entries,
                });
                assert forall|i: int| i < PBA_START implies #[trigger] msix_dword(self@.msix, i)
                    == msix_dword(mid, i) by {}
            }
        }
        Ok(())
    }

    /// Raises entry `k`, as hv does when it has news for the root on it (`Msix::raise`), with the
    /// function's gates as its configuration space has them.
    pub fn raise<D: Delivery>(&mut self, k: u16, cpus: &RootCpus, out: &mut D)
        ensures
            final(self)@.config == old(self)@.config,
            final(self)@.ecam == old(self)@.ecam,
            final(self)@.window == old(self)@.window,
            final(self)@.msix == if k < old(self)@.msix.entries {
                with_pending(
                    old(self)@.msix,
                    k as int,
                    !unmasked(old(self)@.msix, gates_open(old(self)@.config), k as int),
                )
            } else {
                old(self)@.msix
            },
            final(out).delivered() == if k < old(self)@.msix.entries && unmasked(
                old(self)@.msix,
                gates_open(old(self)@.config),
                k as int,
            ) {
                old(out).delivered().push(delivery(old(self)@.msix, k as int, cpus@))
            } else {
                old(out).delivered()
            },
            settled(old(self)@.msix, gates_open(old(self)@.config)) ==> settled(
                final(self)@.msix,
                gates_open(final(self)@.config),
            ),
    {
        let open = self.config.open();
        self.msix.raise(k, open, cpus, out);
    }

    /// Where an access of `size` bytes at `addr` lands: whether in the ECAM range, and its offset
    /// there, or in BAR0. `None` if hv refuses it.
    fn locate(&self, addr: u64, size: u8) -> (r: Option<(bool, u64)>)
        requires
            in_ecam(self@, addr) || in_window(self@, addr),
        ensures
            r is None == refused(self@, addr, size),
            r matches Some((ecam, offset)) ==> {
                &&& ecam == in_ecam(self@, addr)
                &&& ecam ==> offset == addr - self@.ecam
                &&& !ecam ==> offset == addr - self@.window
            },
    {
        let ecam = addr >= self.ecam && addr - self.ecam < ECAM_BYTES;
        let offset = if ecam {
            addr - self.ecam
        } else {
            addr - self.window
        };
        let taken = if ecam {
            (size == 1 || size == 2 || size == 4) && ((offset % PAGE) as u16).is_multiple_of(
                size as u16,
            )
        } else {
            (size == 4 || size == 8) && offset.is_multiple_of(size as u64)
        };
        if taken {
            Some((ecam, offset))
        } else {
            None
        }
    }

    /// Whether an access at `addr` reaches the device's state (`spec::reaches`): function 0's
    /// configuration space in the ECAM range, or BAR0's registers while BAR0 decodes the window.
    fn reached(&self, addr: u64) -> (r: bool)
        requires
            in_ecam(self@, addr) || in_window(self@, addr),
        ensures
            r == reaches(self@, addr),
    {
        if addr >= self.ecam && addr - self.ecam < ECAM_BYTES {
            addr - self.ecam < PAGE
        } else {
            self.config.decodes(self.window)
        }
    }
}

/// All ones, in `size` bytes: what an address that nothing decodes reads.
fn ones(size: u8) -> (r: u64)
    ensures
        r == all_ones(size),
{
    if size == 8 {
        u64::MAX
    } else if size == 4 {
        0xffff_ffff
    } else if size == 2 {
        0xffff
    } else {
        0xff
    }
}

} // verus!
