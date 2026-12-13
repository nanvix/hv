// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A straightforward reference model of linear-address translation and instruction fetches,
//! written from the SDM (Vol. 3A §3.4 and chapter 5), and the APM for AMD's reserved bit 8 of
//! PML5Es and PML4Es (Vol. 2 §5.4.1), independently of hv-guest's verified code, for differential
//! tests and fuzzing. It favors directness over speed: masks are spelled out per paging mode, and
//! every instruction byte is translated on its own.

use hv_guest::access::{Access, AccessKind};
use hv_guest::fetch::CodeSegment;
use hv_guest::regs::{Features, Regs};
use hv_guest::translation::Fault;

pub mod scenario;

const PG: u64 = 1 << 31;
const WP: u64 = 1 << 16;
const PSE: u64 = 1 << 4;
const PAE: u64 = 1 << 5;
const LA57: u64 = 1 << 12;
const SMEP: u64 = 1 << 20;
const SMAP: u64 = 1 << 21;
const PKE: u64 = 1 << 22;
const PKS: u64 = 1 << 24;
const LME: u64 = 1 << 8;
const LMA: u64 = 1 << 10;
const NXE: u64 = 1 << 11;
const ADDRESS: u64 = 0x000f_ffff_ffff_f000;

/// The outcome of translating a linear address for an access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Gpa(u64),
    NotPresent,
    Reserved,
    NonCanonical,
    Denied,
    /// The 8-byte word at this address, which holds an entry, can't be read.
    Unreadable(u64),
}

/// hv-guest's result for a translation, as an outcome.
pub fn outcome(r: Result<u64, Fault>) -> Outcome {
    match r {
        Ok(gpa) => Outcome::Gpa(gpa),
        Err(Fault::NotPresent) => Outcome::NotPresent,
        Err(Fault::ReservedBit) => Outcome::Reserved,
        Err(Fault::NonCanonical) => Outcome::NonCanonical,
        Err(Fault::Denied) => Outcome::Denied,
        Err(Fault::Unreadable(gpa)) => Outcome::Unreadable(gpa),
    }
}

/// The page that a walk reaches, with the rights of the entries it used.
struct Leaf {
    gpa: u64,
    writable: bool,
    user: bool,
    execute_disable: bool,
    key: u64,
}

/// The page at `gpa`, with R/W and U/S from `rights`, the AND of the entries used.
fn leaf(gpa: u64, rights: u64, execute_disable: bool, key: u64) -> Leaf {
    Leaf {
        gpa,
        writable: rights & 2 != 0,
        user: rights & 4 != 0,
        execute_disable,
        key,
    }
}

/// A guest: its memory, as 8-byte words that may be unreadable, its features, and its registers.
pub struct Guest<'a> {
    pub read: &'a dyn Fn(u64) -> Option<u64>,
    pub features: Features,
    pub regs: Regs,
}

impl Guest<'_> {
    fn read64(&self, gpa: u64) -> Result<u64, Outcome> {
        (self.read)(gpa).ok_or(Outcome::Unreadable(gpa))
    }

    fn read32(&self, gpa: u64) -> Result<u64, Outcome> {
        Ok((self.read64(gpa & !7)? >> (8 * (gpa & 4))) & 0xffff_ffff)
    }

    /// Bits 63:MAXPHYADDR.
    fn above_maxphyaddr(&self) -> u64 {
        !0u64 << self.features.maxphyaddr
    }

    /// Bit 63 if IA32_EFER.NXE = 0, where it's reserved.
    fn xd_reserved(&self) -> u64 {
        u64::from(self.regs.efer & NXE == 0) << 63
    }

    /// 32-bit paging (§5.3): 4-byte entries, and 4-MByte pages with CR4.PSE.
    fn walk_32(&self, la: u64) -> Result<Leaf, Outcome> {
        let r = &self.regs;
        let pde = self.read32((r.cr3 & 0xffff_f000) + 4 * ((la >> 22) & 0x3ff))?;
        if pde & 1 == 0 {
            return Err(Outcome::NotPresent);
        }
        if r.cr4 & PSE != 0 && pde & 0x80 != 0 {
            let f = &self.features;
            let m = if f.pse36 {
                f.maxphyaddr.clamp(32, 40)
            } else {
                32
            };
            if pde & ((1u64 << 22) - (1u64 << (m - 19))) != 0 {
                return Err(Outcome::Reserved);
            }
            let gpa = (pde & 0xffc0_0000) | (((pde >> 13) & 0xff) << 32) | (la & 0x3f_ffff);
            return Ok(leaf(gpa, pde, false, 0));
        }
        let pte = self.read32((pde & 0xffff_f000) + 4 * ((la >> 12) & 0x3ff))?;
        if pte & 1 == 0 {
            return Err(Outcome::NotPresent);
        }
        Ok(leaf(
            (pte & 0xffff_f000) | (la & 0xfff),
            pde & pte,
            false,
            0,
        ))
    }

    /// PAE paging (§5.4), from the PDPTE registers.
    fn walk_pae(&self, la: u64) -> Result<Leaf, Outcome> {
        let pdpte = self.regs.pdptes[((la >> 30) & 3) as usize];
        if pdpte & 1 == 0 {
            return Err(Outcome::NotPresent);
        }
        if pdpte & (0x1e6 | self.above_maxphyaddr()) != 0 {
            return Err(Outcome::Reserved);
        }
        let reserved = (self.above_maxphyaddr() & !(1 << 63)) | self.xd_reserved();
        let pde = self.read64((pdpte & ADDRESS) + 8 * ((la >> 21) & 0x1ff))?;
        if pde & 1 == 0 {
            return Err(Outcome::NotPresent);
        }
        let large = pde & 0x80 != 0;
        if pde & reserved != 0 || (large && pde & 0x1f_e000 != 0) {
            return Err(Outcome::Reserved);
        }
        if large {
            let gpa = (pde & ADDRESS & !0x1f_ffff) | (la & 0x1f_ffff);
            return Ok(leaf(gpa, pde, pde >> 63 != 0, 0));
        }
        let pte = self.read64((pde & ADDRESS) + 8 * ((la >> 12) & 0x1ff))?;
        if pte & 1 == 0 {
            return Err(Outcome::NotPresent);
        }
        if pte & reserved != 0 {
            return Err(Outcome::Reserved);
        }
        Ok(leaf(
            (pte & ADDRESS) | (la & 0xfff),
            pde & pte,
            (pde | pte) >> 63 != 0,
            0,
        ))
    }

    /// 4-level and 5-level paging (§5.5). AMD's processors also reserve bit 8 of a PML5E and of a
    /// PML4E (APM Vol. 2 Figures 5-19 and 5-20).
    fn walk_long(&self, la: u64) -> Result<Leaf, Outcome> {
        let (width, levels) = if self.regs.cr4 & LA57 != 0 {
            (57, 5)
        } else {
            (48, 4)
        };
        if (((la << (64 - width)) as i64) >> (64 - width)) as u64 != la {
            return Err(Outcome::NonCanonical);
        }
        let above = (self.above_maxphyaddr() & ((1 << 52) - 1)) | self.xd_reserved();
        let top = if self.features.amd { 0x180 } else { 0x80 };
        let (mut rights, mut execute_disable) = (6, false);
        let mut table = self.regs.cr3 & ADDRESS;
        for level in (1..=levels).rev() {
            let shift = 12 + 9 * (level - 1);
            let entry = self.read64(table + 8 * ((la >> shift) & 0x1ff))?;
            if entry & 1 == 0 {
                return Err(Outcome::NotPresent);
            }
            let ps = entry & 0x80 != 0;
            let reserved = above
                | match (level, ps) {
                    (4.., _) => top,
                    (3, true) if !self.features.page_1g => 0x80,
                    (3, true) => 0x3fff_e000,
                    (2, true) => 0x1f_e000,
                    _ => 0,
                };
            if entry & reserved != 0 {
                return Err(Outcome::Reserved);
            }
            rights &= entry;
            execute_disable |= entry >> 63 != 0;
            if level == 1 || ps {
                let offset = (1u64 << shift) - 1;
                let gpa = (entry & ADDRESS & !offset) | (la & offset);
                return Ok(leaf(gpa, rights, execute_disable, (entry >> 59) & 0xf));
            }
            table = entry & ADDRESS;
        }
        unreachable!("level 1 always maps a page")
    }

    /// Whether `leaf` permits access `a` (§5.6), with protection keys only if `keyed`.
    fn permitted(&self, leaf: &Leaf, a: Access, keyed: bool) -> bool {
        let r = &self.regs;
        let wp = r.cr0 & WP != 0;
        let supervisor = !a.cpl3 || a.implicit;
        let smap_blocks = r.cr4 & SMAP != 0 && leaf.user && !(a.ac && !a.implicit);
        let rights = match a.kind {
            AccessKind::Read if supervisor => !smap_blocks,
            AccessKind::Write if supervisor => !smap_blocks && (!wp || leaf.writable),
            AccessKind::Read => leaf.user,
            AccessKind::Write => leaf.user && leaf.writable,
            AccessKind::Execute => {
                let xd = r.efer & NXE != 0 && leaf.execute_disable;
                let smep = supervisor && r.cr4 & SMEP != 0 && leaf.user;
                !xd && !smep && (supervisor || leaf.user)
            }
        };
        if !rights || !keyed || a.kind == AccessKind::Execute {
            return rights;
        }
        let (enabled, keys) = if leaf.user {
            (r.cr4 & PKE != 0, u64::from(r.pkru))
        } else {
            (r.cr4 & PKS != 0, r.pkrs)
        };
        let access_disable = (keys >> (2 * leaf.key)) & 1 != 0;
        let write_disable = (keys >> (2 * leaf.key + 1)) & 1 != 0;
        let write = a.kind == AccessKind::Write;
        !enabled || (!access_disable && !(write && write_disable && (!supervisor || wp)))
    }

    /// Translates `la` for access `a` in the paging mode that the registers select (Table 5-1).
    pub fn translate(&self, la: u64, a: Access) -> Outcome {
        let r = &self.regs;
        if r.cr0 & PG == 0 {
            return Outcome::Gpa(la & 0xffff_ffff);
        }
        let long = r.cr4 & PAE != 0 && r.efer & LME != 0;
        let walk = if r.cr4 & PAE == 0 {
            self.walk_32(la)
        } else if !long {
            self.walk_pae(la)
        } else {
            self.walk_long(la)
        };
        match walk {
            Err(outcome) => outcome,
            Ok(leaf) if self.permitted(&leaf, a, long) => Outcome::Gpa(leaf.gpa),
            Ok(_) => Outcome::Denied,
        }
    }

    /// The bytes of the instruction at `rip` in `cs` that an instruction fetch at CPL 3 (if
    /// `cpl3`) or at CPL 0 to 2 could fetch, up to the first byte that it can't.
    pub fn fetch(&self, cs: &CodeSegment, rip: u64, cpl3: bool) -> Vec<u8> {
        let long = self.regs.efer & LMA != 0 && cs.long && !cs.default_big;
        let fetch = Access {
            kind: AccessKind::Execute,
            cpl3,
            implicit: false,
            ac: false,
        };
        let mut bytes = Vec::new();
        for i in 0..15 {
            let Some(offset) = rip.checked_add(i) else {
                break;
            };
            if !long && offset > u64::from(cs.limit) {
                break;
            }
            let la = if long {
                offset
            } else {
                cs.base.wrapping_add(offset) & 0xffff_ffff
            };
            let Outcome::Gpa(gpa) = self.translate(la, fetch) else {
                break;
            };
            let Some(word) = (self.read)(gpa & !7) else {
                break;
            };
            bytes.push((word >> (8 * (gpa & 7))) as u8);
        }
        bytes
    }
}
