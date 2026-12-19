// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Random guests for differential tests and fuzzing: memory whose words look like paging-structure
//! entries, and registers, addresses, and accesses that reach every paging mode.

use hv_guest::access::{Access, AccessKind};
use hv_guest::fetch::CodeSegment;
use hv_guest::memory::GpaReader;
use hv_guest::regs::{Features, Regs};

/// A source of 64-bit values.
pub trait Source {
    fn next(&mut self) -> u64;

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn chance(&mut self, num: u64, den: u64) -> bool {
        self.below(den) < num
    }

    /// `bits`, or 0, with even odds.
    fn some(&mut self, bits: u64) -> u64 {
        bits * u64::from(self.chance(1, 2))
    }
}

/// The splitmix64 finalizer.
pub fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The splitmix64 generator.
pub struct SplitMix(pub u64);

impl Source for SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        mix(self.0)
    }
}

/// Guest memory in which every 8-byte word is a pseudo-random function of its address. Most words
/// are present entries that point at one of 64 tables, so that walks of every depth occur; some
/// are absent, have PS, XD, or reserved or high address bits set, or can't be read.
#[derive(Clone, Copy, Debug)]
pub struct World {
    pub seed: u64,
}

impl World {
    pub fn word(&self, gpa: u64) -> Option<u64> {
        let h = mix(self.seed ^ mix(gpa));
        // `bits` if bits `shift` and up of `h` are a multiple of `n`, and 0 otherwise.
        let one_in =
            |n: u64, shift: u32, bits: u64| bits * u64::from((h >> shift).is_multiple_of(n));
        let table = (((h >> 8) % 64) << 12) | (mix(h) & 0xfff) | 1;
        let cleared = table & !one_in(10, 20, 1) & !one_in(2, 44, 0x80);
        let high = one_in(16, 28, mix(h ^ 1) & 0x7ff0_0000_0000_0000) | one_in(8, 24, 1 << 63);
        let wide = one_in(16, 32, mix(h ^ 2) & 0x000f_ffff_ffff_f000);
        let low = one_in(16, 36, 1 << (13 + (h >> 40) % 17));
        (!h.is_multiple_of(50)).then_some(cleared | high | wide | low)
    }
}

impl GpaReader for World {
    fn read_u64(&self, gpa: u64) -> Option<u64> {
        self.word(gpa)
    }
}

/// A guest, an access through a linear address, and an instruction to fetch.
#[derive(Clone, Copy, Debug)]
pub struct Scenario {
    pub world: World,
    pub features: Features,
    pub regs: Regs,
    pub la: u64,
    pub access: Access,
    pub cs: CodeSegment,
    pub rip: u64,
    pub cpl3: bool,
}

/// `v` sign-extended from bit `width - 1`.
fn canonical(v: u64, width: u32) -> u64 {
    (((v << (64 - width)) as i64) >> (64 - width)) as u64
}

/// A random scenario. Paging is on 9 times in 10, and the paging mode, its controls, the
/// processor's vendor, and the protection keys are uniformly random.
pub fn scenario(src: &mut impl Source) -> Scenario {
    let world = World { seed: src.next() };
    let maxphyaddr = [32, 36, 39, 40, 46, 48, 52][src.below(7) as usize];
    let (page_1g, pse36, amd) = (src.chance(1, 2), src.chance(1, 2), src.chance(1, 2));
    let features = Features {
        maxphyaddr,
        page_1g,
        pse36,
        amd,
    };
    let paging = (1 << 31) * u64::from(src.chance(9, 10));
    let pae = src.some(1 << 5);
    let lme = if pae != 0 { src.some(1 << 8) } else { 0 };
    let lma = u64::from(lme != 0 && paging != 0) << 10;
    let cr0 = 1 | paging | src.some(1 << 16);
    let cr4 = pae | src.some(1 << 4) | src.some(1 << 12) | src.some(1 << 20);
    let cr4 = cr4 | src.some(1 << 21) | src.some(1 << 22) | src.some(1 << 24);
    let efer = lme | lma | src.some(1 << 11);
    let far = (src.next() & 0x000f_ffff_ffff_f000) * u64::from(src.chance(1, 8));
    let cr3 = (src.below(64) << 12) | (src.next() & 0xfff) | far;
    let mut pdptes = [0; 4];
    for pdpte in &mut pdptes {
        // Loading a PDPTE that sets a reserved bit faults, so most clear them.
        let reserved = 0x1e6 * u64::from(src.chance(7, 8));
        *pdpte = world.word(src.next() & !7).unwrap_or(0) & !reserved;
    }
    let (pkru, pkrs) = (src.next() as u32, src.next() & 0xffff_ffff);
    let regs = Regs {
        cr0,
        cr3,
        cr4,
        efer,
        pdptes,
        pkru,
        pkrs,
    };
    let la = match src.below(4) {
        0 => src.next(),
        1 => src.next() & 0xffff_ffff,
        2 => canonical(src.next(), 48),
        _ => canonical(src.next(), 57),
    };
    let kind = [AccessKind::Read, AccessKind::Write, AccessKind::Execute][src.below(3) as usize];
    let (cpl3, implicit, ac) = (src.chance(1, 2), src.chance(1, 10), src.chance(1, 2));
    let access = Access {
        kind,
        cpl3,
        implicit,
        ac,
    };
    let base = src.next() & 0xffff_ffff;
    let base = src.some(base);
    let limit = if src.chance(1, 2) {
        u32::MAX
    } else {
        src.next() as u32
    };
    let (long, default_big) = (src.chance(3, 4), src.chance(1, 4));
    let cs = CodeSegment {
        base,
        limit,
        long,
        default_big,
    };
    // Outside 64-bit mode, bits 63:32 of RIP are 0.
    let page = if src.chance(1, 4) {
        canonical(src.next(), 48)
    } else {
        src.next() & 0xffff_ffff
    };
    let rip = (page & !0xfff) | (0xff0 + src.below(16));
    Scenario {
        world,
        features,
        regs,
        la,
        access,
        cs,
        rip,
        cpl3: src.chance(1, 2),
    }
}
