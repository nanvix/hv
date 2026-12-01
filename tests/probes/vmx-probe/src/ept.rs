//! A small EPT: the low 4 GiB identity-mapped with 2 MiB pages (WB below `ram_top`, UC above),
//! with 4 KiB splits on demand for remap and violation tests.

use crate::mem;

pub const R: u64 = 1 << 0;
pub const W: u64 = 1 << 1;
pub const X: u64 = 1 << 2;
pub const RWX: u64 = R | W | X;
pub const MT_UC: u64 = 0;
pub const MT_WB: u64 = 6 << 3;
const LARGE: u64 = 1 << 7;
const ADDR: u64 = 0x000f_ffff_ffff_f000;

pub struct Ept {
    pub pml4: u64,
    pds: [u64; 4],
}

impl Ept {
    pub fn identity(ram_top: u64) -> Self {
        let pml4 = mem::alloc(1);
        let pdpt = mem::alloc(1);
        let mut pds = [0u64; 4];
        // SAFETY: freshly allocated, probe-owned table pages.
        unsafe {
            *(pml4 as *mut u64) = pdpt | RWX;
            for (i, pd) in pds.iter_mut().enumerate() {
                *pd = mem::alloc(1);
                *((pdpt as *mut u64).add(i)) = *pd | RWX;
                for j in 0..512u64 {
                    let gpa = (i as u64) << 30 | j << 21;
                    let mt = if gpa < ram_top { MT_WB } else { MT_UC };
                    *((*pd as *mut u64).add(j as usize)) = gpa | LARGE | mt | RWX;
                }
            }
        }
        Self { pml4, pds }
    }

    /// EPTP: write-back paging structures, 4-level walk.
    pub fn eptp(&self) -> u64 {
        self.pml4 | (3 << 3) | 6
    }

    /// Returns the 4 KiB entry that maps `gpa` (< 4 GiB), splitting its 2 MiB page if needed.
    pub fn pte(&mut self, gpa: u64) -> *mut u64 {
        let pd = self.pds[(gpa >> 30) as usize] as *mut u64;
        // SAFETY: probe-owned table pages; indices are masked into range.
        unsafe {
            let pde = pd.add(((gpa >> 21) & 0x1ff) as usize);
            if *pde & LARGE != 0 {
                let base = *pde & ADDR & !0x1f_ffff;
                let flags = *pde & 0x7f & !LARGE;
                let pt = mem::alloc(1);
                for k in 0..512u64 {
                    *((pt as *mut u64).add(k as usize)) = (base + (k << 12)) | (flags & !LARGE);
                }
                *pde = pt | RWX;
            }
            ((*pde & ADDR) as *mut u64).add(((gpa >> 12) & 0x1ff) as usize)
        }
    }

    pub fn map_4k(&mut self, gpa: u64, hpa: u64, perms: u64) {
        let pte = self.pte(gpa);
        // SAFETY: `pte` points into a probe-owned page table.
        unsafe { *pte = (hpa & ADDR) | MT_WB | perms };
    }

    pub fn unmap_4k(&mut self, gpa: u64) {
        let pte = self.pte(gpa);
        // SAFETY: `pte` points into a probe-owned page table.
        unsafe { *pte = 0 };
    }
}
