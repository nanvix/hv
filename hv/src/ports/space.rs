// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Children's address spaces: hv-partition's `AddressSpace` port over hv-ept's `Child`, in the
//! nested format `F` of the backend that runs the children (`ChildFormat`). Each child's tables
//! come from the deposit pool, charged to the child, and hv reaches them through its direct map.
//! The adapter only forwards: `Child`'s verified contracts are the port's (docs/TRUSTED.md, "hv
//! wiring").

use hv_ept::child::{self, Child};
use hv_hwspec::svm::npt::NptCaps;
use hv_intrinsics::cpu;
use hv_mm::frames::Frames;
use hv_paging::ept::Ept;
use hv_paging::mem::{DirectLoad, DirectMem, FrameAlloc};
use hv_paging::nested::Nested;
use hv_paging::npt::{Npt, fault};
use hv_partition::ports::{AddressSpace, NoMemory, Rights};

use crate::log::error;
use crate::{memory, stop, svm, vmx};

/// CPUID.01H:EDX[27], self-snoop: where it's set, a child's PAT applies to its write-back pages.
const SELF_SNOOP: u32 = 1 << 27;

/// CPUID 8000_0001H:EDX[26], 1-GByte pages.
const PAGE_1G: u32 = 1 << 26;

/// A child's address space, in nested format `F`.
pub struct Space<F: ChildFormat>(Child<F, DirectMem>);

/// What a child's tables in a nested format take from the backend that walks them, for
/// hv-ept's `Child::new`: the physical-address width that their entries hold, whether the child's
/// PAT applies to its write-back pages, and whether a large page may be one 2 MiB leaf. Only these
/// differ by backend; the rest of the adapter is the format's.
pub trait ChildFormat: Nested {
    /// The width, the PAT's application, and large leaves, for child `p`'s new tables. Stops hv
    /// where the backend can't give them.
    fn params(p: u16) -> (u64, bool, bool);

    /// Whether an entry that this CPU's walk of `gpa` reads in the tables in this format whose root
    /// is at `root` sets a reserved bit, as `load` finds them: a child's tables or the root's. It
    /// tells whose fault a nested fault is that the processor reports with one.
    fn malformed(load: &DirectLoad, root: u64, gpa: u64) -> bool;
}

impl ChildFormat for Ept {
    fn params(p: u16) -> (u64, bool, bool) {
        // An EPT entry holds only the address bits that TME-MK's key IDs leave: the width that
        // VMX's shared capabilities give (`phys_width`), which the root's EPT uses too. This CPU
        // runs the root's VMCALL, so it runs guests and has them.
        let Some(maxphyaddr) = vmx::shared().map(|caps| caps.phys_width) else {
            stop::fatal(|| error!("child {p}'s EPT: this CPU has no shared VMX capabilities"))
        };
        if !(36..=52).contains(&maxphyaddr) {
            stop::fatal(|| error!("child {p}'s EPT: the physical-address width is {maxphyaddr}"));
        }
        let guest_pat = cpu::cpuid(1, 0).edx & SELF_SNOOP != 0;
        // Until every CPU has said whether it enumerates PSCHANGE_MC_NO, assume one doesn't.
        let large_leaves = vmx::large_leaves().unwrap_or(false);
        (maxphyaddr, guest_pat, large_leaves)
    }

    fn malformed(_: &DirectLoad, _: u64, _: u64) -> bool {
        // A malformed EPT entry has an exit of its own, the misconfiguration.
        false
    }
}

impl ChildFormat for Npt {
    fn params(p: u16) -> (u64, bool, bool) {
        // An NPT entry holds only the address bits that memory encryption leaves: the width that
        // SVM's shared capabilities give (`phys_width`), which the root's NPT uses too. This CPU
        // runs the root's VMMCALL, so it runs guests and has them.
        let Some(maxphyaddr) = svm::shared().map(|caps| caps.phys_width) else {
            stop::fatal(|| error!("child {p}'s NPT: this CPU has no shared SVM capabilities"))
        };
        if !(36..=52).contains(&maxphyaddr) {
            stop::fatal(|| error!("child {p}'s NPT: the physical-address width is {maxphyaddr}"));
        }
        // An NPT can't override the child's PAT, which always applies (`Child::new`). Its tables
        // take long mode's format, whose level-2 entries map 2 MiB pages on every processor with
        // nested paging, and the processors that hv runs SVM on, AMD's and Hygon's, aren't
        // affected by iTLB multihit, so a large page is one 2 MiB leaf.
        (maxphyaddr, true, true)
    }

    fn malformed(load: &DirectLoad, root: u64, gpa: u64) -> bool {
        // hv runs with 4-level paging and EFER.NXE set (`paging::enter`), and a CPU that runs
        // guests has the shared width.
        let caps = NptCaps {
            page_1g: cpu::cpuid(0x8000_0001, 0).edx & PAGE_1G != 0,
            phys_width: svm::shared().map_or(52, |caps| caps.phys_width),
            nxe: true,
            la57: false,
        };
        fault::malformed_in(load, root, gpa, &caps).0
    }
}

/// The deposit pool, charged to child `p`: the allocator of each change to `p`'s tables.
struct Pool<'a> {
    frames: &'a mut Frames,
    p: u16,
}

impl FrameAlloc for Pool<'_> {
    fn alloc(&mut self) -> Option<u64> {
        self.frames.take(self.p).ok().map(|frame| frame << 12)
    }

    fn release(&mut self, frame: u64) {
        let p = self.p;
        if self.frames.release(frame >> 12, p).is_err() {
            stop::fatal(|| {
                error!("child {p}'s tables returned frame {frame:#x}, which they didn't hold")
            });
        }
    }
}

/// The direct map's offset: hv reaches frame `f` at `f` plus it.
fn offset() -> u64 {
    memory::virt(0) as u64
}

/// Entry loads through hv's direct map, for a walk of a child's nested tables (EPT, or NPT under
/// SVM) that takes no lock, as world-switch's check of a spurious nested fault and a child's fetch
/// port (`world::fetch`) do. Call it once hv runs on its own page tables.
///
/// # Safety
///
/// Every walk through the loader must read only a child's nested tables, and must end before the
/// walking CPU refreshes its shootdown generation: the CPU withholds the refresh while it walks
/// (`DirectMem::loads`). A walk reaches only the child's tables, or tables that it unlinked
/// meanwhile, which then stay in the pool, and the direct map maps all of them read-write.
pub unsafe fn direct_load() -> DirectLoad {
    // SAFETY: the caller keeps `DirectMem::loads`' obligations, as this function's own say.
    unsafe { DirectMem::new(offset()).loads() }
}

fn to_child(rights: Rights) -> child::Rights {
    child::Rights {
        read: rights.read,
        write: rights.write,
        execute: rights.execute,
    }
}

fn from_child(rights: child::Rights) -> Rights {
    Rights {
        read: rights.read,
        write: rights.write,
        execute: rights.execute,
    }
}

impl<F: ChildFormat> AddressSpace for Space<F> {
    type F = F;

    fn new(frames: &mut Frames, p: u16) -> Result<Self, NoMemory> {
        // SAFETY: the memory adopts only the child's tables, which come from the deposit pool:
        // RAM that hv uses for nothing else while the tables hold it, and that hv's direct map
        // maps read-write at its address plus the offset.
        let mem = unsafe { DirectMem::new(offset()) };
        let (maxphyaddr, guest_pat, large_leaves) = F::params(p);
        Child::new(
            mem,
            &mut Pool { frames, p },
            maxphyaddr,
            guest_pat,
            large_leaves,
        )
        .map(Space)
        .map_err(|_| NoMemory)
    }

    fn root(&self) -> u64 {
        self.0.root()
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn lookup(&self, gfn: u64) -> Option<(u64, Rights)> {
        self.0
            .lookup(gfn)
            .map(|(frame, rights)| (frame, from_child(rights)))
    }

    fn map(
        &mut self,
        frames: &mut Frames,
        p: u16,
        gfn: u64,
        frame: u64,
        rights: Rights,
    ) -> Result<(), NoMemory> {
        self.0
            .map(&mut Pool { frames, p }, gfn, frame, to_child(rights))
            .map_err(|_| NoMemory)
    }

    fn unmap(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> Option<u64> {
        self.0.unmap(&mut Pool { frames, p }, gfn)
    }

    fn protect(&mut self, gfn: u64, rights: Rights) {
        self.0.protect(gfn, to_child(rights))
    }

    fn large_base(&self, gfn: u64) -> Option<u64> {
        self.0.large_base(gfn)
    }

    fn maps_any(&self, gfn: u64) -> bool {
        self.0.maps_any(gfn)
    }

    fn map_large(
        &mut self,
        frames: &mut Frames,
        p: u16,
        gfn: u64,
        frame: u64,
        rights: Rights,
    ) -> Result<(), NoMemory> {
        self.0
            .map_large(&mut Pool { frames, p }, gfn, frame, to_child(rights))
            .map_err(|_| NoMemory)
    }

    fn unmap_large(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> Option<u64> {
        self.0.unmap_large(&mut Pool { frames, p }, gfn)
    }

    fn protect_large(&mut self, gfn: u64, rights: Rights) {
        self.0.protect_large(gfn, to_child(rights))
    }

    fn destroy(self, frames: &mut Frames, p: u16) {
        self.0.destroy(&mut Pool { frames, p })
    }
}
