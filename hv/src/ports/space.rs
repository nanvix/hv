// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Children's address spaces: hv-partition's `AddressSpace` port over hv-ept's `ChildEpt`. Each
//! child's tables come from the deposit pool, charged to the child, and hv reaches them through
//! its direct map. The adapter only forwards: `ChildEpt`'s verified contracts are the port's
//! (docs/TRUSTED.md, "hv wiring").

use hv_ept::child::{self, ChildEpt};
use hv_intrinsics::cpu;
use hv_mm::frames::Frames;
use hv_paging::mem::{DirectLoad, DirectMem, FrameAlloc};
use hv_partition::ports::{AddressSpace, NoMemory, Rights};

use crate::log::error;
use crate::{memory, stop, vmx};

/// CPUID.01H:EDX[27], self-snoop: where it's set, a child's PAT applies to its write-back pages.
const SELF_SNOOP: u32 = 1 << 27;

/// A child's address space.
pub struct Space(ChildEpt<DirectMem>);

/// The deposit pool, charged to child `p`: the allocator of each change to `p`'s EPT.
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
                error!("child {p}'s EPT returned frame {frame:#x}, which it didn't hold")
            });
        }
    }
}

/// The direct map's offset: hv reaches frame `f` at `f` plus it.
fn offset() -> u64 {
    memory::virt(0) as u64
}

/// Entry loads through hv's direct map, for a walk of a child's EPT that takes no lock, as
/// world-switch's check of a spurious EPT violation does. Call it once hv runs on its own page
/// tables.
///
/// # Safety
///
/// Every walk through the loader must read only a child's EPT, and must end before the walking
/// CPU refreshes its shootdown generation: the CPU withholds the refresh while it walks
/// (`DirectMem::loads`). A walk reaches only the child's tables, or tables that it unlinked
/// meanwhile, which then stay in the pool, and the direct map maps all of them read-write.
#[allow(
    dead_code,
    reason = "world-switch's check of a spurious EPT violation, on DispatchVp's way, uses it"
)]
pub unsafe fn direct_load() -> DirectLoad {
    // SAFETY: the caller keeps `DirectMem::loads`' obligations, as this function's own say.
    unsafe { DirectMem::new(offset()).loads() }
}

fn to_ept(rights: Rights) -> child::Rights {
    child::Rights {
        read: rights.read,
        write: rights.write,
        execute: rights.execute,
    }
}

fn from_ept(rights: child::Rights) -> Rights {
    Rights {
        read: rights.read,
        write: rights.write,
        execute: rights.execute,
    }
}

impl AddressSpace for Space {
    fn new(frames: &mut Frames, p: u16) -> Result<Self, NoMemory> {
        // SAFETY: the memory adopts only the child's tables, which come from the deposit pool:
        // RAM that hv uses for nothing else while the EPT holds it, and that hv's direct map
        // maps read-write at its address plus the offset.
        let mem = unsafe { DirectMem::new(offset()) };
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
        ChildEpt::new(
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
            .map(|(frame, rights)| (frame, from_ept(rights)))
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
            .map(&mut Pool { frames, p }, gfn, frame, to_ept(rights))
            .map_err(|_| NoMemory)
    }

    fn unmap(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> Option<u64> {
        self.0.unmap(&mut Pool { frames, p }, gfn)
    }

    fn protect(&mut self, gfn: u64, rights: Rights) {
        self.0.protect(gfn, to_ept(rights))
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
            .map_large(&mut Pool { frames, p }, gfn, frame, to_ept(rights))
            .map_err(|_| NoMemory)
    }

    fn unmap_large(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> Option<u64> {
        self.0.unmap_large(&mut Pool { frames, p }, gfn)
    }

    fn protect_large(&mut self, gfn: u64, rights: Rights) {
        self.0.protect_large(gfn, to_ept(rights))
    }

    fn destroy(self, frames: &mut Frames, p: u16) {
        self.0.destroy(&mut Pool { frames, p })
    }
}
