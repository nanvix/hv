// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VPs (docs/hvdrv.md, "VPs and the run loop"): what hvdrv tracks of each VP of a partition's, and
//! its run page, which the VMM maps.

use core::{
    mem::{self, ManuallyDrop, offset_of},
    sync::atomic::{AtomicU8, AtomicU32, AtomicU64, Ordering},
};

use kernel::{
    mm::virt::{VmaNew, flags},
    page::{PAGE_SIZE, Page},
    prelude::*,
    sync::Arc,
};

use crate::{
    halt::Halt,
    helpers,
    hv_abi::{
        hypercall::{CallCode, Status},
        message::MessageType,
        partition::PartitionId,
        run_page::ControlPage,
        vp::{CreateVpInput, VpIndex, WakeSet},
    },
    hypercall::{self, Pages},
    partition::Partition,
    uapi,
};

/// hv doesn't have the VP yet, or anymore: hvdrv owns its run page alone.
const OFF: u8 = 0;
/// hv has the VP, which no thread runs.
const IDLE: u8 = 1;
/// A thread runs the VP, or deletes it.
const BUSY: u8 = 2;

/// The offsets of `immediate_exit`, the deadline, `armed`, and the wake set in the control page.
const IMMEDIATE_EXIT: usize = offset_of!(ControlPage, immediate_exit);
const DEADLINE: usize = offset_of!(ControlPage, deadline);
const ARMED: usize = offset_of!(ControlPage, armed);
const WAKE: usize = offset_of!(ControlPage, wake);

/// A VP of a partition's, and its run page: the two pages that hv's `CreateVp` registers.
pub(crate) struct Vp {
    pub(crate) index: VpIndex,
    /// Where the VMM maps the run page: an `mmap` offset in pages, unique in the file.
    pub(crate) offset: u64,
    /// The control page and the register page. hvdrv frees them only once hv has released them;
    /// a mapping of the VMM's keeps them until it goes.
    run_page: ManuallyDrop<[Page; 2]>,
    state: AtomicU8,
    /// Where the VP's thread sleeps while hv reports the VP halted (stage B).
    pub(crate) halt: Pin<KBox<Halt>>,
}

impl Vp {
    /// Claims the VP for the calling thread, which runs it or deletes it: fails with `EBUSY` while
    /// another thread has it, and with `ENOENT` once hv deleted it.
    pub(crate) fn claim(&self) -> Result<Claim<'_>> {
        match self
            .state
            .compare_exchange(IDLE, BUSY, Ordering::Acquire, Ordering::Relaxed)
        {
            Ok(_) => Ok(Claim(self)),
            Err(OFF) => Err(ENOENT),
            Err(_) => Err(EBUSY),
        }
    }

    /// Deletes the VP from `partition`, unless a thread runs it (`EBUSY`). Returns the status of
    /// `DeleteVp`.
    fn delete(&self, partition: PartitionId) -> Result<Status> {
        let claim = self.claim()?;
        let status = self.delete_claimed(partition);
        if status == Status::SUCCESS {
            mem::forget(claim);
        }
        Ok(status)
    }

    /// Deletes the VP, which the calling thread has claimed, from `partition`: the VP is off once hv
    /// deleted it, and stays claimed if hv refused. Returns the status of `DeleteVp`.
    fn delete_claimed(&self, partition: PartitionId) -> Status {
        let (status, _) = hypercall::fast(CallCode::DELETE_VP, partition.0, self.index.0.into());
        if status == Status::SUCCESS {
            self.state.store(OFF, Ordering::Release);
        }
        status
    }

    /// The control page's address.
    fn control(&self) -> *mut u8 {
        // SAFETY: The control page is a page of the kernel's.
        let address = unsafe { helpers::hvdrv_page_address(self.run_page[0].as_ptr()) };
        address.cast()
    }

    /// The run page's `immediate_exit`, which the VMM sets to stop a run.
    pub(crate) fn immediate_exit(&self) -> bool {
        // SAFETY: The byte is in the control page, which the VMM writes at any time: hvdrv reads
        // it atomically.
        let flag = unsafe { &*self.control().add(IMMEDIATE_EXIT).cast::<AtomicU8>() };
        flag.load(Ordering::Relaxed) != 0
    }

    /// A shutdown can supersede an interrupted return after another VP has accepted an IPI.
    pub(crate) fn shutdown_exit(&self) -> bool {
        const KIND: usize = offset_of!(ControlPage, message.header.kind);
        // SAFETY: The message kind is an aligned u32 in the shared control page. Read it once.
        let kind = unsafe { &*self.control().add(KIND).cast::<AtomicU32>() };
        kind.load(Ordering::Relaxed) == MessageType::UNRECOVERABLE_EXCEPTION.0
    }

    /// The run page's wake set, which hv writes as a dispatch returns (stage B). The VMM can write
    /// it too, so hvdrv reads it once for each return that carries one.
    pub(crate) fn wake_set(&self) -> WakeSet {
        let mut set = WakeSet::default();
        for (k, bytes) in set.0.chunks_exact_mut(8).enumerate() {
            bytes.copy_from_slice(
                &self
                    .word(WAKE + 8 * k)
                    .load(Ordering::Relaxed)
                    .to_le_bytes(),
            );
        }
        set
    }

    /// Arms the VP's timer at the deadline that the run page reported as its last dispatch
    /// returned, which hvdrv read once then, and tells hv in the run page's `armed` (stage B).
    /// `offlined` counts the current CPU's offlinings ([`Halt::arm`]).
    pub(crate) fn arm(&self, tsc_khz: u64, offlined: u64) {
        let armed = self.halt.arm(tsc_khz, offlined);
        self.word(ARMED).store(armed, Ordering::Relaxed);
    }

    /// The run page's deadline, which hv writes as a dispatch returns (stage B).
    pub(crate) fn deadline(&self) -> u64 {
        self.word(DEADLINE).load(Ordering::Relaxed)
    }

    /// The 8-byte word at `offset` in the control page.
    fn word(&self, offset: usize) -> &AtomicU64 {
        // SAFETY: The callers' words are in the control page, 8-byte aligned, and the VMM writes
        // them at any time: hvdrv accesses them atomically.
        unsafe { &*self.control().add(offset).cast::<AtomicU64>() }
    }

    /// Maps the run page into `vma`, which must be shared, as large as the run page, and not
    /// executable.
    pub(crate) fn map(&self, vma: &VmaNew) -> Result {
        let shared = vma.flags() & flags::SHARED != 0;
        if vma.end() - vma.start() != uapi::RUN_PAGE_SIZE || !shared {
            return Err(EINVAL);
        }
        vma.try_clear_mayexec()?;
        vma.set_dontexpand();
        vma.set_dontcopy();
        vma.set_dontdump();
        let vma = vma.set_mixedmap();
        let addresses = (vma.start()..).step_by(PAGE_SIZE);
        for (address, page) in addresses.zip(self.run_page.iter()) {
            vma.vm_insert_page(address, page)?;
        }
        Ok(())
    }
}

impl Drop for Vp {
    fn drop(&mut self) {
        if *self.state.get_mut() != OFF {
            // hv may still write the run page, so it must never return to the kernel.
            pr_err!("VP {} keeps its run page, which hv has\n", self.index.0);
            return;
        }
        // SAFETY: hv doesn't have the run page, and this is the last use of it.
        unsafe { ManuallyDrop::drop(&mut self.run_page) };
    }
}

/// A thread's claim on a VP, which it runs or deletes: the VP is idle again when it goes.
pub(crate) struct Claim<'a>(&'a Vp);

impl Drop for Claim<'_> {
    fn drop(&mut self) {
        self.0.state.store(IDLE, Ordering::Release);
    }
}

/// A VP that `CREATE_VP` created, which stays claimed for it until its caller learns the run
/// page's offset: no thread runs or deletes the VP before then. Dropping it lets them.
pub(crate) struct Created<'a> {
    partition: &'a Partition,
    vp: Arc<Vp>,
}

impl Created<'_> {
    /// Deletes the VP again, for a caller that can't learn its run page's offset. Returns the
    /// status of `DeleteVp`; if hv refused, the VP stays, and goes to the partition as if created.
    pub(crate) fn undo(self) -> Status {
        let mut vps = self.partition.vps.lock();
        let status = self.vp.delete_claimed(self.partition.id);
        let position = vps.iter().position(|vp| vp.offset == self.vp.offset);
        if let (Status::SUCCESS, Some(position)) = (status, position) {
            let _ = vps.remove(position);
        }
        status
    }
}

impl Drop for Created<'_> {
    fn drop(&mut self) {
        // Unless `undo` deleted it, the creation's claim goes, and the VP is the partition's.
        let _ = self
            .vp
            .state
            .compare_exchange(BUSY, IDLE, Ordering::Release, Ordering::Relaxed);
    }
}

impl Partition {
    /// `CREATE_VP`: creates VP `index`, with a new run page that the VMM maps at `offset` pages.
    /// Returns the status of `CreateVp`, and the VP if hv created it, which stays claimed until
    /// the creation goes.
    pub(crate) fn create_vp(
        &self,
        index: VpIndex,
        offset: u64,
    ) -> Result<(Status, Option<Created<'_>>)> {
        let page = || Page::alloc_page(GFP_KERNEL_ACCOUNT | __GFP_ZERO);
        // Allocated first: a failure once the run pages are in the `Vp` would leak them.
        let halt = KBox::pin_init(Halt::new(), GFP_KERNEL)?;
        let vp = Vp {
            index,
            offset,
            run_page: ManuallyDrop::new([page()?, page()?]),
            state: AtomicU8::new(OFF),
            halt,
        };
        let input = CreateVpInput {
            partition: self.id,
            vp: index,
            flags: 0,
            run_page: vp.run_page.each_ref().map(hypercall::frame),
        };
        let vp = Arc::new(vp, GFP_KERNEL)?;
        let call = Pages::new()?;
        call.write(0, &input)?;
        let mut vps = self.vps.lock();
        // The VP's slot comes first, so that hvdrv tracks every VP that hv creates.
        vps.reserve(1, GFP_KERNEL)?;
        let status = self
            .deposits
            .call(&self.deposited, || call.simple(CallCode::CREATE_VP));
        if status != Status::SUCCESS {
            return Ok((status, None));
        }
        // Claimed for its creator, until its caller learns where the run page is.
        vp.state.store(BUSY, Ordering::Release);
        vps.push(vp.clone(), GFP_KERNEL)?;
        let created = Created {
            partition: self,
            vp,
        };
        Ok((status, Some(created)))
    }

    /// `DELETE_VP`: deletes VP `index`, unless a thread runs it (`EBUSY`). Returns the status of
    /// `DeleteVp`.
    pub(crate) fn delete_vp(&self, index: VpIndex) -> Result<Status> {
        let mut vps = self.vps.lock();
        let position = vps.iter().position(|vp| vp.index == index).ok_or(ENOENT)?;
        let status = vps[position].delete(self.id)?;
        if status == Status::SUCCESS {
            vps.remove(position)?;
        }
        Ok(status)
    }

    /// Deletes every VP, for the partition's teardown. Returns false if hv keeps one, which its
    /// ABI doesn't allow.
    pub(crate) fn delete_vps(&self) -> bool {
        let mut vps = self.vps.lock();
        let mut deleted = true;
        for vp in vps.drain_all() {
            if let Ok(Status::SUCCESS) = vp.delete(self.id) {
                continue;
            }
            pr_err!(
                "can't delete VP {} of partition {}\n",
                vp.index.0,
                self.id.0
            );
            deleted = false;
        }
        deleted
    }

    /// The VP whose run page the VMM maps at `offset` pages, if it's this partition's.
    pub(crate) fn vp_at(&self, offset: u64) -> Option<Arc<Vp>> {
        let vps = self.vps.lock();
        vps.iter().find(|vp| vp.offset == offset).cloned()
    }

    /// VP `index`, if the partition has it.
    pub(crate) fn vp(&self, index: VpIndex) -> Option<Arc<Vp>> {
        let vps = self.vps.lock();
        vps.iter().find(|vp| vp.index == index).cloned()
    }
}
