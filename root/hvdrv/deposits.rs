// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvdrv's deposits in hv's pool (docs/hvdrv.md, "Deposits are hvdrv's"). When a call needs
//! metadata and the pool is short, hvdrv deposits pages and makes the call again. hv picks the
//! frames that it gives back, so hvdrv tracks every page in the pool, and each partition counts the
//! pages deposited for it: its teardown withdraws up to that many.

use core::{
    mem,
    sync::atomic::{AtomicUsize, Ordering},
};

use kernel::{
    new_mutex,
    page::{PAGE_SIZE, Page},
    prelude::*,
    rbtree::{RBTree, RBTreeNodeReservation},
    sync::{Arc, Mutex},
};

use crate::{
    hv_abi::{
        hypercall::{CallCode, Status},
        memory::{DepositHeader, WITHDRAW_MAX_REPS, WithdrawHeader},
    },
    hypercall::{self, Pages},
};

/// How many pages hvdrv deposits when a call needs metadata.
const DEPOSIT_PAGES: usize = 64;

/// The pages that hvdrv deposited in hv's pool.
#[pin_data(PinnedDrop)]
pub(crate) struct Deposits {
    #[pin]
    pool: Mutex<Pool>,
}

struct Pool {
    /// The pages, by frame number: hv owns them until it withdraws them.
    pages: RBTree<u64, Page>,
    /// How many pages `pages` holds.
    count: usize,
    /// How many of them were deposited for partitions that are gone: later teardowns withdraw them
    /// along with their own.
    owed: usize,
}

impl Deposits {
    pub(crate) fn new() -> Result<Arc<Self>> {
        let pool = Pool {
            pages: RBTree::new(),
            count: 0,
            owed: 0,
        };
        Arc::pin_init(pin_init!(Self { pool <- new_mutex!(pool) }), GFP_KERNEL)
    }

    /// Makes `call` until hv's pool holds the metadata that it needs: while it fails with
    /// `INSUFFICIENT_MEMORY`, deposits pages, adds them to `deposited`, and makes it again. A rep
    /// call continues from its first rep that didn't complete. Returns the call's status, or the
    /// status of a deposit that failed.
    pub(crate) fn call(&self, deposited: &AtomicUsize, mut call: impl FnMut() -> Status) -> Status {
        loop {
            let status = call();
            if status != Status::INSUFFICIENT_MEMORY {
                return status;
            }
            match self.deposit(deposited) {
                Ok(Status::SUCCESS) => {}
                // A deposit that hv refuses can't succeed by depositing more.
                Ok(refused) => return refused,
                // Without kernel memory to deposit, the call fails as it did.
                Err(_) => return status,
            }
        }
    }

    /// Withdraws up to `deposited` pages, which were deposited for a partition that's gone, along
    /// with those that earlier teardowns couldn't withdraw.
    pub(crate) fn reclaim(&self, deposited: usize) {
        let mut pool = self.pool.lock();
        pool.owed += deposited;
        let owed = pool.owed;
        pool.owed -= pool.withdraw(owed);
    }

    /// Deposits [`DEPOSIT_PAGES`] new pages, and adds those that hv took to `deposited`.
    fn deposit(&self, deposited: &AtomicUsize) -> Result<Status> {
        let mut pages = KVec::with_capacity(DEPOSIT_PAGES, GFP_KERNEL)?;
        let mut frames = KVec::with_capacity(DEPOSIT_PAGES, GFP_KERNEL)?;
        // hvdrv allocates the tree's nodes first, so it tracks every page that hv takes.
        let mut nodes = KVec::with_capacity(DEPOSIT_PAGES, GFP_KERNEL)?;
        for _ in 0..DEPOSIT_PAGES {
            // The VMM's memory cgroup pays for its partitions' metadata.
            let page = Page::alloc_page(GFP_KERNEL_ACCOUNT)?;
            frames.push(hypercall::frame(&page), GFP_KERNEL)?;
            pages.push(page, GFP_KERNEL)?;
            nodes.push(RBTreeNodeReservation::new(GFP_KERNEL)?, GFP_KERNEL)?;
        }
        let call = Pages::new()?;
        call.write(0, &DepositHeader { flags: 0 })?;
        call.write(size_of::<DepositHeader>(), frames.as_slice())?;
        let mut pool = self.pool.lock();
        let result = call.rep(CallCode::DEPOSIT_MEMORY, DEPOSIT_PAGES as u16, 0);
        // hv took the pages of the reps that completed; the others are freed.
        let taken = usize::from(result.reps_completed());
        for ((page, frame), node) in pages.into_iter().zip(frames).zip(nodes).take(taken) {
            pool.pages.insert(node.into_node(frame, page));
        }
        pool.count += taken;
        deposited.fetch_add(taken, Ordering::Relaxed);
        Ok(result.status())
    }
}

impl Pool {
    /// Withdraws up to `count` frames, zeroes their pages, which may hold a child's state, and
    /// frees them; returns how many it withdrew. Stops early when hv has no free frame left.
    fn withdraw(&mut self, count: usize) -> usize {
        let Ok(call) = Pages::new() else {
            return 0;
        };
        if call.write(0, &WithdrawHeader { flags: 0 }).is_err() {
            return 0;
        }
        let mut withdrawn = 0;
        while withdrawn < count {
            let reps = (count - withdrawn).min(WITHDRAW_MAX_REPS.into());
            let result = call.rep(CallCode::WITHDRAW_MEMORY, reps as u16, 0);
            for rep in 0..usize::from(result.reps_completed()) {
                let Ok(frame) = call.read::<u64>(rep * size_of::<u64>()) else {
                    break;
                };
                let Some(page) = self.pages.remove(&frame) else {
                    // hv broke its ABI, so hvdrv stops withdrawing.
                    pr_err!("hv withdrew frame {frame:#x}, which hvdrv didn't deposit\n");
                    return withdrawn;
                };
                // SAFETY: hvdrv owns the page again, and nothing else uses it.
                let _ = unsafe { page.fill_zero_raw(0, PAGE_SIZE) };
                self.count -= 1;
                withdrawn += 1;
            }
            match result.status() {
                Status::SUCCESS => {}
                Status::NO_RESOURCES | Status::INSUFFICIENT_MEMORY => break,
                status => {
                    pr_err!("can't withdraw memory: status {:#x}\n", status.0);
                    break;
                }
            }
        }
        withdrawn
    }
}

#[pinned_drop]
impl PinnedDrop for Deposits {
    fn drop(self: Pin<&mut Self>) {
        let mut pool = self.pool.lock();
        let count = pool.count;
        pool.withdraw(count);
        if pool.count > 0 {
            // hv may still use them, so they must never return to the kernel.
            pr_err!("hv kept {} pages that hvdrv deposited\n", pool.count);
            mem::forget(mem::take(&mut pool.pages));
        }
    }
}
