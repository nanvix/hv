// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Child partitions: what hvdrv tracks of each one that a file created, and its teardown
//! (docs/hvdrv.md, "The /dev/hv interface").

use core::sync::atomic::AtomicUsize;

use kernel::{
    prelude::*,
    sync::{Arc, Mutex},
};

use crate::{
    cookies::Cookie,
    deposits::Deposits,
    hv_abi::{
        hypercall::{CallCode, Status},
        partition::PartitionId,
    },
    hypercall,
    memory::GuestMemory,
    vp::Vp,
};

/// A child partition that an open file created. Dropping the last reference tears it down: a
/// file's table holds one, and so does each of the file's calls that uses the partition.
pub(crate) struct Partition {
    pub(crate) id: PartitionId,
    /// Stage B: hv keeps the VPs' APICs, and reports halted VPs, whose threads sleep in hvdrv.
    pub(crate) stage_b: bool,
    /// The cookie under which the VPs run while any core has two threads online: without one, they
    /// don't.
    pub(crate) cookie: Option<Cookie>,
    /// The TSC's frequency, in kHz, at which hvdrv times the VPs' deadlines.
    pub(crate) tsc_khz: u64,
    /// The pages deposited for the partition's metadata, which its teardown withdraws.
    pub(crate) deposited: AtomicUsize,
    pub(crate) deposits: Arc<Deposits>,
    /// The guest memory that `MAP_GPA` mapped.
    pub(crate) memory: Pin<KBox<Mutex<GuestMemory>>>,
    /// The VPs that `CREATE_VP` created, in no order.
    pub(crate) vps: Pin<KBox<Mutex<KVec<Arc<Vp>>>>>,
}

impl Drop for Partition {
    fn drop(&mut self) {
        // hv deletes only an empty partition. Memory that it may still map stays pinned, and run
        // pages that it may still write stay allocated.
        if !self.unmap_all() || !self.delete_vps() {
            pr_err!("partition {} keeps memory or VPs, so it stays\n", self.id.0);
            return;
        }
        let (status, _) = hypercall::fast(CallCode::DELETE_PARTITION, self.id.0, 0);
        if status != Status::SUCCESS {
            // hv may still use the partition's metadata, so its deposits stay in the pool.
            pr_err!(
                "can't delete partition {}: status {:#x}\n",
                self.id.0,
                status.0
            );
            return;
        }
        self.deposits.reclaim(*self.deposited.get_mut());
    }
}
