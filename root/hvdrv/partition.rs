// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Child partitions: what hvdrv tracks of each one that a file created, and its teardown
//! (docs/hvdrv.md, "The /dev/hv interface").

use kernel::prelude::*;

use crate::{
    hv_abi::{
        hypercall::{CallCode, Status},
        partition::PartitionId,
    },
    hypercall,
};

/// A child partition that an open file created. Dropping the last reference tears it down: a
/// file's table holds one, and so does each of the file's calls that uses the partition.
pub(crate) struct Partition {
    pub(crate) id: PartitionId,
}

impl Drop for Partition {
    fn drop(&mut self) {
        let (status, _) = hypercall::fast(CallCode::DELETE_PARTITION, self.id.0, 0);
        if status != Status::SUCCESS {
            pr_err!(
                "can't delete partition {}: status {:#x}\n",
                self.id.0,
                status.0
            );
        }
    }
}
