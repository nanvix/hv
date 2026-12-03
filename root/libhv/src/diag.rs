// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's diagnostics: its log, and the counters of hv, of a partition, and of a VP.

use hv_abi::diag::{
    ExitStats, FrameStats, HvStats, LOG_READ_MAX, LogReadHeader, LogReadInput, PartitionStats,
    StatsInput, StatsScope, VpStats,
};
use hv_abi::hypercall::CallCode;
use hv_abi::partition::PartitionId;
use hv_abi::vp::VpIndex;

use crate::hvcall::{Plain, bytes, bytes_mut, hvcall};
use crate::{Device, Hv, Partition, Result, Vp};

/// What a read of hv's log returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogChunk {
    /// Log text: UTF-8, a line per record, and cut anywhere.
    pub bytes: Vec<u8>,
    /// The position after the bytes, from which to read next.
    pub next: u64,
    /// The bytes from the position read on that hv's ring overwrote before the first byte.
    pub lost: u64,
}

impl Hv {
    /// Reads up to 4072 bytes of hv's log from `position`, which counts the bytes that hv logged
    /// before it; 0 reads from the oldest byte that hv keeps. A read at the log's end returns no
    /// bytes.
    pub fn read_log(&self, position: u64) -> Result<LogChunk> {
        #[repr(C)]
        struct Output {
            header: LogReadHeader,
            bytes: [u8; LOG_READ_MAX as usize],
        }
        // SAFETY: A header of integers, which hv-abi lays out without padding, and bytes.
        unsafe impl Plain for Output {}

        let header = LogReadHeader {
            next: 0,
            lost: 0,
            length: 0,
            reserved: 0,
        };
        let mut output = Output {
            header,
            bytes: [0; LOG_READ_MAX as usize],
        };
        let input = LogReadInput { position };
        let (name, code) = ("LOG_READ", CallCode::LOG_READ);
        // SAFETY: Reading the log changes no VP's state.
        unsafe {
            hvcall(
                &*self.device,
                name,
                code,
                bytes(&input),
                bytes_mut(&mut output),
            )
        }?;
        let length = (output.header.length as usize).min(output.bytes.len());
        Ok(LogChunk {
            bytes: output.bytes[..length].to_vec(),
            next: output.header.next,
            lost: output.header.lost,
        })
    }

    /// hv's counters.
    pub fn stats(&self) -> Result<HvStats> {
        stats(&*self.device, PartitionId::ROOT, VpIndex(0), StatsScope::HV)
    }

    /// The VM exits that hv has taken since it started, by basic exit reason, for the root's VPs
    /// and the children's apart.
    pub fn exit_stats(&self) -> Result<ExitStats> {
        stats(
            &*self.device,
            PartitionId::ROOT,
            VpIndex(0),
            StatsScope::EXITS,
        )
    }

    /// The census of the frames that hv's frame table covers, by owner.
    pub fn frame_stats(&self) -> Result<FrameStats> {
        stats(
            &*self.device,
            PartitionId::ROOT,
            VpIndex(0),
            StatsScope::FRAMES,
        )
    }
}

impl Partition {
    /// The partition's counters.
    pub fn stats(&self) -> Result<PartitionStats> {
        stats(&*self.device, self.id, VpIndex(0), StatsScope::PARTITION)
    }
}

impl Vp {
    /// The VP's counters.
    pub fn stats(&self) -> Result<VpStats> {
        stats(&*self.device, self.partition, self.index, StatsScope::VP)
    }
}

/// The counters of `scope`.
fn stats<T: Plain + Default>(
    device: &dyn Device,
    partition: PartitionId,
    vp: VpIndex,
    scope: StatsScope,
) -> Result<T> {
    let input = StatsInput {
        partition,
        vp,
        scope,
    };
    let mut output = T::default();
    // SAFETY: Reading counters changes no VP's state.
    unsafe {
        hvcall(
            device,
            "STATS",
            CallCode::STATS,
            bytes(&input),
            bytes_mut(&mut output),
        )
    }?;
    Ok(output)
}
