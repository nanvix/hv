// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `HVCALL`: the calls that it makes, the partitions that their inputs name, and its arguments.

use std::{fs::File, io, ptr};

use crate::{
    EBUSY, EINVAL, ENOENT, INVALID_PARTITION_STATE, Outcome, call, fails,
    hv_abi::{
        diag::{HvStats, LogReadHeader, LogReadInput, StatsInput, StatsScope, VpStats},
        hypercall::CallCode,
        partition::{GetPropertyInput, PartitionId, Property, PropertyOutput, SetPropertyInput},
        policy::HypercallPolicyHeader,
        register::RegisterName,
        vp::{VpIndex, VpRegistersHeader},
    },
    open,
    partitions::{create, delete, finalize},
    uapi,
    vps::create_vp,
};

pub(crate) const EOPNOTSUPP: i32 = 95;
/// hv's `INVALID_HYPERCALL_CODE` status, with which the fake hv answers the calls it lacks.
const INVALID_HYPERCALL_CODE: u16 = 0x0002;

/// Makes `code` through `HVCALL`, with `input` and into `output`, and returns the result and the
/// call's status.
pub(crate) fn hvcall<I, O>(
    file: &File,
    code: CallCode,
    input: &I,
    output: &mut O,
) -> (io::Result<()>, u16) {
    let mut arg = uapi::Hvcall {
        code: code.0,
        input_size: size_of::<I>() as u32,
        input: ptr::from_ref(input).addr() as u64,
        output: ptr::from_mut(output).addr() as u64,
        output_size: size_of::<O>() as u32,
        ..Default::default()
    };
    (call(file, uapi::HVCALL, &mut arg), arg.status)
}

/// Reads VP `vp`'s RIP with `GET_VP_REGISTERS`; returns the result and the call's status.
pub(crate) fn get_rip(file: &File, partition: u64, vp: u32) -> (io::Result<()>, u16) {
    // hv reads the fields.
    #[allow(dead_code)]
    #[repr(C)]
    struct Input {
        header: VpRegistersHeader,
        name: RegisterName,
    }
    let input = Input {
        header: VpRegistersHeader {
            partition: PartitionId(partition),
            vp: VpIndex(vp),
            count: 1,
        },
        name: RegisterName::RIP,
    };
    hvcall(file, CallCode::GET_VP_REGISTERS, &input, &mut 0u128)
}

/// The calls on a VP that need it idle claim it, as `RUN_VP` does; another call on a VP doesn't.
pub(crate) fn vps(file: &File) -> Outcome {
    let id = create(file)?;
    create_vp(file, id, 0)
        .0
        .map_err(|e| format!("CREATE_VP: {e}"))?;
    // The fake hv lacks the call, so it's made once hvdrv claims the VP.
    let (result, status) = get_rip(file, id, 0);
    fails(result, EOPNOTSUPP, "GET_VP_REGISTERS")?;
    if status != INVALID_HYPERCALL_CODE {
        return Err(format!("GET_VP_REGISTERS: status {status:#x}"));
    }
    fails(
        get_rip(file, id, 1).0,
        ENOENT,
        "the registers of a VP that doesn't exist",
    )?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// hv's counters.
pub(crate) fn stats(file: &File) -> Result<HvStats, String> {
    let input = StatsInput {
        partition: PartitionId::ROOT,
        vp: VpIndex(0),
        scope: StatsScope::HV,
    };
    let mut stats = HvStats::default();
    let (result, _) = hvcall(file, CallCode::STATS, &input, &mut stats);
    result.map_err(|e| format!("STATS: {e}"))?;
    Ok(stats)
}

/// The counters of VP `vp` of one of the file's partitions.
pub(crate) fn vp_stats(file: &File, partition: u64, vp: u32) -> Result<VpStats, String> {
    let input = StatsInput {
        partition: PartitionId(partition),
        vp: VpIndex(vp),
        scope: StatsScope::VP,
    };
    let mut stats = VpStats::default();
    let (result, _) = hvcall(file, CallCode::STATS, &input, &mut stats);
    result.map_err(|e| format!("STATS of a VP: {e}"))?;
    Ok(stats)
}

fn get_tsc_offset(file: &File, partition: u64) -> io::Result<u64> {
    let input = GetPropertyInput {
        partition: PartitionId(partition),
        property: Property::TSC_OFFSET,
        reserved: 0,
    };
    let mut output = PropertyOutput { value: u64::MAX };
    let (result, _) = hvcall(file, CallCode::GET_PARTITION_PROPERTY, &input, &mut output);
    result.map(|()| output.value)
}

fn set_tsc_offset(file: &File, partition: u64, value: u64) -> (io::Result<()>, u16) {
    let input = SetPropertyInput {
        partition: PartitionId(partition),
        property: Property::TSC_OFFSET,
        reserved: 0,
        value,
    };
    hvcall(file, CallCode::SET_PARTITION_PROPERTY, &input, &mut ())
}

/// Sets an empty hypercall policy for `partition`; returns the result and the call's status.
fn set_hypercall_policy(file: &File, partition: u64) -> (io::Result<()>, u16) {
    let input = HypercallPolicyHeader {
        partition: PartitionId(partition),
        count: 0,
        reserved: 0,
    };
    hvcall(file, CallCode::SET_HYPERCALL_POLICY, &input, &mut ())
}

pub(crate) fn counters(file: &File) -> Outcome {
    let before = stats(file)?.partitions;
    let id = create(file)?;
    let during = stats(file)?.partitions;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    let after = stats(file)?.partitions;
    if (before, during, after) != (0, 1, 0) {
        return Err(format!("partitions: {before}, {during}, {after}"));
    }
    Ok(())
}

/// A partition's properties, and its hypercall policy: through `HVCALL`, the calls that set them
/// name one of the file's partitions, never the root.
pub(crate) fn properties(file: &File) -> Outcome {
    let id = create(file)?;
    let (result, _) = set_tsc_offset(file, id, 0x1234);
    result.map_err(|e| format!("SET: {e}"))?;
    let value = get_tsc_offset(file, id).map_err(|e| format!("GET: {e}"))?;
    if value != 0x1234 {
        return Err(format!("the TSC offset is {value:#x}, not 0x1234"));
    }
    let root = get_tsc_offset(file, PartitionId::ROOT.0).map_err(|e| format!("the root's: {e}"))?;
    if root != 0 {
        return Err(format!("the root's TSC offset: {root:#x}"));
    }
    let (result, _) = set_tsc_offset(file, PartitionId::ROOT.0, 1);
    fails(result, ENOENT, "setting the root's")?;
    let other = open().map_err(|e| format!("open: {e}"))?;
    fails(
        get_tsc_offset(&other, id).map(drop),
        ENOENT,
        "another file's",
    )?;
    // The fake hv lacks SET_HYPERCALL_POLICY, as an hv from before the call does, so the call is
    // made once hvdrv has checked the partition.
    let (result, status) = set_hypercall_policy(file, id);
    fails(result, EOPNOTSUPP, "SET_HYPERCALL_POLICY")?;
    if status != INVALID_HYPERCALL_CODE {
        return Err(format!("SET_HYPERCALL_POLICY: status {status:#x}"));
    }
    let (result, _) = set_hypercall_policy(file, PartitionId::ROOT.0);
    fails(result, ENOENT, "the root's hypercall policy")?;
    let (result, _) = set_hypercall_policy(&other, id);
    fails(result, ENOENT, "another file's hypercall policy")?;
    finalize(file, id)
        .0
        .map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
    let (result, status) = set_tsc_offset(file, id, 1);
    fails(result, EBUSY, "setting after finalizing")?;
    if status != INVALID_PARTITION_STATE {
        return Err(format!("setting after finalizing: status {status:#x}"));
    }
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

pub(crate) fn log(file: &File) -> Outcome {
    #[repr(C)]
    struct Log {
        header: LogReadHeader,
        text: [u8; 16],
    }
    let mut log = Log {
        header: LogReadHeader {
            next: 0,
            lost: 0,
            length: 0,
            reserved: 0,
        },
        text: [0; 16],
    };
    let input = LogReadInput { position: 0 };
    let (result, _) = hvcall(file, CallCode::LOG_READ, &input, &mut log);
    result.map_err(|e| format!("LOG_READ: {e}"))?;
    let text = log
        .text
        .get(..log.header.length as usize)
        .unwrap_or_default();
    if (log.header.next, text) != (8, b"fake hv\n".as_slice()) {
        return Err(format!("LOG_READ: {:?}, {text:?}", log.header));
    }
    Ok(())
}

pub(crate) fn arguments(file: &File) -> Outcome {
    let input = StatsInput {
        partition: PartitionId::ROOT,
        vp: VpIndex(0),
        scope: StatsScope::HV,
    };
    let mut output = HvStats::default();
    let (result, _) = hvcall(file, CallCode::CREATE_PARTITION, &input, &mut output);
    fails(result, EINVAL, "a call outside HVCALLS")?;
    let mut arg = uapi::Hvcall {
        code: CallCode::STATS.0,
        input_size: 4097,
        ..Default::default()
    };
    fails(
        call(file, uapi::HVCALL, &mut arg),
        EINVAL,
        "an input over a page",
    )?;
    let mut arg = uapi::Hvcall {
        code: CallCode::STATS.0,
        reserved: 1,
        ..Default::default()
    };
    fails(
        call(file, uapi::HVCALL, &mut arg),
        EINVAL,
        "a reserved field",
    )
}
