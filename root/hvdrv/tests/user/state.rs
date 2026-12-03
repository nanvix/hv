// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP state ioctls, `GET_VP_STATE` and `SET_VP_STATE`, against the fake hv's XSAVE state:
//! 5096 bytes, which span two pages, each byte the first's plus its index.

use std::{fs::File, io};

use crate::{
    EINVAL, ENOENT, Outcome, call, fails, open,
    partitions::{create, delete},
    uapi,
    vps::create_vp,
};

const ENOSPC: i32 = 28;
const EOPNOTSUPP: i32 = 95;
/// hv's `INVALID_PARAMETER`, `FEATURE_UNAVAILABLE`, and `INSUFFICIENT_BUFFER` statuses.
const INVALID_PARAMETER: u16 = 0x0005;
const FEATURE_UNAVAILABLE: u16 = 0x001e;
const INSUFFICIENT_BUFFER: u16 = 0x0033;
/// hv's XSAVE and APIC state types.
pub(crate) const XSAVE: u32 = 1;
const APIC: u32 = 2;
/// The size of the fake hv's XSAVE state.
const FAKE_XSAVE_SIZE: usize = 5096;

/// Gets VP `vp`'s `state` into `buffer`, or with `set` sets it from `buffer`; returns the result,
/// the state's size that a get reports, and the failed call's status.
pub(crate) fn state(
    file: &File,
    partition: u64,
    vp: u32,
    state: u32,
    buffer: &mut [u8],
    set: bool,
) -> (io::Result<()>, u64, u16) {
    let mut arg = uapi::VpState {
        partition,
        buffer: buffer.as_mut_ptr().addr() as u64,
        size: buffer.len() as u64,
        vp,
        state,
        ..Default::default()
    };
    let request = if set {
        uapi::SET_VP_STATE
    } else {
        uapi::GET_VP_STATE
    };
    let result = call(file, request, &mut arg);
    (result, arg.size, arg.status)
}

/// The fake hv's XSAVE state that starts with `first`.
fn xsave(first: u8) -> Vec<u8> {
    (0..FAKE_XSAVE_SIZE)
        .map(|index| first.wrapping_add(index as u8))
        .collect()
}

/// Getting and setting a VP's state, through buffers of more than a page.
pub(crate) fn lifecycle(file: &File) -> Outcome {
    let id = create(file)?;
    create_vp(file, id, 0)
        .0
        .map_err(|e| format!("CREATE_VP: {e}"))?;
    // An empty buffer gets the state's size.
    let (result, size, status) = state(file, id, 0, XSAVE, &mut [], false);
    fails(result, ENOSPC, "a get into no buffer")?;
    if (size, status) != (FAKE_XSAVE_SIZE as u64, INSUFFICIENT_BUFFER) {
        return Err(format!(
            "a get into no buffer: size {size}, status {status:#x}"
        ));
    }
    // So does a buffer that ends inside the state's last page, though hv gets all its pages.
    let mut short = vec![0xaa; FAKE_XSAVE_SIZE - 1];
    let (result, size, status) = state(file, id, 0, XSAVE, &mut short, false);
    fails(result, ENOSPC, "a get into a buffer a byte short")?;
    if (size, status) != (FAKE_XSAVE_SIZE as u64, INSUFFICIENT_BUFFER)
        || short.iter().any(|&b| b != 0xaa)
    {
        return Err(format!(
            "a get into a buffer a byte short: size {size}, status {status:#x}, or bytes written"
        ));
    }
    let mut buffer = vec![0xaa; 2 * uapi::PAGE_SIZE];
    let (result, size, _) = state(file, id, 0, XSAVE, &mut buffer, false);
    result.map_err(|e| format!("GET_VP_STATE: {e}"))?;
    let (state_bytes, rest) = buffer.split_at(FAKE_XSAVE_SIZE);
    if size != FAKE_XSAVE_SIZE as u64 || state_bytes != xsave(0) || rest.iter().any(|&b| b != 0xaa)
    {
        return Err(format!("GET_VP_STATE: size {size}, or the wrong bytes"));
    }
    let mut set = xsave(7);
    let (result, _, _) = state(file, id, 0, XSAVE, &mut set, true);
    result.map_err(|e| format!("SET_VP_STATE: {e}"))?;
    let (result, _, _) = state(file, id, 0, XSAVE, &mut buffer, false);
    result.map_err(|e| format!("GET_VP_STATE after a set: {e}"))?;
    if buffer[..FAKE_XSAVE_SIZE] != xsave(7) {
        return Err("the state that SET_VP_STATE set didn't stay".into());
    }
    // A set from a buffer that ends inside the state's last page fails before hv reads zeros for
    // the rest, even when the missing byte is zero, as the last of this state is.
    let mut short = xsave(25);
    let (result, _, status) = state(file, id, 0, XSAVE, &mut short[..FAKE_XSAVE_SIZE - 1], true);
    fails(result, ENOSPC, "a set from a buffer a byte short")?;
    let (result, _, _) = state(file, id, 0, XSAVE, &mut buffer, false);
    result.map_err(|e| format!("GET_VP_STATE after a short set: {e}"))?;
    if status != INSUFFICIENT_BUFFER || buffer[..FAKE_XSAVE_SIZE] != xsave(7) {
        return Err(format!(
            "a set a byte short: status {status:#x}, or it took effect"
        ));
    }
    // hv refuses a malformed state, and the APIC state until stage B.
    set[4097] ^= 1;
    let (result, _, status) = state(file, id, 0, XSAVE, &mut set, true);
    fails(result, EINVAL, "a malformed state")?;
    let (result, _, apic) = state(file, id, 0, APIC, &mut buffer, false);
    fails(result, EOPNOTSUPP, "the APIC state")?;
    if (status, apic) != (INVALID_PARAMETER, FEATURE_UNAVAILABLE) {
        return Err(format!("refused states: statuses {status:#x}, {apic:#x}"));
    }
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// Malformed arguments, VPs that the file doesn't have, and buffers over the limit fail.
pub(crate) fn arguments(file: &File) -> Outcome {
    let id = create(file)?;
    create_vp(file, id, 0)
        .0
        .map_err(|e| format!("CREATE_VP: {e}"))?;
    let mut buffer = vec![0; 2 * uapi::PAGE_SIZE];
    fails(
        state(file, id, 1, XSAVE, &mut buffer, false).0,
        ENOENT,
        "a VP that doesn't exist",
    )?;
    let other = open().map_err(|e| format!("open: {e}"))?;
    fails(
        state(&other, id, 0, XSAVE, &mut buffer, false).0,
        ENOENT,
        "another file's VP",
    )?;
    let mut arg = uapi::VpState {
        partition: id,
        buffer: buffer.as_mut_ptr().addr() as u64,
        size: 510 * uapi::PAGE_SIZE as u64,
        state: XSAVE,
        ..Default::default()
    };
    fails(
        call(file, uapi::GET_VP_STATE, &mut arg),
        EINVAL,
        "a buffer over 509 pages",
    )?;
    arg.size = buffer.len() as u64;
    arg.reserved = [0, 0, 1];
    fails(
        call(file, uapi::GET_VP_STATE, &mut arg),
        EINVAL,
        "a reserved field",
    )?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}
