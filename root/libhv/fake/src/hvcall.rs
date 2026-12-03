// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's calls that `HVCALL` makes, on the fake's partitions and VPs. The fake decodes their
//! inputs from hv-abi's layouts on its own, so that the tests check libhv's encodings.

use std::io;
use std::ptr;
use std::slice;

use libhv::hv_abi::diag::{LOG_READ_MAX, LogReadHeader, StatsScope};
use libhv::hv_abi::hypercall::{CallCode, PAGE_SIZE, Status};
use libhv::hv_abi::partition::Property;
use libhv::uapi;

use crate::vp::Vp;
use crate::{State, fail};

/// An input, whose little-endian fields the fake reads in order.
struct Input<'a>(&'a [u8]);

impl Input<'_> {
    fn take<const N: usize>(&mut self) -> io::Result<[u8; N]> {
        let (field, rest) = (self.0.split_first_chunk()).ok_or(io::ErrorKind::InvalidInput)?;
        self.0 = rest;
        Ok(*field)
    }

    fn u32(&mut self) -> io::Result<u32> {
        self.take().map(u32::from_le_bytes)
    }

    fn u64(&mut self) -> io::Result<u64> {
        self.take().map(u64::from_le_bytes)
    }

    fn u128(&mut self) -> io::Result<u128> {
        self.take().map(u128::from_le_bytes)
    }

    /// The VP that the input names first.
    fn vp<'s>(&mut self, state: &'s mut State) -> io::Result<&'s mut Vp> {
        let (partition, vp) = (self.u64()?, self.u32()?);
        state.partition(partition)?.vp(vp)
    }
}

pub(crate) fn hvcall(state: &mut State, arg: &mut uapi::Hvcall) -> io::Result<()> {
    let input = ptr::with_exposed_provenance(arg.input as usize);
    let output = ptr::with_exposed_provenance_mut(arg.output as usize);
    // SAFETY: libhv passes buffers that are valid for their sizes.
    let (input, output): (&[u8], &mut [u8]) = unsafe {
        (
            slice::from_raw_parts(input, arg.input_size as usize),
            slice::from_raw_parts_mut(output, arg.output_size as usize),
        )
    };
    let (mut input, status) = (Input(input), &mut arg.status);
    match CallCode(arg.code) {
        CallCode::GET_PARTITION_PROPERTY => {
            let (partition, property) = (input.u64()?, Property(input.u32()?));
            let value = match partition {
                0 => 0,
                _ => state.partition(partition)?.tsc_offset,
            };
            if property != Property::TSC_OFFSET {
                return fail(
                    status,
                    io::ErrorKind::InvalidInput,
                    Status::UNKNOWN_PROPERTY,
                );
            }
            output.copy_from_slice(&value.to_le_bytes());
        }
        CallCode::SET_PARTITION_PROPERTY => {
            let partition = state.partition(input.u64()?)?;
            let (property, _, value) = (Property(input.u32()?), input.u32()?, input.u64()?);
            if partition.finalized {
                let busy = io::ErrorKind::ResourceBusy;
                return fail(status, busy, Status::INVALID_PARTITION_STATE);
            }
            if property != Property::TSC_OFFSET {
                return fail(
                    status,
                    io::ErrorKind::InvalidInput,
                    Status::UNKNOWN_PROPERTY,
                );
            }
            partition.tsc_offset = value;
        }
        CallCode::GET_VP_REGISTERS => {
            let vp = input.vp(state)?.idle()?;
            let count = input.u32()?;
            for value in output
                .as_chunks_mut::<16>()
                .0
                .iter_mut()
                .take(count as usize)
            {
                let name = input.u32()?;
                *value = vp.registers.get(&name).copied().unwrap_or(0).to_le_bytes();
            }
        }
        CallCode::SET_VP_REGISTERS => {
            let vp = input.vp(state)?.idle()?;
            let mut registers = Vec::new();
            for _ in 0..input.u32()? {
                let (name, _, value) = (input.u32()?, input.take::<12>()?, input.u128()?);
                registers.push((name, value));
            }
            vp.registers.extend(registers);
        }
        CallCode::LOG_READ => {
            let position = input.u64()?;
            let end = state.log.len() as u64;
            let start = position.clamp(state.log_oldest, end);
            let length = (end - start).min(LOG_READ_MAX.into());
            let lost = state.log_oldest.saturating_sub(position);
            let header = [start + length, lost, length];
            let (header_bytes, text) = output.split_at_mut(size_of::<LogReadHeader>());
            for (field, value) in header_bytes.as_chunks_mut::<8>().0.iter_mut().zip(header) {
                *field = value.to_le_bytes();
            }
            let (start, length) = (start as usize, length as usize);
            text[..length].copy_from_slice(&state.log[start..start + length]);
        }
        CallCode::STATS => {
            let (partition, vp, scope) = (input.u64()?, input.u32()?, StatsScope(input.u32()?));
            let counters = match scope {
                StatsScope::HV => vec![state.partitions.len() as u64, 0, 0, state.log.len() as u64],
                StatsScope::PARTITION => {
                    let partition = state.partition(partition)?;
                    let mapped = partition.mappings.iter().map(|m| m.size / PAGE_SIZE as u64);
                    vec![partition.vps.len() as u64, mapped.sum(), 0]
                }
                StatsScope::VP => {
                    let dispatches = state.partition(partition)?.vp(vp)?.dispatches;
                    vec![dispatches, dispatches, 0, 0]
                }
                _ => {
                    return fail(
                        status,
                        io::ErrorKind::InvalidInput,
                        Status::INVALID_PARAMETER,
                    );
                }
            };
            for (field, counter) in output.as_chunks_mut::<8>().0.iter_mut().zip(counters) {
                *field = counter.to_le_bytes();
            }
        }
        _ => return Err(io::ErrorKind::InvalidInput.into()),
    }
    Ok(())
}
