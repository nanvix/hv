// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's calls that `HVCALL` makes, on the fake's partitions and VPs. The fake decodes their
//! inputs from hv-abi's layouts on its own, so that the tests check libhv's encodings.

use std::collections::BTreeMap;
use std::io;
use std::ptr;
use std::slice;

use libhv::hv_abi::diag::{LOG_READ_MAX, LogReadHeader, StatsScope};
use libhv::hv_abi::event::{InterruptType, TranslateFlags};
use libhv::hv_abi::hypercall::{CallCode, PAGE_SIZE, Status};
use libhv::hv_abi::partition::Property;
use libhv::hv_abi::policy::{
    CpuidEntry, HANDLEABLE_MSRS, MsrRange, XSAVE_COMPONENTS, feature_bits,
};
use libhv::hv_abi::register::RegisterName;
use libhv::uapi;

use crate::partition::Partition;
use crate::registers::HOST_TSC;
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

    /// The partition that the input names first, and the index of the VP that it names next.
    fn target<'s>(&mut self, state: &'s mut State) -> io::Result<(&'s mut Partition, u32)> {
        let (partition, vp) = (self.u64()?, self.u32()?);
        Ok((state.partition(partition)?, vp))
    }
}

/// Why hv refuses a CPUID entry, with its leaf, subleaf, and flags, given what hv supports, if it
/// does (docs/abi.md, "Policy"). An entry without the subleaf-significant flag has subleaf 0.
fn cpuid_refusal(
    supported: &BTreeMap<(u32, u32), [u32; 4]>,
    (leaf, subleaf, flags): (u32, u32, u32),
    entry: [u32; 4],
) -> Option<Status> {
    /// CPUID.(0DH,1):EAX's XFD bit, which a child doesn't get.
    const XFD: u32 = 1 << 4;
    let significant = flags & CpuidEntry::SUBLEAF_SIGNIFICANT != 0;
    let cpu = supported.get(&(leaf, subleaf)).copied().unwrap_or_default();
    let [eax, _, ecx, edx] = entry;
    let (valid, refusal) = match leaf {
        0x4000_0000..=0x4fff_ffff => return None,
        0xd => {
            let valid = significant
                && match subleaf {
                    0 => eax & !(XSAVE_COMPONENTS as u32 & cpu[0]) == 0 && edx == 0,
                    1 => eax & !(cpu[0] & !XFD) == 0 && ecx == 0 && edx == 0,
                    2..=63 if XSAVE_COMPONENTS & 1 << subleaf != 0 => entry == cpu,
                    _ => entry == [0; 4],
                };
            (valid, Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR)
        }
        _ => {
            let features = feature_bits(leaf, subleaf);
            let unsupported =
                (entry.iter().zip(features).zip(cpu)).any(|((e, f), c)| e & f & !c != 0);
            // Leaf 8000_0008h's physical and linear address widths may narrow, not widen.
            let width = |value: u32, shift: u32| value >> shift & 0xff;
            let wider =
                leaf == 0x8000_0008 && [0, 8].iter().any(|&s| width(eax, s) > width(cpu[0], s));
            let valid = (leaf != 7 || significant) && !unsupported && !wider;
            (valid, Status::CPUID_FEATURE_VALIDATION_ERROR)
        }
    };
    (!valid).then_some(refusal)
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
            let (partition, vp) = input.target(state)?;
            let count = input.u32()?;
            let tsc = HOST_TSC.wrapping_add(partition.tsc_offset);
            let vp = partition.vp(vp)?.idle()?;
            // SAFETY: The request is on the VP, which is idle.
            unsafe { vp.check_dirty(status) }?;
            for value in output
                .as_chunks_mut::<16>()
                .0
                .iter_mut()
                .take(count as usize)
            {
                let name = input.u32()?;
                let register = match name {
                    _ if name == RegisterName::TSC.0 => tsc.into(),
                    // SAFETY: As above.
                    _ => unsafe { vp.read(name) },
                };
                *value = register.to_le_bytes();
            }
        }
        CallCode::SET_VP_REGISTERS => {
            let (partition, vp) = input.target(state)?;
            let mut registers = Vec::new();
            for _ in 0..input.u32()? {
                let (name, _, value) = (input.u32()?, input.take::<12>()?, input.u128()?);
                registers.push((name, value));
            }
            let missing = io::ErrorKind::NotFound;
            let vp = partition.vps.get_mut(&vp).ok_or(missing)?.idle()?;
            // SAFETY: The request is on the VP, which is idle.
            unsafe { vp.check_dirty(status) }?;
            // The call's values go over the dirty fields that it takes.
            // SAFETY: As above.
            unsafe { vp.take_dirty() };
            for (name, value) in registers {
                if name == RegisterName::TSC.0 {
                    // A VP's TSC write sets the offset that the partition's VPs share.
                    partition.tsc_offset = (value as u64).wrapping_sub(HOST_TSC);
                } else {
                    vp.set_register(name, value);
                }
            }
            // SAFETY: As above.
            unsafe { vp.write_page() };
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
                    let vp = state.partition(partition)?.vp(vp)?;
                    vec![vp.dispatches, vp.vmm_exits, 0, 0]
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
        CallCode::GET_SUPPORTED_CPUID => {
            let (count, _) = (input.u32()?, input.u32()?);
            for result in output
                .as_chunks_mut::<16>()
                .0
                .iter_mut()
                .take(count as usize)
            {
                let query = (input.u32()?, input.u32()?);
                let registers = state
                    .supported_cpuid
                    .get(&query)
                    .copied()
                    .unwrap_or_default();
                let fields = result.as_chunks_mut::<4>().0.iter_mut();
                for (field, register) in fields.zip(registers) {
                    *field = register.to_le_bytes();
                }
            }
        }
        CallCode::SET_VP_CPUID => {
            let (partition, vp, count) = (input.u64()?, input.u32()?, input.u32()?);
            let (mut entries, mut valid) = (BTreeMap::new(), true);
            for _ in 0..count {
                let (leaf, subleaf, flags) = (input.u32()?, input.u32()?, input.u32()?);
                let registers = [input.u32()?, input.u32()?, input.u32()?, input.u32()?];
                let reserved = input.u32()?;
                // Without the flag, the subleaf is reserved too.
                let significant = flags & CpuidEntry::SUBLEAF_SIGNIFICANT != 0;
                valid &= reserved == 0 && flags & CpuidEntry::RESERVED == 0;
                valid &= significant || subleaf == 0;
                valid &= entries.insert((leaf, subleaf, flags), registers).is_none();
            }
            let supported = &state.supported_cpuid;
            let refusal =
                (entries.iter()).find_map(|(&key, &entry)| cpuid_refusal(supported, key, entry));
            let partition = state.partition(partition)?;
            // hvdrv claims the VP before hv checks the call.
            partition.vp(vp)?.idle()?;
            if !valid {
                return fail(
                    status,
                    io::ErrorKind::InvalidInput,
                    Status::INVALID_PARAMETER,
                );
            }
            if partition.finalized {
                let busy = io::ErrorKind::ResourceBusy;
                return fail(status, busy, Status::INVALID_PARTITION_STATE);
            }
            if let Some(refusal) = refusal {
                return fail(status, io::ErrorKind::InvalidInput, refusal);
            }
            partition.vp(vp)?.cpuid.extend(entries);
        }
        CallCode::SET_MSR_POLICY => {
            let (partition, count, reserved) = (input.u64()?, input.u32()?, input.u32()?);
            let mut ranges = Vec::new();
            for _ in 0..count {
                let (first, last) = (input.u32()?, input.u32()?);
                ranges.push(MsrRange { first, last });
            }
            let partition = state.partition(partition)?;
            // A range must be in order, and hold only MSRs that hv can handle.
            let valid = |range: &MsrRange| {
                let msrs = range.first..=range.last;
                let handleable = HANDLEABLE_MSRS.iter().filter(|&&msr| msrs.contains(&msr));
                !msrs.is_empty()
                    && handleable.count() as u64 == u64::from(range.last - range.first) + 1
            };
            if reserved != 0 || !ranges.iter().all(valid) {
                return fail(
                    status,
                    io::ErrorKind::InvalidInput,
                    Status::INVALID_PARAMETER,
                );
            }
            if partition.finalized {
                let busy = io::ErrorKind::ResourceBusy;
                return fail(status, busy, Status::INVALID_PARTITION_STATE);
            }
            partition.msr_policy = ranges;
        }
        CallCode::ASSERT_INTERRUPT => {
            // hvdrv doesn't claim the VP: an interrupt may be asserted while it runs.
            let (partition, vp) = input.target(state)?;
            let vp = partition.vp(vp)?;
            let (kind, vector) = (InterruptType(input.u32()?), input.u32()?);
            let valid = match kind {
                InterruptType::FIXED => (16..=255).contains(&vector),
                InterruptType::NMI => vector == 0,
                _ => false,
            };
            if !valid {
                return fail(
                    status,
                    io::ErrorKind::InvalidInput,
                    Status::INVALID_PARAMETER,
                );
            }
            vp.interrupts.push((kind, vector));
        }
        CallCode::TRANSLATE_GVA => {
            let (partition, vp) = input.target(state)?;
            let vp = partition.vp(vp)?.idle()?;
            // SAFETY: The request is on the VP, which is idle.
            unsafe { vp.check_dirty(status) }?;
            let (_, flags, page) = (input.u32()?, input.u64()?, input.u64()?);
            if flags & TranslateFlags::RESERVED != 0 {
                return fail(
                    status,
                    io::ErrorKind::InvalidInput,
                    Status::INVALID_PARAMETER,
                );
            }
            // An identity translation: result SUCCESS (0), then the guest-physical page.
            output[..8].fill(0);
            output[8..16].copy_from_slice(&page.to_le_bytes());
        }
        _ => return Err(io::ErrorKind::InvalidInput.into()),
    }
    Ok(())
}
