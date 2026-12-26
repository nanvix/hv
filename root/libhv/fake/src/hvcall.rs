// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's calls that `HVCALL` makes, on the fake's partitions and VPs. The fake decodes their
//! inputs from hv-abi's layouts on its own, so that the tests check libhv's encodings.

use std::collections::BTreeMap;
use std::io;
use std::ptr;
use std::slice;

use libhv::hv_abi::diag::{LOG_READ_MAX, LogReadHeader, StatsScope};
use libhv::hv_abi::discovery::{FastPaths, Features};
use libhv::hv_abi::event::{InterruptControl, InterruptType, TranslateFlags};
use libhv::hv_abi::hypercall::{CallCode, PAGE_SIZE, Status};
use libhv::hv_abi::partition::Property;
use libhv::hv_abi::policy::{
    CpuidEntry, FAST_PATHS, FastPath, HANDLEABLE_MSRS, HYPERCALL_POLICY_MAX, MsrRange,
    TlfsCallCode, XSAVE_COMPONENTS, child_features, feature_bits,
};
use libhv::hv_abi::register::{HeldEvents, LatchedInitSipi, PendingInterruption, RegisterName};
use libhv::uapi;

use crate::partition::{Partition, VirtualInterruptCall, fast_path_msr};
use crate::registers::HOST_TSC;
use crate::{State, fail};

/// An input, whose little-endian fields the fake reads in order.
struct Input<'a>(&'a [u8]);

/// The pending interruption, and hv's own register that says whether a stage B VP's is the PIC's
/// (docs/abi.md, "Stage B").
const PENDING: RegisterName = RegisterName::PENDING_INTERRUPTION;
const ORIGIN: RegisterName = RegisterName::PENDING_INTERRUPTION_ORIGIN;

/// hv's own registers of the events that it holds for a stage A VP (docs/abi.md, "Registers"):
/// vectors 0 to 127, and 128 to 255.
const HELD: [RegisterName; 2] = [RegisterName::HELD_EVENTS0, RegisterName::HELD_EVENTS1];

/// hv's own register of a stage B VP's latched INIT and SIPI, and the internal activity state,
/// whose write clears it (docs/abi.md, "Stage B").
const LATCHED: RegisterName = RegisterName::LATCHED_INIT_SIPI;
const ACTIVITY: RegisterName = RegisterName::INTERNAL_ACTIVITY_STATE;

/// CPUID.01H:ECX's TSC-deadline mode, which hv never offers through `GET_SUPPORTED_CPUID`, but
/// which a stage B partition's VPs may report, since the timer is hv's vLAPIC's (docs/abi.md,
/// "Stage B").
const TSC_DEADLINE: u32 = 1 << 24;

impl Input<'_> {
    fn take<const N: usize>(&mut self) -> io::Result<[u8; N]> {
        let (field, rest) = (self.0.split_first_chunk()).ok_or(io::ErrorKind::InvalidInput)?;
        self.0 = rest;
        Ok(*field)
    }

    fn u16(&mut self) -> io::Result<u16> {
        self.take().map(u16::from_le_bytes)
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

/// What `GET_SUPPORTED_CPUID` answers at `leaf` and `subleaf`, given what the CPU reports
/// (docs/abi.md, "Policy"):
/// - the CPU's features among those that hv offers a child;
/// - leaf 0Dh's XSAVE layout for the components that a child may enable, with the CPU's largest
///   XSAVE area in subleaf 0's ECX;
/// - and leaf 8000_0008h's address widths.
///
/// Every other field is zero, for the VMM to set: the vendor, the highest leaves, the signature,
/// the topology, and the caches.
fn supported_cpuid(cpu: &BTreeMap<(u32, u32), [u32; 4]>, leaf: u32, subleaf: u32) -> [u32; 4] {
    /// CPUID.(0DH,1):EAX's XSAVE instructions: XSAVEOPT, XSAVEC, XGETBV with ECX 1, and XSAVES,
    /// without XFD.
    const XSAVE_INSTRUCTIONS: u32 = 0b1111;
    let cpu = cpu.get(&(leaf, subleaf)).copied().unwrap_or_default();
    match (leaf, subleaf) {
        (0xd, 0) => [cpu[0] & XSAVE_COMPONENTS as u32, 0, cpu[2], 0],
        (0xd, 1) => [cpu[0] & XSAVE_INSTRUCTIONS, 0, 0, 0],
        (0xd, 2..=63) if XSAVE_COMPONENTS & 1 << subleaf != 0 => cpu,
        (0xd, _) => [0; 4],
        _ => {
            let mut supported = cpu;
            for (register, offered) in supported.iter_mut().zip(child_features(leaf, subleaf)) {
                *register &= offered;
            }
            if leaf == 0x8000_0008 {
                supported[0] = cpu[0] & 0xffff;
            }
            supported
        }
    }
}

/// Why hv refuses a CPUID entry, with its leaf, subleaf, and flags, given what the CPU reports, if
/// it does (docs/abi.md, "Policy"). An entry without the subleaf-significant flag has subleaf 0.
/// A stage B partition's (`apic`) may also report the TSC-deadline mode.
fn cpuid_refusal(
    cpu: &BTreeMap<(u32, u32), [u32; 4]>,
    (leaf, subleaf, flags): (u32, u32, u32),
    entry: [u32; 4],
    apic: bool,
) -> Option<Status> {
    let significant = flags & CpuidEntry::SUBLEAF_SIGNIFICANT != 0;
    let mut supported = supported_cpuid(cpu, leaf, subleaf);
    if apic && leaf == 1 {
        supported[2] |= TSC_DEADLINE;
    }
    let [eax, _, ecx, edx] = entry;
    let (valid, refusal) = match leaf {
        0x4000_0000..=0x4fff_ffff => return None,
        0xd => {
            let valid = significant
                && match subleaf {
                    0 => eax & !supported[0] == 0 && edx == 0,
                    1 => eax & !supported[0] == 0 && ecx == 0 && edx == 0,
                    2..=63 if XSAVE_COMPONENTS & 1 << subleaf != 0 => entry == supported,
                    _ => entry == [0; 4],
                };
            (valid, Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR)
        }
        _ => {
            let features = feature_bits(leaf, subleaf);
            let unsupported =
                (entry.iter().zip(features).zip(supported)).any(|((e, f), s)| e & f & !s != 0);
            // Leaf 8000_0008h's physical and linear address widths may narrow, not widen.
            let width = |value: u32, shift: u32| value >> shift & 0xff;
            let wider = leaf == 0x8000_0008
                && [0, 8]
                    .iter()
                    .any(|&s| width(eax, s) > width(supported[0], s));
            let valid = (leaf != 7 || significant) && !unsupported && !wider;
            (valid, Status::CPUID_FEATURE_VALIDATION_ERROR)
        }
    };
    (!valid).then_some(refusal)
}

/// What CPUID table `table`, by leaf, subleaf, and flags, gives for `leaf` and `subleaf`: the
/// subleaf's entry, else the leaf's entry for every subleaf, else zeros.
fn table_result(table: &BTreeMap<(u32, u32, u32), [u32; 4]>, leaf: u32, subleaf: u32) -> [u32; 4] {
    let exact = table.get(&(leaf, subleaf, CpuidEntry::SUBLEAF_SIGNIFICANT));
    exact
        .or_else(|| table.get(&(leaf, 0, 0)))
        .copied()
        .unwrap_or_default()
}

/// Whether CPUID table `table` reports protection keys (CPUID.(07H,0):ECX.PKU) only with XSAVE's
/// PKRU component, as hv requires of the table that each SET_VP_CPUID leaves (docs/abi.md,
/// "Policy").
fn pkru_saved(table: &BTreeMap<(u32, u32, u32), [u32; 4]>) -> bool {
    let pku = table_result(table, 7, 0)[2] & 1 << 3 != 0;
    let components = (3 | u64::from(table_result(table, 0xd, 0)[0])) & XSAVE_COMPONENTS;
    !pku || components & 1 << 9 != 0
}

/// hv's fast paths among hv-abi's: those in `paths`.
fn fast_paths(paths: FastPaths) -> impl Iterator<Item = &'static FastPath> + Clone {
    let all: &'static [FastPath] = &FAST_PATHS;
    all.iter().filter(move |path| paths.0 & path.bit.0 != 0)
}

/// Fails a register call that names one of hv's own registers that the VP doesn't have, with
/// `UNKNOWN_REGISTER_NAME`, before it reads or writes anything: the PIC origin or the latched INIT
/// and SIPI, which only a stage B VP has (`apic`), or a held events' register, which only a stage A
/// VP has, the last two only on an hv whose `features` report them. The fake checks no other name.
fn own_known(
    status: &mut u16,
    (apic, features): (bool, u32),
    mut names: impl Iterator<Item = u32>,
) -> io::Result<()> {
    let reports = |feature: Features| features & feature.0 != 0;
    let missing = |name| {
        let events = HELD.iter().any(|event| event.0 == name);
        events && (apic || !reports(Features::HELD_EVENTS))
            || name == ORIGIN.0 && !apic
            || name == LATCHED.0 && !(apic && reports(Features::LATCHED_INIT_SIPI))
    };
    if names.any(missing) {
        let invalid = io::ErrorKind::InvalidInput;
        return fail(status, invalid, Status::UNKNOWN_REGISTER_NAME);
    }
    Ok(())
}

/// Fails a `SET_VP_REGISTERS` with `INVALID_REGISTER_VALUE`, before it writes anything, if one of
/// its `registers` sets a reserved bit of the first held events' register, or of the latched INIT
/// and SIPI, whose vector is reserved without a SIPI.
fn own_valid(status: &mut u16, registers: &[(u32, u128)]) -> io::Result<()> {
    let vector = 0xff << LatchedInitSipi::VECTOR_SHIFT;
    let latches = |value| match value & LatchedInitSipi::SIPI {
        0 => LatchedInitSipi::INIT,
        sipi => LatchedInitSipi::INIT | sipi | vector,
    };
    let reserved = |&(name, value)| {
        name == HELD[0].0 && value & HeldEvents::RESERVED != 0
            || name == LATCHED.0 && value & !latches(value) != 0
    };
    if registers.iter().any(reserved) {
        let invalid = io::ErrorKind::InvalidInput;
        return fail(status, invalid, Status::INVALID_REGISTER_VALUE);
    }
    Ok(())
}

/// Fails a `SET_VP_REGISTERS` with `INVALID_REGISTER_VALUE`, before it writes anything, unless each
/// of its `registers` for the PIC origin sets it to 0, or to 1 while the pending interruption, as
/// the earlier registers leave the VP's `pending`, is an external interrupt from vector 16. So a
/// VMM restores the pending interruption first.
fn origins_valid(status: &mut u16, mut pending: u128, registers: &[(u32, u128)]) -> io::Result<()> {
    for &(name, value) in registers {
        if name == PENDING.0 {
            pending = value;
        }
        let interruption = PendingInterruption(pending as u64);
        let external = interruption.is_pending()
            && interruption.kind() == PendingInterruption::EXTERNAL_INTERRUPT
            && interruption.vector() >= 16;
        if name == ORIGIN.0 && value != 0 && (value != 1 || !external) {
            let invalid = io::ErrorKind::InvalidInput;
            return fail(status, invalid, Status::INVALID_REGISTER_VALUE);
        }
    }
    Ok(())
}

/// Sets the frequency of the APIC timers of `partition`'s VPs, a stage B child without VPs, below
/// the TSC's (docs/abi.md, "Stage B").
fn set_apic_frequency(
    status: &mut u16,
    partition: &mut Partition,
    value: u64,
    tsc_frequency: u64,
) -> io::Result<()> {
    if !partition.apic {
        let unsupported = io::ErrorKind::Unsupported;
        return fail(status, unsupported, Status::FEATURE_UNAVAILABLE);
    }
    if !partition.vps.is_empty() {
        let exists = io::ErrorKind::AlreadyExists;
        return fail(status, exists, Status::OBJECT_IN_USE);
    }
    if value >= tsc_frequency {
        let invalid = io::ErrorKind::InvalidInput;
        return fail(status, invalid, Status::PROPERTY_VALUE_OUT_OF_RANGE);
    }
    partition.apic_frequency = value;
    Ok(())
}

/// Whether a policy, which holds the `items` of fast path `path` that `held` says, takes the fast
/// path whole or not at all, and not at all if it needs hv's own local APICs, which no child of the
/// fake has (docs/abi.md, "Enlightenment fast paths").
fn whole<T>(items: &[T], held: impl Fn(&T) -> bool, path: &FastPath) -> bool {
    let count = items.iter().filter(|&item| held(item)).count();
    count == 0 || (count == items.len() && !path.needs_apic)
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
    // hvdrv copies the caller's input into a zeroed page, so hv reads zeros past its end: the fake
    // decodes a page too.
    let mut page = [0; PAGE_SIZE];
    let length = input.len().min(PAGE_SIZE);
    page[..length].copy_from_slice(&input[..length]);
    let (mut input, status) = (Input(&page), &mut arg.status);
    match CallCode(arg.code) {
        CallCode::GET_PARTITION_PROPERTY => {
            let timed = state.info.features & Features::APIC_FREQUENCY.0 != 0;
            let (partition, property) = (input.u64()?, Property(input.u32()?));
            let (offset, frequency) = match partition {
                0 => (0, 0),
                _ => {
                    let child = state.partition(partition)?;
                    (child.tsc_offset, child.apic_frequency)
                }
            };
            let value = match property {
                Property::TSC_OFFSET => offset,
                Property::APIC_FREQUENCY if timed => frequency,
                _ => {
                    let invalid = io::ErrorKind::InvalidInput;
                    return fail(status, invalid, Status::UNKNOWN_PROPERTY);
                }
            };
            output.copy_from_slice(&value.to_le_bytes());
        }
        CallCode::SET_PARTITION_PROPERTY => {
            let (features, tsc_frequency) = (state.info.features, state.info.tsc_frequency);
            let partition = state.partition(input.u64()?)?;
            let (property, _, value) = (Property(input.u32()?), input.u32()?, input.u64()?);
            if partition.finalized {
                let busy = io::ErrorKind::ResourceBusy;
                return fail(status, busy, Status::INVALID_PARTITION_STATE);
            }
            match property {
                Property::TSC_OFFSET => partition.tsc_offset = value,
                Property::APIC_FREQUENCY if features & Features::APIC_FREQUENCY.0 != 0 => {
                    set_apic_frequency(status, partition, value, tsc_frequency)?;
                }
                _ => {
                    let invalid = io::ErrorKind::InvalidInput;
                    return fail(status, invalid, Status::UNKNOWN_PROPERTY);
                }
            }
        }
        CallCode::GET_VP_REGISTERS => {
            let features = state.info.features;
            let (partition, vp) = input.target(state)?;
            let count = input.u32()?;
            let tsc = HOST_TSC.wrapping_add(partition.tsc_offset);
            let apic = partition.apic;
            let vp = partition.vp(vp)?.idle()?;
            let values = output.as_chunks_mut::<16>().0;
            let names = values.iter().take(count as usize).map(|_| input.u32());
            let names = names.collect::<io::Result<Vec<_>>>()?;
            own_known(status, (apic, features), names.iter().copied())?;
            // SAFETY: The request is on the VP, which is idle.
            unsafe { vp.check_dirty(status) }?;
            for (value, name) in values.iter_mut().zip(names) {
                let register = match name {
                    _ if name == RegisterName::TSC.0 => tsc.into(),
                    // SAFETY: As above.
                    _ => unsafe { vp.read(name) },
                };
                *value = register.to_le_bytes();
            }
        }
        CallCode::SET_VP_REGISTERS => {
            let features = state.info.features;
            let (partition, vp) = input.target(state)?;
            let mut registers = Vec::new();
            for _ in 0..input.u32()? {
                let (name, _, value) = (input.u32()?, input.take::<12>()?, input.u128()?);
                registers.push((name, value));
            }
            let missing = io::ErrorKind::NotFound;
            let apic = partition.apic;
            let vp = partition.vps.get_mut(&vp).ok_or(missing)?.idle()?;
            own_known(
                status,
                (apic, features),
                registers.iter().map(|&(name, _)| name),
            )?;
            // SAFETY: The request is on the VP, which is idle.
            unsafe { vp.check_dirty(status) }?;
            origins_valid(status, vp.register(PENDING.0), &registers)?;
            own_valid(status, &registers)?;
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
                // A pending interruption that the VMM sets is the vLAPIC's, and an activity clears
                // the latches.
                if name == PENDING.0 {
                    vp.set_register(ORIGIN.0, 0);
                } else if name == ACTIVITY.0 {
                    vp.set_register(LATCHED.0, 0);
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
                    vec![
                        partition.vps.len() as u64,
                        mapped.sum(),
                        0,
                        partition.empty_destinations,
                    ]
                }
                StatsScope::VP => {
                    let vp = state.partition(partition)?.vp(vp)?;
                    vec![vp.dispatches, vp.vmm_exits, 0, 0]
                }
                // The hv-wide scopes, which name no partition or VP.
                StatsScope::EXITS if partition == 0 && vp == 0 => (state.exits.reasons.iter())
                    .chain([&state.exits.other])
                    .flat_map(|counts| [counts.root, counts.children])
                    .collect(),
                StatsScope::FRAMES if partition == 0 && vp == 0 => {
                    let f = state.frames;
                    vec![
                        f.frames,
                        f.hv,
                        f.root,
                        f.shared,
                        f.pool_free,
                        f.pool_used,
                        f.reserved,
                    ]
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
                let (leaf, subleaf) = (input.u32()?, input.u32()?);
                let registers = supported_cpuid(&state.host_cpuid, leaf, subleaf);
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
            let cpu = &state.host_cpuid;
            let apic = (state.partitions.get(&partition)).is_some_and(|partition| partition.apic);
            let refusal =
                (entries.iter()).find_map(|(&key, &entry)| cpuid_refusal(cpu, key, entry, apic));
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
            let mut table = partition.vp(vp)?.cpuid.clone();
            table.extend(entries);
            if !pkru_saved(&table) {
                let refusal = Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR;
                return fail(status, io::ErrorKind::InvalidInput, refusal);
            }
            partition.vp(vp)?.cpuid = table;
        }
        CallCode::SET_MSR_POLICY => {
            let (partition, count, reserved) = (input.u64()?, input.u32()?, input.u32()?);
            let mut ranges = Vec::new();
            for _ in 0..count {
                let (first, last) = (input.u32()?, input.u32()?);
                ranges.push(MsrRange { first, last });
            }
            let paths = state.fast_paths;
            let partition = state.partition(partition)?;
            // hv can handle v0's MSRs, which no fast path takes, and the MSRs of its fast paths.
            let plain = HANDLEABLE_MSRS
                .into_iter()
                .filter(|&msr| !fast_path_msr(msr));
            let taken = fast_paths(paths).flat_map(|path| path.msrs.iter().copied());
            let handleable: Vec<_> = plain.chain(taken).collect();
            // A range must be in order, and hold only MSRs that hv can handle.
            let valid = |range: &MsrRange| {
                let msrs = range.first..=range.last;
                let handleable = handleable.iter().filter(|&&msr| msrs.contains(&msr));
                !msrs.is_empty()
                    && handleable.count() as u64 == u64::from(range.last - range.first) + 1
            };
            let held =
                |msr: &u32| (ranges.iter()).any(|range| (range.first..=range.last).contains(msr));
            let whole = FAST_PATHS.iter().all(|path| whole(path.msrs, held, path));
            if reserved != 0 || !ranges.iter().all(valid) || !whole {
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
        CallCode::SET_HYPERCALL_POLICY => {
            let paths = state.fast_paths;
            if paths == FastPaths::default() {
                let unknown = io::ErrorKind::Unsupported;
                return fail(status, unknown, Status::INVALID_HYPERCALL_CODE);
            }
            let (partition, count, reserved) = (input.u64()?, input.u32()?, input.u32()?);
            let mut codes = Vec::new();
            for _ in 0..count {
                codes.push(TlfsCallCode(input.u16()?));
            }
            let partition = state.partition(partition)?;
            // Each code must be a fast path's of hv's, and the fast paths whole.
            let taken =
                |code: &TlfsCallCode| fast_paths(paths).any(|p| p.hypercalls.contains(code));
            let held = |code: &TlfsCallCode| codes.contains(code);
            let whole = FAST_PATHS
                .iter()
                .all(|path| whole(path.hypercalls, held, path));
            let valid = codes.iter().all(taken) && whole;
            if reserved != 0 || count > HYPERCALL_POLICY_MAX || !valid {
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
            partition.hypercall_policy = codes;
        }
        CallCode::ASSERT_INTERRUPT => {
            // hvdrv doesn't claim the VP: an interrupt may be asserted while it runs.
            let (partition, vp) = input.target(state)?;
            let apic = partition.apic;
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
            if !apic {
                // hv holds the event for a stage A VP. The fake's runs inject none, so it stays
                // held until the VMM drops it.
                let held = if kind == InterruptType::NMI {
                    2
                } else {
                    vector
                };
                let name = HELD[held as usize / 128].0;
                vp.set_register(name, vp.register(name) | 1 << (held % 128));
            }
        }
        CallCode::ASSERT_VIRTUAL_INTERRUPT => {
            let partition = state.partition(input.u64()?)?;
            let (control, destination, vector) = (input.u64()?, input.u64()?, input.u32()?);
            let [vtl, reserved @ ..] = input.take::<4>()?;
            let kind = InterruptType((control & InterruptControl::TYPE) as u32);
            let logical = control & InterruptControl::LOGICAL_DESTINATION != 0;
            let valid = control & InterruptControl::RESERVED == 0
                && vtl == 0
                && reserved == [0; 3]
                && match kind {
                    InterruptType::FIXED | InterruptType::LOWEST_PRIORITY => {
                        (16..=255).contains(&vector)
                    }
                    InterruptType::NMI => true,
                    InterruptType::LOCAL_INT0 | InterruptType::LOCAL_INT1 => !logical,
                    _ => false,
                };
            if !valid {
                return fail(
                    status,
                    io::ErrorKind::InvalidInput,
                    Status::INVALID_PARAMETER,
                );
            }
            // hv checks the request before the partition's stage.
            if !partition.apic {
                let unsupported = io::ErrorKind::Unsupported;
                return fail(status, unsupported, Status::FEATURE_UNAVAILABLE);
            }
            partition.virtual_interrupts.push(VirtualInterruptCall {
                control: InterruptControl(control),
                destination,
                vector,
            });
            if partition.wake.is_none() {
                partition.empty_destinations = partition.empty_destinations.wrapping_add(1);
            }
            // hvdrv copies the prefix of hv's output page that the caller asks for.
            let wake = partition.wake.unwrap_or_default().0;
            let length = output.len().min(wake.len());
            output[..length].copy_from_slice(&wake[..length]);
            output[length..].fill(0);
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
