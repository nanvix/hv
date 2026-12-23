// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! ACPI: the RSDP, the system description tables that it leads to, and the processors that the
//! MADT lists.

use core::{iter, slice};

/// The boot page tables identity-map the first 4 GiB, where every table must lie.
const MAPPED: u64 = 1 << 32;
const RSDP_SIGNATURE: &[u8; 8] = b"RSD PTR ";
/// Where the RSDP may lie on PC-compatible systems: the first KiB of the EBDA, whose segment the
/// BIOS data area holds, and the BIOS area.
const EBDA_SEGMENT: u64 = 0x40e;
const EBDA_SEARCH: u64 = 1024;
const BIOS_AREA: u64 = 0xe_0000;
const BIOS_AREA_END: u64 = 0x10_0000;
/// The RSDP's ACPI 1.0 part, and the whole of a revision 2 RSDP.
const RSDP_V1_SIZE: u64 = 20;
const RSDP_V2_SIZE: u64 = 36;
/// The RSDP's RSDT and, from revision 2, XSDT addresses.
const RSDP_RSDT: usize = 16;
const RSDP_XSDT: usize = 24;
/// A system description table's header, and the MADT's fields before its entries.
const HEADER_SIZE: usize = 36;
const MADT_ENTRIES: usize = 44;
/// The MADT's processor entries, and their flags' enabled bit.
const LOCAL_APIC: u8 = 0;
const LOCAL_X2APIC: u8 = 9;
const ENABLED: u32 = 1 << 0;
/// The most processors that the payload keeps.
const CPUS_MAX: usize = 64;
/// The FADT's FIRMWARE_CTRL and DSDT fields and, from ACPI 2.0, X_FIRMWARE_CTRL and X_DSDT.
const FADT_FIRMWARE_CTRL: usize = 36;
const FADT_DSDT: usize = 40;
const FADT_X_FIRMWARE_CTRL: usize = 132;
const FADT_X_DSDT: usize = 140;
/// A generic address: its size, with the address space first and the address in its last 8 bytes,
/// and the ID of system I/O space.
const GAS_SIZE: usize = 12;
const SYSTEM_IO: u8 = 1;
/// The AML that a sleep state's package uses (ACPI 6.5, section 20.2): NameOp, the root prefix,
/// PackageOp, and the constants ZeroOp, OneOp, and BytePrefix.
const NAME_OP: u8 = 0x08;
const ROOT_PREFIX: u8 = b'\\';
const PACKAGE_OP: u8 = 0x12;
const ZERO_OP: u8 = 0x00;
const ONE_OP: u8 = 0x01;
const BYTE_PREFIX: u8 = 0x0a;
/// The largest sleep type, which the 3-bit SLP_TYP field holds.
const SLEEP_TYPE_MAX: u8 = 7;

/// The RSDP: `given`, the loader's, or else the one in the BIOS areas where the ACPI specification
/// puts it on PC-compatible systems: the EBDA's first KiB, and 0xE0000 to 0xFFFFF. QEMU's PVH
/// loader passes none.
pub fn rsdp(given: u64) -> u64 {
    if given != 0 {
        return given;
    }
    // SAFETY: the BIOS data area's EBDA segment, and the BIOS areas, lie below 1 MiB.
    let ebda = unsafe { bytes(EBDA_SEGMENT, 2) }.map_or(0, |segment| le(segment) << 4);
    let areas = [(ebda, ebda + EBDA_SEARCH), (BIOS_AREA, BIOS_AREA_END)];
    let mut addresses = areas
        .into_iter()
        .flat_map(|(start, end)| (start..end).step_by(16));
    // SAFETY: as above.
    let rsdp = |address: u64| unsafe { bytes(address, RSDP_V1_SIZE) };
    let valid = |head: &[u8]| &head[..8] == RSDP_SIGNATURE && sums_to_zero(head);
    addresses
        .find(|&address| rsdp(address).is_some_and(valid))
        .unwrap_or(0)
}

/// The system description tables that the RSDP leads to.
pub struct Acpi {
    /// The RSDP, over its Length from revision 2.
    rsdp: &'static [u8],
    /// The XSDT, or the RSDT before ACPI 2.0, and the size of its entries.
    root: &'static [u8],
    entry_size: usize,
}

impl Acpi {
    /// Checks the RSDP at `rsdp`, and the XSDT, or the RSDT before revision 2, that it points at:
    /// their signatures and checksums, the RSDP's extended one over its Length.
    ///
    /// # Safety
    ///
    /// `rsdp` is 0 or the loader's RSDP, which leads to tables in RAM.
    pub unsafe fn new(rsdp: u64) -> Result<Self, &'static str> {
        // SAFETY: the caller guarantees the RSDP, if any, lies in RAM.
        let v1 = unsafe { bytes(rsdp, RSDP_V1_SIZE) }.ok_or("there's no RSDP below 4 GiB")?;
        if &v1[..8] != RSDP_SIGNATURE || !sums_to_zero(v1) {
            return Err("the RSDP has a bad signature or checksum");
        }
        let (rsdp, root, entry_size, signature) = if v1[15] >= 2 {
            // SAFETY: a revision 2 RSDP is 36 bytes long, at least.
            let v2 = unsafe { bytes(rsdp, RSDP_V2_SIZE) }.ok_or("the RSDP crosses 4 GiB")?;
            let length = le(&v2[20..24]);
            if length < RSDP_V2_SIZE {
                return Err("the RSDP is shorter than revision 2's");
            }
            // SAFETY: the RSDP is as long as its Length says.
            let whole = unsafe { bytes(rsdp, length) }.ok_or("the RSDP crosses 4 GiB")?;
            if !sums_to_zero(whole) {
                return Err("the RSDP has a bad extended checksum");
            }
            (whole, le(&v2[RSDP_XSDT..RSDP_XSDT + 8]), 8, b"XSDT")
        } else {
            (v1, le(&v1[RSDP_RSDT..RSDP_RSDT + 4]), 4, b"RSDT")
        };
        // SAFETY: the RSDP points at its root table, in RAM.
        let root = unsafe { table(root) }.ok_or("the root table isn't below 4 GiB")?;
        if &root[..4] != signature {
            return Err("the RSDP's root table isn't an XSDT, or an RSDT before revision 2");
        }
        if !sums_to_zero(root) {
            return Err("the root table has a bad checksum");
        }
        if !(root.len() - HEADER_SIZE).is_multiple_of(entry_size) {
            return Err("the root table ends partway through an entry");
        }
        Ok(Self {
            rsdp,
            root,
            entry_size,
        })
    }

    /// The tables that the root table lists, or `None` for each one above 4 GiB.
    pub fn tables(&self) -> impl Iterator<Item = Option<&'static [u8]>> + '_ {
        listed(self.root, self.entry_size)
    }

    /// The first table with the signature `signature`.
    pub fn find(&self, signature: &[u8; 4]) -> Option<&'static [u8]> {
        self.tables()
            .flatten()
            .find(|table| &table[..4] == signature)
    }

    /// The DSDT that the FADT points at: X_DSDT, or DSDT where X_DSDT is 0 or absent.
    pub fn dsdt(&self) -> Option<&'static [u8]> {
        let fadt = self.find(b"FACP")?;
        let extended = fadt.get(FADT_X_DSDT..FADT_X_DSDT + 8).map_or(0, le);
        let address = match extended {
            0 => le(fadt.get(FADT_DSDT..FADT_DSDT + 4)?),
            address => address,
        };
        // SAFETY: the FADT points at the DSDT, in RAM.
        unsafe { table(address) }.filter(|dsdt| &dsdt[..4] == b"DSDT")
    }

    /// Every structure that the RSDP leads to below 4 GiB, through any of its addresses: the RSDP;
    /// the RSDT and, from revision 2, the XSDT; the tables that either one lists; and the DSDT and
    /// the FACS that each FADT among those points at, through its 32-bit fields and its 64-bit ones.
    pub fn structures(&self) -> impl Iterator<Item = &'static [u8]> + '_ {
        let roots = [(RSDP_RSDT, 4, b"RSDT"), (RSDP_XSDT, 8, b"XSDT")]
            .into_iter()
            .filter_map(|(at, size, signature)| {
                let address = self.rsdp.get(at..at + size).map_or(0, le);
                // SAFETY: the RSDP points at its root tables, in RAM.
                let root = unsafe { table(address) }.filter(|root| &root[..4] == signature)?;
                Some((root, size))
            });
        let tables =
            roots.flat_map(|(root, size)| iter::once(root).chain(listed(root, size).flatten()));
        iter::once(self.rsdp)
            .chain(tables.flat_map(|table| iter::once(table).chain(fadt_targets(table))))
    }
}

/// The tables that `root`, an RSDT or an XSDT whose entries are `size` bytes, lists, or `None` for
/// each one above 4 GiB.
fn listed(root: &'static [u8], size: usize) -> impl Iterator<Item = Option<&'static [u8]>> {
    root[HEADER_SIZE..]
        .chunks_exact(size)
        // SAFETY: the root table lists tables in RAM.
        .map(|entry| unsafe { table(le(entry)) })
}

/// If `sdt` is a FADT, the DSDT and the FACS that it points at below 4 GiB, through each of its
/// 32-bit and 64-bit fields that isn't 0.
fn fadt_targets(sdt: &'static [u8]) -> impl Iterator<Item = &'static [u8]> {
    let fields = [
        (FADT_FIRMWARE_CTRL, 4, b"FACS"),
        (FADT_DSDT, 4, b"DSDT"),
        (FADT_X_FIRMWARE_CTRL, 8, b"FACS"),
        (FADT_X_DSDT, 8, b"DSDT"),
    ];
    let fadt = (&sdt[..4] == b"FACP").then_some(sdt);
    fields.into_iter().filter_map(move |(at, size, signature)| {
        let address = fadt?.get(at..at + size).map_or(0, le);
        // SAFETY: the FADT points at the DSDT and the FACS, in RAM. A FACS is 64 bytes at least,
        // with its Length where a table's is.
        unsafe { table(address) }.filter(|target| &target[..4] == signature)
    })
}

/// The I/O port of a fixed register that `fadt` names, such as the PM timer: the generic address at
/// `extended` if it's set, as OSPM prefers it, provided it lies in I/O space, and else the 32-bit
/// address at `legacy`. OpenVMM's FADT sets only the generic addresses.
pub fn fixed_port(fadt: &[u8], legacy: usize, extended: usize) -> Option<u16> {
    let generic = fadt.get(extended..extended + GAS_SIZE);
    let address = match generic.map(|gas| (gas[0], le(&gas[4..]))) {
        Some((space, address)) if address != 0 => (space == SYSTEM_IO).then_some(address)?,
        _ => le(fadt.get(legacy..legacy + 4)?),
    };
    u16::try_from(address).ok().filter(|&port| port != 0)
}

/// The PM1a sleep type of the sleep state `state`, `_S3_` for one, in `dsdt`'s AML: the first
/// element of the package in its first `Name (state, Package (n) { a, b, ... })`, if that element
/// is a constant that fits SLP_TYP. Firmware defines sleep states in this form, so the payload
/// scans for it, as hv-acpi does for \_S5_, where an AML interpreter would evaluate the name.
pub fn sleep_type(dsdt: &[u8], state: &[u8; 4]) -> Option<u8> {
    let aml = dsdt.get(HEADER_SIZE..)?;
    let named =
        |at: usize| aml[..at].ends_with(&[NAME_OP]) || aml[..at].ends_with(&[NAME_OP, ROOT_PREFIX]);
    let at = (1..aml.len()).find(|&at| aml[at..].starts_with(state) && named(at))?;
    if aml.get(at + 4) != Some(&PACKAGE_OP) {
        return None;
    }
    // NumElements, then the elements, all inside the package.
    let (&count, elements) = package(aml, at + 5)?.split_first()?;
    let value = match elements {
        _ if count == 0 => return None,
        [ZERO_OP, ..] => 0,
        [ONE_OP, ..] => 1,
        [BYTE_PREFIX, value, ..] => *value,
        _ => return None,
    };
    (value <= SLEEP_TYPE_MAX).then_some(value)
}

/// The rest of the package whose PkgLength starts at `aml[start]`, past the PkgLength, which counts
/// itself too (ACPI 6.5, section 20.2.4). Bits 7:6 of its lead byte count the bytes that follow
/// it. Without any, bits 5:0 are the length; else bits 3:0 are its low nibble, and the bytes that
/// follow, least significant first, the rest.
fn package(aml: &[u8], start: usize) -> Option<&[u8]> {
    let lead = *aml.get(start)?;
    let follow = usize::from(lead >> 6);
    let rest = aml.get(start + 1..start + 1 + follow)?;
    let length = match follow {
        0 => usize::from(lead & 0x3f),
        _ => {
            let high = rest
                .iter()
                .rev()
                .fold(0, |high, &byte| high << 8 | usize::from(byte));
            high << 4 | usize::from(lead & 0xf)
        }
    };
    aml.get(start + 1 + follow..start.checked_add(length)?)
}

/// The x2APIC IDs of the processors that the MADT lists, in its order.
pub struct Cpus {
    ids: [u32; CPUS_MAX],
    len: usize,
    complete: bool,
}

impl Cpus {
    /// The processors that `madt` lists as enabled, up to [`CPUS_MAX`].
    pub fn new(madt: &[u8]) -> Self {
        Self::with_flags(madt, ENABLED)
    }

    /// Every processor that `madt` lists, enabled or not, up to [`CPUS_MAX`].
    pub fn listed(madt: &[u8]) -> Self {
        Self::with_flags(madt, 0)
    }

    /// The processors in `madt` whose entries have every flag in `flags`.
    fn with_flags(madt: &[u8], flags: u32) -> Self {
        let mut cpus = Self {
            ids: [0; CPUS_MAX],
            len: 0,
            complete: true,
        };
        let mut rest = madt.get(MADT_ENTRIES..).unwrap_or_default();
        while let [kind, length, ..] = *rest {
            let Some(entry) = rest.get(..usize::from(length)).filter(|_| length >= 2) else {
                break;
            };
            let id = match (kind, entry.len()) {
                (LOCAL_APIC, 8) => {
                    (le(&entry[4..8]) as u32 & flags == flags).then(|| entry[3].into())
                }
                (LOCAL_X2APIC, 16) => {
                    (le(&entry[8..12]) as u32 & flags == flags).then(|| le(&entry[4..8]) as u32)
                }
                _ => None,
            };
            if let Some(id) = id {
                match cpus.ids.get_mut(cpus.len) {
                    Some(slot) => {
                        *slot = id;
                        cpus.len += 1;
                    }
                    None => cpus.complete = false,
                }
            }
            rest = &rest[entry.len()..];
        }
        cpus
    }

    pub fn ids(&self) -> &[u32] {
        &self.ids[..self.len]
    }

    /// Whether these are all the processors, none past [`CPUS_MAX`] left out.
    pub fn complete(&self) -> bool {
        self.complete
    }
}

/// Whether `bytes` sum to zero, as an ACPI checksum makes them.
pub fn sums_to_zero(bytes: &[u8]) -> bool {
    bytes.iter().fold(0u8, |sum, &byte| sum.wrapping_add(byte)) == 0
}

/// The little-endian number in `bytes`, which are at most 8.
fn le(bytes: &[u8]) -> u64 {
    let mut value = [0; 8];
    value[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(value)
}

/// The table at `address`, over the length in its header, if the boot page tables map it all.
///
/// # Safety
///
/// `address` is 0 or a table in RAM, which stays unchanged.
unsafe fn table(address: u64) -> Option<&'static [u8]> {
    // SAFETY: the caller guarantees the table lies in RAM.
    let header = unsafe { bytes(address, HEADER_SIZE as u64) }?;
    let length = le(&header[4..8]);
    // SAFETY: as above, over the table's length.
    (length >= HEADER_SIZE as u64).then(|| unsafe { bytes(address, length) })?
}

/// The `len` bytes at `address`, if the boot page tables map them all.
///
/// # Safety
///
/// `address` is 0 or the start of `len` bytes of RAM, which stay unchanged.
unsafe fn bytes(address: u64, len: u64) -> Option<&'static [u8]> {
    let end = address.checked_add(len)?;
    // SAFETY: the caller guarantees the bytes are RAM, and the boot page tables map them.
    (address != 0 && end <= MAPPED)
        .then(|| unsafe { slice::from_raw_parts(address as *const u8, len as usize) })
}
