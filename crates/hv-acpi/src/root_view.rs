// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root partition's ACPI view: root-owned copies of the firmware tables that hv changes before
//! the root reads them, in memory that hv reserves for the root.
//!
//! hv reads the firmware's tables through [`AcpiMemory`], and validates every table that an
//! address in a table leads to before the root's view lists it, down to the DSDT and the FACS that
//! the FADT points at. The root doesn't see the DMAR or the IVRS, because hv owns the IOMMUs: its
//! RSDT and XSDT list every other table that the firmware's list, with the root's MADT in place of
//! the firmware's.
//!
//! Given hv-ctl's device, the view also presents it on a segment that the firmware's MCFG doesn't
//! list (docs/architecture/hv-ctl.md, "Where it appears"): the root's MCFG, a copy of the
//! firmware's, or a fresh one, with the device's allocation added, takes the firmware's place, and
//! the root's RSDT and XSDT list it and hv-ctl's SSDT last.
pub mod fadt;
pub mod madt;
pub mod mcfg;
#[cfg(verus_keep_ghost)]
mod proofs;
pub mod reserved;
pub mod rsdp;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod ssdt;
#[cfg(test)]
mod tests;

use core::fmt;

use crate::Error;
use crate::bytes::{read_u32, read_u64, starts_with};
use crate::mcfg::{ALLOCATION_LEN, FIXED_LEN};
use crate::rsdp::Rsdp;
#[cfg(verus_only)]
use crate::rsdp::V2_LEN;
#[cfg(verus_only)]
use crate::sdt::spec::table_at;
use crate::sdt::{HEADER_LEN, checksum};
#[cfg(verus_only)]
use crate::write::proofs::lemma_append;
#[cfg(verus_only)]
use crate::write::spec::same_outside;
use crate::write::{copy, finish, write_u32, write_u64};
use madt::copy_madt;
use mcfg::copy_mcfg;
use rsdp::write_rsdp;
use ssdt::{SSDT_LEN, write_ssdt};
use vstd::prelude::*;

verus! {

/// The physical memory that holds the firmware's ACPI tables: hv's view of the memory map's ACPI
/// regions.
pub trait AcpiMemory {
    /// The bytes from `address` to the end of the ACPI region that holds it, if one does.
    spec fn spec_bytes_at(&self, address: u64) -> Option<Seq<u8>>;

    fn bytes_at(&self, address: u64) -> (r: Option<&[u8]>)
        ensures
            match r {
                Some(b) => self.spec_bytes_at(address) == Some(b@),
                None => self.spec_bytes_at(address) is None,
            },
    ;
}

/// The table at `address`, if one ACPI region holds all of it and it sums to zero. It never fails
/// with `Missing`, which says that no table is listed.
pub fn table<M: AcpiMemory>(mem: &M, address: u64) -> (r: Result<&[u8], Error>)
    ensures
        match r {
            Ok(t) => spec::table(mem, address) == Some(t@),
            Err(error) => spec::table(mem, address) is None && error != Error::Missing,
        },
        r matches Ok(t) ==> table_at(t@) == Some(t@),
{
    let bytes = match mem.bytes_at(address) {
        Some(bytes) => bytes,
        None => return Err(Error::Address),
    };
    if bytes.len() < HEADER_LEN {
        return Err(Error::Truncated);
    }
    let len = read_u32(bytes, 4) as usize;
    if len < HEADER_LEN {
        return Err(Error::Length);
    }
    if len > bytes.len() {
        return Err(Error::Truncated);
    }
    let t = &bytes[..len];
    if checksum(t) != 0 {
        return Err(Error::Checksum);
    }
    proof { proofs::lemma_whole(bytes@, len as int) }
    Ok(t)
}

/// The table at `address`, if it's valid, and so are the tables that it points at.
fn checked<M: AcpiMemory>(mem: &M, address: u64) -> (r: Result<&[u8], Error>)
    ensures
        r is Ok <==> spec::valid(mem, address),
        r matches Ok(t) ==> spec::table(mem, address) == Some(t@),
{
    let t = table(mem, address)?;
    if starts_with(t, 0, &crate::fadt::SIGNATURE) {
        fadt::check(mem, t)?;
    }
    Ok(t)
}

/// The tables that the root's view adds for hv-ctl (docs/architecture/hv-ctl.md, "Where it
/// appears"), at these physical addresses: the root's MCFG, in place of the firmware's, and
/// hv-ctl's SSDT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Added {
    /// The root's MCFG, with an allocation for hv-ctl's segment.
    pub mcfg: u64,
    /// hv-ctl's SSDT.
    pub ssdt: u64,
}

/// Writes the root table entry that holds `address` to `out[at..]`: 8 bytes if `wide`, 4 if not.
fn write_entry(out: &mut [u8], at: usize, address: u64, wide: bool)
    requires
        at + spec::width(wide) <= old(out).len(),
        !wide ==> address <= u32::MAX,
    ensures
        same_outside(old(out)@, final(out)@, at as int, at + spec::width(wide)),
        final(out)@.subrange(at as int, at + spec::width(wide)) == spec::encoded(address, wide),
{
    if wide {
        write_u64(out, at, address);
    } else {
        write_u32(out, at, address as u32);
    }
}

/// Writes the root table entries of the tables `added` for hv-ctl, if any, to `out[at..]`.
fn write_added(out: &mut [u8], at: usize, added: Option<Added>, wide: bool)
    requires
        at + spec::extra(added, wide) <= old(out).len(),
        spec::added_fit(added, wide),
    ensures
        same_outside(old(out)@, final(out)@, at as int, at + spec::extra(added, wide)),
        final(out)@.subrange(at as int, at + spec::extra(added, wide)) == spec::added_entries(
            added,
            wide,
        ),
{
    if let Some(a) = added {
        let width: usize = if wide {
            8
        } else {
            4
        };
        let ghost before = out@;
        write_entry(out, at, a.mcfg, wide);
        let ghost middle = out@;
        write_entry(out, at + width, a.ssdt, wide);
        proof {
            let (mcfg, ssdt) = (spec::encoded(a.mcfg, wide), spec::encoded(a.ssdt, wide));
            assert(out@.subrange(at as int, at + width) =~= middle.subrange(at as int, at + width));
            assert(out@.subrange(at as int, at + 2 * width) =~= mcfg + ssdt);
            assert(same_outside(before, out@, at as int, at + 2 * width));
        }
    }
}

/// Copies the root table at `root`, the XSDT if `wide` and the RSDT otherwise, to `out[off..]`, and
/// returns the copy's length. The copy lists the tables that the firmware's lists, apart from the
/// ones that the root doesn't see, with `madt` in place of the MADT. With tables `added` for
/// hv-ctl, it also leaves out the firmware's MCFG, and lists the added ones last. Fails if the
/// root table, a table that it lists, or the DSDT or FACS of an FADT that it lists isn't valid, if
/// the added entries would take the copy's length past what its 32-bit length field holds, or if
/// `out[off..]` has no room for the root table and the added entries.
pub fn copy_root<M: AcpiMemory>(
    mem: &M,
    root: u64,
    wide: bool,
    madt: u64,
    added: Option<Added>,
    out: &mut [u8],
    off: usize,
) -> (r: Result<usize, Error>)
    requires
        !wide ==> madt <= u32::MAX,
        spec::added_fit(added, wide),
    ensures
        r is Ok <==> (spec::root_table(mem, root, wide) matches Some(t) && t.len() + spec::extra(
            added,
            wide,
        ) <= u32::MAX && off + t.len() + spec::extra(added, wide) <= old(out).len()
            && spec::all_valid(mem, spec::listed(t, HEADER_LEN as int, wide))),
        r matches Ok(n) ==> spec::root_table(mem, root, wide) matches Some(t) && spec::is_root_copy(
            mem,
            madt,
            added,
            t,
            wide,
            final(out)@.subrange(off as int, off + n),
        ) && spec::lists(mem, madt, added, t, wide, final(out)@.subrange(off as int, off + n)),
        r matches Ok(n) ==> off + n <= old(out).len() && same_outside(
            old(out)@,
            final(out)@,
            off as int,
            off + n,
        ),
{
    let t = table(mem, root)?;
    let signature = if wide {
        &crate::xsdt::SIGNATURE
    } else {
        &crate::rsdt::SIGNATURE
    };
    if !starts_with(t, 0, signature) {
        return Err(Error::Signature);
    }
    let width: usize = if wide {
        8
    } else {
        4
    };
    let extra = if added.is_some() {
        2 * width
    } else {
        0
    };
    if t.len() > u32::MAX as usize - extra {
        return Err(Error::Length);
    }
    if off > out.len() || out.len() - off < t.len() || out.len() - off - t.len() < extra {
        return Err(Error::Space);
    }
    copy(out, off, &t[..HEADER_LEN]);
    let mut pos = HEADER_LEN;
    let mut end = off + HEADER_LEN;
    while t.len() - pos >= width
        invariant
            spec::root_table(mem, root, wide) == Some(t@),
            HEADER_LEN <= pos <= t.len() <= u32::MAX,
            off + HEADER_LEN <= end <= off + pos,
            off + t.len() + extra <= out.len(),
            width == spec::width(wide),
            extra == spec::extra(added, wide),
            !wide ==> madt <= u32::MAX,
            spec::added_fit(added, wide),
            spec::all_valid(mem, spec::listed(t@, HEADER_LEN as int, wide)) == spec::all_valid(
                mem,
                spec::listed(t@, pos as int, wide),
            ),
            same_outside(old(out)@, out@, off as int, end as int),
            out@.subrange(off as int, off + HEADER_LEN) == t@.subrange(0, HEADER_LEN as int),
            out@.subrange(off + HEADER_LEN, end as int) + spec::kept(
                mem,
                madt,
                added,
                t@,
                pos as int,
                wide,
            ) == spec::kept(mem, madt, added, t@, HEADER_LEN as int, wide),
        decreases t.len() - pos,
    {
        let address = if wide {
            read_u64(t, pos)
        } else {
            read_u32(t, pos) as u64
        };
        proof {
            reveal(spec::kept);
            proofs::lemma_listed(mem, t@, pos as int, wide);
        }
        let listed = checked(mem, address)?;
        let dropped = starts_with(listed, 0, &crate::dmar::SIGNATURE) || starts_with(
            listed,
            0,
            &crate::ivrs::SIGNATURE,
        ) || (added.is_some() && starts_with(listed, 0, &crate::mcfg::SIGNATURE));
        if !dropped {
            let ghost before = out@;
            let ghost entry;
            if starts_with(listed, 0, &crate::madt::SIGNATURE) {
                write_entry(out, end, madt, wide);
                proof { entry = spec::encoded(madt, wide) }
            } else {
                copy(out, end, &t[pos..pos + width]);
                proof { entry = t@.subrange(pos as int, pos + width) }
            }
            proof {
                lemma_append(
                    before,
                    out@,
                    off as int,
                    off + HEADER_LEN,
                    end as int,
                    entry,
                    spec::kept(mem, madt, added, t@, pos + width, wide),
                    spec::kept(mem, madt, added, t@, HEADER_LEN as int, wide),
                )
            }
            end += width;
        }
        pos += width;
    }
    let ghost (looped, done) = (out@, end as int);
    write_added(out, end, added, wide);
    end += extra;
    let ghost copied = out@;
    finish(out, off, end);
    proof {
        proofs::lemma_root_copied(
            mem,
            madt,
            added,
            t@,
            wide,
            pos as int,
            off as int,
            done,
            old(out)@,
            looped,
            copied,
            out@,
        );
    }
    Ok(end - off)
}

/// Where the root's view lies: physical addresses in the memory that hv reserves for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootView {
    /// The root's RSDP, which the root's boot parameters point to.
    pub rsdp: u64,
    /// The root's copy of the MADT.
    pub madt: u64,
    /// The root's copy of the XSDT, or 0 if the firmware has no XSDT.
    pub xsdt: u64,
    /// The root's copy of the RSDT, or 0 if the firmware has no RSDT.
    pub rsdt: u64,
    /// hv-ctl's device, if the view presents it.
    pub hvctl: Option<Presented>,
    /// How many bytes of the memory the view takes, from its start.
    pub len: usize,
}

/// hv-ctl's device (docs/architecture/hv-ctl.md, "Where it appears"), for the root's view to
/// present: physical addresses in hv's memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Device {
    /// The ECAM range of the device's segment, bus 0: 1 MiB below 4 GiB.
    pub ecam: u32,
    /// The register window: 8 KiB.
    pub window: u64,
}

/// How the root's view presents hv-ctl's device: its tables, and its segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Presented {
    /// The root's MCFG and hv-ctl's SSDT.
    pub tables: Added,
    /// The device's PCI segment.
    pub segment: u16,
}

/// The first table with `signature` that the RSDP's root table lists: the XSDT if the RSDP gives
/// one, as OSPM does, and the RSDT otherwise. Fails if the root table or a table before the one
/// with `signature` isn't valid, or if no table has `signature`: with `Missing` only if each table
/// that the root table lists is valid.
pub fn find<'m, M: AcpiMemory>(mem: &'m M, rsdp: &Rsdp, signature: &[u8; 4]) -> (r: Result<
    &'m [u8],
    Error,
>)
    ensures
        match r {
            Ok(t) => spec::found(mem, *rsdp, signature@) == Some(t@),
            Err(_) => spec::found(mem, *rsdp, signature@) is None,
        },
        r matches Ok(t) ==> table_at(t@) == Some(t@),
        r matches Err(error) ==> error == Error::Missing ==> spec::unlisted(mem, *rsdp, signature@),
{
    let (t, wide) = primary(mem, rsdp)?;
    let width: usize = if wide {
        8
    } else {
        4
    };
    let mut pos = HEADER_LEN;
    while t.len() - pos >= width
        invariant
            HEADER_LEN <= pos <= t.len(),
            width == spec::width(wide),
            spec::found(mem, *rsdp, signature@) == spec::find_in(
                mem,
                spec::listed(t@, pos as int, wide),
                signature@,
            ),
            spec::unlisted(mem, *rsdp, signature@) == spec::none_in(
                mem,
                spec::listed(t@, pos as int, wide),
                signature@,
            ),
        decreases t.len() - pos,
    {
        let address = if wide {
            read_u64(t, pos)
        } else {
            read_u32(t, pos) as u64
        };
        proof { proofs::lemma_find_step(mem, t@, pos as int, wide, signature@) }
        let listed = table(mem, address)?;
        if starts_with(listed, 0, signature) {
            return Ok(listed);
        }
        pos += width;
    }
    Err(Error::Missing)
}

/// The table with `signature` that the RSDP's root table lists, as `find` finds it, where the root
/// table lists only one. Fails with `second` if it lists another one, and also if any table that it
/// lists isn't valid; and with `Missing` only if each is valid, and none has `signature`.
pub fn single<'m, M: AcpiMemory>(mem: &'m M, rsdp: &Rsdp, signature: &[u8; 4], second: Error) -> (r:
    Result<&'m [u8], Error>)
    requires
        second != Error::Missing,
    ensures
        r matches Ok(t) ==> spec::single(mem, *rsdp, signature@) == Some(t@),
        r matches Ok(t) ==> table_at(t@) == Some(t@),
        r matches Err(error) ==> error == Error::Missing ==> spec::unlisted(mem, *rsdp, signature@),
{
    let (t, wide) = primary(mem, rsdp)?;
    let width: usize = if wide {
        8
    } else {
        4
    };
    let mut found: Option<&[u8]> = None;
    let mut pos = HEADER_LEN;
    while t.len() - pos >= width
        invariant
            second != Error::Missing,
            found matches Some(f) ==> table_at(f@) == Some(f@),
            HEADER_LEN <= pos <= t.len(),
            width == spec::width(wide),
            ({
                let rest = spec::listed(t@, pos as int, wide);
                let single = spec::single(mem, *rsdp, signature@);
                match found {
                    Some(f) => spec::none_in(mem, rest, signature@) ==> single == Some(f@),
                    None => single == spec::single_in(mem, rest, signature@) && spec::unlisted(
                        mem,
                        *rsdp,
                        signature@,
                    ) == spec::none_in(mem, rest, signature@),
                }
            }),
        decreases t.len() - pos,
    {
        let address = if wide {
            read_u64(t, pos)
        } else {
            read_u32(t, pos) as u64
        };
        proof { proofs::lemma_find_step(mem, t@, pos as int, wide, signature@) }
        let listed = table(mem, address)?;
        if starts_with(listed, 0, signature) {
            if found.is_some() {
                return Err(second);
            }
            found = Some(listed);
        }
        pos += width;
    }
    match found {
        Some(f) => Ok(f),
        None => Err(Error::Missing),
    }
}

/// The root table that the RSDP leads to, and whether it's the XSDT, with entries of 8 bytes: the
/// XSDT if the RSDP gives one, as OSPM does, and the RSDT otherwise. Fails if it isn't valid, and
/// with `Missing` if the RSDP gives neither.
pub(crate) fn primary<'m, M: AcpiMemory>(mem: &'m M, rsdp: &Rsdp) -> (r: Result<
    (&'m [u8], bool),
    Error,
>)
    ensures
        match (r, spec::primary(*rsdp)) {
            (Ok((t, wide)), Some((root, w))) => wide == w && spec::root_table(mem, root, wide)
                == Some(t@) && HEADER_LEN <= t.len(),
            (Err(error), Some((root, w))) => spec::root_table(mem, root, w) is None && error
                != Error::Missing,
            (Err(error), None) => error == Error::Missing,
            (Ok(_), None) => false,
        },
{
    let xsdt = rsdp.xsdt_address.unwrap_or(0);
    let (root, wide) = if xsdt != 0 {
        (xsdt, true)
    } else if rsdp.rsdt_address != 0 {
        (rsdp.rsdt_address as u64, false)
    } else {
        return Err(Error::Missing);
    };
    let t = table(mem, root)?;
    let expected = if wide {
        &crate::xsdt::SIGNATURE
    } else {
        &crate::rsdt::SIGNATURE
    };
    if !starts_with(t, 0, expected) {
        return Err(Error::Signature);
    }
    Ok((t, wide))
}

/// Where the next copy goes after `at`: the next multiple of 8, if `len` bytes have room for a
/// table header there.
fn next_copy(at: usize, len: usize) -> (r: Result<usize, Error>)
    ensures
        r matches Ok(n) ==> at <= n && n + HEADER_LEN <= len,
{
    let pad = (8 - at % 8) % 8;
    if at > len || len - at < pad + HEADER_LEN {
        return Err(Error::Space);
    }
    Ok(at + pad)
}

/// Where the root's copies start in their memory: after the RSDP, aligned to 8.
pub const COPIES: usize = 40;

/// How much memory `build` needs at most for the root's view of the tables that the firmware's
/// RSDP at `rsdp` leads to: the RSDP's slot, then room for the firmware's MADT, XSDT, and RSDT,
/// each copy aligned to 8, since no copy is longer than its source; and with hv-ctl's device,
/// `device`, room for the root's MCFG and hv-ctl's SSDT, and their entries in the root tables.
/// Fails as `build` does on an invalid RSDP, MADT, MCFG, or root table.
pub fn max_len<M: AcpiMemory>(mem: &M, rsdp: u64, device: bool) -> (r: Result<u64, Error>)
    ensures
        r matches Ok(n) ==> mem.spec_bytes_at(rsdp) matches Some(bytes) && n == spec::max_len(
            mem,
            crate::rsdp::spec::spec_rsdp(bytes),
            device,
        ),
{
    let firmware = match mem.bytes_at(rsdp) {
        Some(bytes) => Rsdp::parse(bytes)?,
        None => return Err(Error::Address),
    };
    let mut len = COPIES as u64 + find(mem, &firmware, &crate::madt::SIGNATURE)?.len() as u64;
    let xsdt = firmware.xsdt_address.unwrap_or(0);
    if xsdt != 0 {
        len += 7 + table(mem, xsdt)?.len() as u64;
    }
    if firmware.rsdt_address != 0 {
        len += 7 + table(mem, firmware.rsdt_address as u64)?.len() as u64;
    }
    if device {
        let room = 7 + ALLOCATION_LEN + 7 + SSDT_LEN + 16 + 8;
        len += source(mem, &firmware)?.len() as u64 + room as u64;
    }
    Ok(len)
}

/// The MCFG that the root's MCFG copies: the firmware's, or [`mcfg::FRESH`] if the firmware lists
/// none, or one too short for an MCFG's fixed part, which Linux would ignore. Fails as `find` does
/// on an invalid root table, or an invalid table before the MCFG.
fn source<'m, M: AcpiMemory>(mem: &'m M, firmware: &Rsdp) -> (r: Result<&'m [u8], Error>)
    ensures
        r matches Ok(t) ==> t@ == spec::source(mem, *firmware) && FIXED_LEN <= t.len() <= u32::MAX,
{
    match find(mem, firmware, &crate::mcfg::SIGNATURE) {
        Ok(t) => {
            if t.len() >= FIXED_LEN {
                Ok(t)
            } else {
                Ok(&mcfg::FRESH)
            }
        },
        Err(Error::Missing) => Ok(&mcfg::FRESH),
        Err(error) => Err(error),
    }
}

/// Writes the root's MCFG and hv-ctl's SSDT for hv-ctl's device, if there's one, `device`, to `out`, which lies at `base`, each at
/// the first multiple of 8 at or after where the last ends, from `at` on. Returns how the view
/// presents the device and where the tables end: it doesn't, and writes nothing, if there's none,
/// or if the MCFG that the root's copies lists every segment. Fails if `device`'s register window runs past the
/// address space's end, if the MCFG can't be found, or if `out` has no room for the tables.
fn write_hvctl<M: AcpiMemory>(
    mem: &M,
    firmware: &Rsdp,
    device: Option<Device>,
    out: &mut [u8],
    base: u64,
    at: usize,
) -> (r: Result<(Option<Presented>, usize), Error>)
    requires
        base + old(out).len() <= LIMIT,
        at <= old(out).len(),
    ensures
        r matches Ok((hvctl, end)) ==> {
            &&& at <= end <= old(out).len()
            &&& same_outside(old(out)@, final(out)@, at as int, end as int)
            &&& spec::shows(mem, *firmware, device, final(out)@, base, hvctl, end as int)
            &&& hvctl matches Some(p) ==> at <= p.tables.mcfg - base && at <= p.tables.ssdt - base
                && spec::added_fit(Some(p.tables), false)
        },
{
    let device = match device {
        Some(device) => device,
        None => return Ok((None, at)),
    };
    if device.window > 0xffff_ffff_ffff_e000 {
        return Err(Error::Range);
    }
    let source = source(mem, firmware)?;
    let segment = match mcfg::segment(source) {
        Some(segment) => segment,
        None => return Ok((None, at)),
    };
    let mcfg_off = next_copy(at, out.len())?;
    let mcfg_len = copy_mcfg(source, segment, device.ecam as u64, out, mcfg_off)?;
    let mcfg_at = base + mcfg_off as u64;
    proof { proofs::lemma_placed(out@, base, mcfg_at, mcfg_len as int) }
    let ssdt_off = next_copy(mcfg_off + mcfg_len, out.len())?;
    if out.len() - ssdt_off < SSDT_LEN {
        return Err(Error::Space);
    }
    let ghost before = out@;
    write_ssdt(segment, device.ecam, device.window, out, ssdt_off);
    let ssdt_at = base + ssdt_off as u64;
    proof {
        proofs::lemma_kept_at(before, out@, ssdt_off as int, ssdt_off + SSDT_LEN, base, mcfg_at);
        proofs::lemma_placed(out@, base, ssdt_at, SSDT_LEN as int);
    }
    let tables = Added { mcfg: mcfg_at, ssdt: ssdt_at };
    Ok((Some(Presented { tables, segment }), ssdt_off + SSDT_LEN))
}

/// Copies the root table at `root`, the XSDT if `wide`, to the first multiple of 8 at or after
/// `at` in `out`, which lies at `base`, with `madt` as the MADT copy's address and the tables
/// `added` for hv-ctl. Returns the copy's address and where it ends.
#[allow(clippy::too_many_arguments, reason = "the table, what the copy lists, and where it goes")]
fn copy_next<M: AcpiMemory>(
    mem: &M,
    root: u64,
    wide: bool,
    madt: u64,
    added: Option<Added>,
    out: &mut [u8],
    base: u64,
    at: usize,
) -> (r: Result<(u64, usize), Error>)
    requires
        madt <= u32::MAX,
        spec::added_fit(added, wide),
        base + old(out).len() <= LIMIT,
    ensures
        r matches Ok((address, end)) ==> {
            &&& at <= address - base <= end <= old(out).len()
            &&& base <= address
            &&& same_outside(old(out)@, final(out)@, at as int, end as int)
            &&& spec::root_copied(
                mem,
                madt,
                added,
                root,
                wide,
                final(out)@,
                base,
                address,
                end as int,
            )
        },
{
    let off = next_copy(at, out.len())?;
    let len = copy_root(mem, root, wide, madt, added, out, off)?;
    let address = base + off as u64;
    proof {
        reveal(spec::is_root_copy);
        proofs::lemma_placed(out@, base, address, len as int);
    }
    Ok((address, off + len))
}

/// Copies the root tables that the firmware's RSDP `firmware` gives, the XSDT and then the RSDT,
/// each to the first multiple of 8 at or after where the last copy ends, from `at` on, in `out`,
/// which lies at `base`, with `madt` as the MADT copy's address and the tables `added` for hv-ctl.
/// Returns the copies' addresses, 0 for a root table that the firmware doesn't have, and where
/// they end.
fn copy_roots<M: AcpiMemory>(
    mem: &M,
    firmware: &Rsdp,
    madt: u64,
    added: Option<Added>,
    out: &mut [u8],
    base: u64,
    at: usize,
) -> (r: Result<(u64, u64, usize), Error>)
    requires
        madt <= u32::MAX,
        spec::added_fit(added, false),
        base + old(out).len() <= LIMIT,
        at <= old(out).len(),
    ensures
        r matches Ok((xsdt_at, rsdt_at, end)) ==> {
            &&& at <= end <= old(out).len()
            &&& same_outside(old(out)@, final(out)@, at as int, end as int)
            &&& rsdt_at <= u32::MAX
            &&& if spec::xsdt_of(*firmware) == 0 {
                xsdt_at == 0
            } else {
                at <= xsdt_at - base && spec::root_copied(
                    mem,
                    madt,
                    added,
                    spec::xsdt_of(*firmware),
                    true,
                    final(out)@,
                    base,
                    xsdt_at,
                    end as int,
                )
            }
            &&& if firmware.rsdt_address == 0 {
                rsdt_at == 0
            } else {
                at <= rsdt_at - base && spec::root_copied(
                    mem,
                    madt,
                    added,
                    firmware.rsdt_address as u64,
                    false,
                    final(out)@,
                    base,
                    rsdt_at,
                    end as int,
                )
            }
        },
{
    let mut end = at;
    let xsdt = firmware.xsdt_address.unwrap_or(0);
    let mut xsdt_at = 0;
    if xsdt != 0 {
        let (address, next) = copy_next(mem, xsdt, true, madt, added, out, base, end)?;
        xsdt_at = address;
        end = next;
    }
    let mut rsdt_at = 0;
    if firmware.rsdt_address != 0 {
        let ghost before = out@;
        let root = firmware.rsdt_address as u64;
        let (address, next) = copy_next(mem, root, false, madt, added, out, base, end)?;
        proof {
            reveal(spec::is_root_copy);
            if xsdt != 0 {
                proofs::lemma_kept_at(before, out@, end as int, next as int, base, xsdt_at);
            }
        }
        rsdt_at = address;
        end = next;
    }
    Ok((xsdt_at, rsdt_at, end))
}

/// Builds the root's ACPI view in `out`, the memory that hv reserves for it at the physical address
/// `base`, below 4 GiB, from the firmware's RSDP at `rsdp`. `apic_ids` lists the x2APIC IDs of
/// the root vCPUs, which must all be below [`APIC_ID_LIMIT`]. With `device`, the view presents
/// hv-ctl's device, unless the firmware's MCFG lists every PCI segment. The view starts with the
/// root's RSDP, followed by the root's copies of the MADT, the root's MCFG and hv-ctl's SSDT if it
/// presents the device, and the root's copies of the XSDT and the RSDT.
pub fn build<M: AcpiMemory>(
    mem: &M,
    rsdp: u64,
    apic_ids: &[u32],
    device: Option<Device>,
    out: &mut [u8],
    base: u64,
) -> (r: Result<RootView, Error>)
    ensures
        r matches Ok(view) ==> spec::is_view(mem, rsdp, apic_ids@, device, base, final(out)@, view),
{
    if !reachable(apic_ids) {
        return Err(Error::ApicId);
    }
    if out.len() < COPIES || base > LIMIT || out.len() as u64 > LIMIT - base {
        return Err(Error::Space);
    }
    let firmware = match mem.bytes_at(rsdp) {
        Some(bytes) => Rsdp::parse(bytes)?,
        None => return Err(Error::Address),
    };
    let madt = find(mem, &firmware, &crate::madt::SIGNATURE)?;
    let madt_len = copy_madt(madt, apic_ids, out, COPIES)?;
    let madt_at = base + COPIES as u64;
    proof { proofs::lemma_placed(out@, base, madt_at, madt_len as int) }
    let mut end = COPIES + madt_len;
    let ghost before = out@;
    let (hvctl, next) = write_hvctl(mem, &firmware, device, out, base, end)?;
    proof { proofs::lemma_kept_at(before, out@, end as int, next as int, base, madt_at) }
    end = next;
    #[allow(clippy::manual_map, reason = "Verus doesn't prove what Option::map returns here")]
    let added = match hvctl {
        Some(p) => Some(p.tables),
        None => None,
    };
    let ghost (before, len) = (out@, end as int);
    let (xsdt_at, rsdt_at, next) = copy_roots(mem, &firmware, madt_at, added, out, base, end)?;
    proof {
        proofs::lemma_kept_at(before, out@, len, next as int, base, madt_at);
        proofs::lemma_presents_kept(
            mem,
            firmware,
            device,
            hvctl,
            before,
            out@,
            base,
            len,
            next as int,
            len,
            next as int,
        );
    }
    end = next;
    let ghost before = out@;
    write_rsdp(&firmware, rsdt_at as u32, xsdt_at, out, 0);
    proof {
        reveal(spec::is_root_copy);
        proofs::lemma_kept_at(before, out@, 0, V2_LEN as int, base, madt_at);
        if spec::xsdt_of(firmware) != 0 {
            proofs::lemma_kept_at(before, out@, 0, V2_LEN as int, base, xsdt_at);
        }
        if firmware.rsdt_address != 0 {
            proofs::lemma_kept_at(before, out@, 0, V2_LEN as int, base, rsdt_at);
        }
        proofs::lemma_presents_kept(
            mem,
            firmware,
            device,
            hvctl,
            before,
            out@,
            base,
            end as int,
            end as int,
            0,
            V2_LEN as int,
        );
    }
    Ok(RootView { rsdp: base, madt: madt_at, xsdt: xsdt_at, rsdt: rsdt_at, hvctl, len: end })
}

/// Device interrupts reach only the x2APIC IDs below this without interrupt remapping: MSIs and
/// I/O APIC entries carry 8 destination bits, and 0xff is the broadcast.
pub const APIC_ID_LIMIT: u32 = 255;

/// Whether device interrupts can reach every root vCPU in `apic_ids`.
fn reachable(apic_ids: &[u32]) -> (r: bool)
    ensures
        r == spec::reachable(apic_ids@),
{
    let mut i = 0;
    while i < apic_ids.len()
        invariant
            i <= apic_ids.len(),
            forall|j: int| 0 <= j < i ==> apic_ids@[j] < APIC_ID_LIMIT,
        decreases apic_ids.len() - i,
    {
        if apic_ids[i] >= APIC_ID_LIMIT {
            return false;
        }
        i += 1;
    }
    true
}

/// The end of the physical memory that the RSDT's 32-bit addresses reach.
const LIMIT: u64 = 0x1_0000_0000;

/// Why hv can't build the root's view, which leaves it running no root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refusal(pub Error);

/// The reason that hv logs, within `hv_boot::linux::NoRoot`'s line, which the bare-metal probe's
/// predictions must match. Verus has no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the root's ACPI view: {:?}", self.0)
    }
}

} // verus!
