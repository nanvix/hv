// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root partition's ACPI view: root-owned copies of the firmware tables that hv changes before
//! the root reads them, in memory that hv reserves for the root.
//!
//! hv reads the firmware's tables through [`AcpiMemory`], and validates every table that an
//! address in a table leads to before the root's view lists it. The root doesn't see the DMAR,
//! because hv owns the IOMMU: its RSDT and XSDT list every other table that the firmware's list,
//! with the root's MADT in place of the firmware's.
pub mod madt;
#[cfg(verus_keep_ghost)]
mod proofs;
pub mod rsdp;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u32, read_u64, starts_with};
use crate::rsdp::Rsdp;
#[cfg(verus_only)]
use crate::sdt::spec::table_at;
use crate::sdt::{HEADER_LEN, checksum};
#[cfg(verus_only)]
use crate::write::proofs::{lemma_append, lemma_finished};
#[cfg(verus_only)]
use crate::write::spec::same_outside;
use crate::write::{copy, finish, write_u32, write_u64};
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

/// The table at `address`, if one ACPI region holds all of it and it sums to zero.
pub fn table<M: AcpiMemory>(mem: &M, address: u64) -> (r: Result<&[u8], Error>)
    ensures
        match r {
            Ok(t) => spec::table(mem, address) == Some(t@),
            Err(_) => spec::table(mem, address) is None,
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

/// Copies the root table at `root`, the XSDT if `wide` and the RSDT otherwise, to `out[off..]`, and
/// returns the copy's length. The copy lists the tables that the firmware's lists, apart from the
/// ones that the root doesn't see, with `madt` in place of the MADT. Fails if the root table or a
/// table that it lists isn't valid, or if `out[off..]` is shorter than the root table.
pub fn copy_root<M: AcpiMemory>(
    mem: &M,
    root: u64,
    wide: bool,
    madt: u64,
    out: &mut [u8],
    off: usize,
) -> (r: Result<usize, Error>)
    requires
        !wide ==> madt <= u32::MAX,
    ensures
        r is Ok <==> (spec::root_table(mem, root, wide) matches Some(t) && off + t.len() <= old(
            out,
        ).len() && spec::all_valid(mem, spec::listed(t, HEADER_LEN as int, wide))),
        r matches Ok(n) ==> spec::root_table(mem, root, wide) matches Some(t) && spec::is_root_copy(
            mem,
            madt,
            t,
            wide,
            final(out)@.subrange(off as int, off + n),
        ) && spec::lists(mem, madt, t, wide, final(out)@.subrange(off as int, off + n)),
        r matches Ok(n) ==> same_outside(old(out)@, final(out)@, off as int, off + n),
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
    if off > out.len() || out.len() - off < t.len() {
        return Err(Error::Space);
    }
    let width: usize = if wide {
        8
    } else {
        4
    };
    copy(out, off, &t[..HEADER_LEN]);
    let mut pos = HEADER_LEN;
    let mut end = off + HEADER_LEN;
    while t.len() - pos >= width
        invariant
            spec::root_table(mem, root, wide) == Some(t@),
            HEADER_LEN <= pos <= t.len() <= u32::MAX,
            off + HEADER_LEN <= end <= off + pos,
            off + t.len() <= out.len(),
            width == spec::width(wide),
            !wide ==> madt <= u32::MAX,
            spec::all_valid(mem, spec::listed(t@, HEADER_LEN as int, wide)) == spec::all_valid(
                mem,
                spec::listed(t@, pos as int, wide),
            ),
            same_outside(old(out)@, out@, off as int, end as int),
            out@.subrange(off as int, off + HEADER_LEN) == t@.subrange(0, HEADER_LEN as int),
            out@.subrange(off + HEADER_LEN, end as int) + spec::kept(
                mem,
                madt,
                t@,
                pos as int,
                wide,
            ) == spec::kept(mem, madt, t@, HEADER_LEN as int, wide),
        decreases t.len() - pos,
    {
        let address = if wide {
            read_u64(t, pos)
        } else {
            read_u32(t, pos) as u64
        };
        proof { proofs::lemma_listed(mem, t@, pos as int, wide) }
        let listed = table(mem, address)?;
        if !starts_with(listed, 0, &crate::dmar::SIGNATURE) {
            let ghost before = out@;
            let ghost entry;
            if starts_with(listed, 0, &crate::madt::SIGNATURE) {
                if wide {
                    write_u64(out, end, madt);
                } else {
                    write_u32(out, end, madt as u32);
                }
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
                    spec::kept(mem, madt, t@, pos + width, wide),
                    spec::kept(mem, madt, t@, HEADER_LEN as int, wide),
                )
            }
            end += width;
        }
        pos += width;
    }
    let ghost copied = out@;
    finish(out, off, end);
    proof {
        let entries = copied.subrange(off + HEADER_LEN, end as int);
        assert(entries + spec::kept(mem, madt, t@, pos as int, wide) =~= entries);
        lemma_finished(copied, out@, t@, off as int, end as int, HEADER_LEN as int);
        proofs::lemma_root_entries(mem, madt, t@, wide, out@.subrange(off as int, end as int));
    }
    Ok(end - off)
}

/// The first table with `signature` that the RSDP's root table lists: the XSDT if the RSDP gives
/// one, as OSPM does, and the RSDT otherwise. Fails if the root table or a table before the one
/// with `signature` isn't valid, or if no table has `signature`.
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
    let width: usize = if wide {
        8
    } else {
        4
    };
    let mut pos = HEADER_LEN;
    while t.len() - pos >= width
        invariant
            spec::primary(*rsdp) == Some((root, wide)),
            spec::root_table(mem, root, wide) == Some(t@),
            HEADER_LEN <= pos <= t.len(),
            width == spec::width(wide),
            spec::found(mem, *rsdp, signature@) == spec::find_in(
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

} // verus!
