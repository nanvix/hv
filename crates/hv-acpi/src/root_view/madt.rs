// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's copy of the MADT, which lists only the processors that are root vCPUs.
//!
//! hv starts every SMT sibling once and then parks it, and only one thread per core becomes a root
//! vCPU unless SMT is enabled. The root must not see the parked threads, so its copy of the MADT
//! drops the local APIC and local x2APIC structures of every processor whose APIC ID isn't a root
//! vCPU's, and keeps every other structure.
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::read_u32;
use crate::entries;
#[cfg(verus_only)]
use crate::madt::spec::{entry, min_len};
use crate::madt::{FIXED_LEN, MadtKind, SIGNATURE};
use crate::sdt;
#[cfg(verus_only)]
use crate::write::proofs::{lemma_append, lemma_finished};
#[cfg(verus_only)]
use crate::write::spec::same_outside;
use crate::write::{copy, finish};
use vstd::prelude::*;

verus! {

/// Whether `ids` holds `id`.
fn holds(ids: &[u32], id: u32) -> (r: bool)
    ensures
        r == ids@.contains(id),
{
    let mut i = 0;
    while i < ids.len()
        invariant
            i <= ids.len(),
            forall|j: int| 0 <= j < i ==> ids@[j] != id,
        decreases ids.len() - i,
    {
        if ids[i] == id {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the root's copy keeps the structure at `t[pos]`.
fn visible(t: &[u8], pos: usize, apic_ids: &[u32]) -> (r: bool)
    requires
        pos + 2 <= t.len(),
        pos + min_len(t@[pos as int]) <= t.len(),
    ensures
        r == spec::visible(entry(t@, pos as int), apic_ids@),
{
    match t[pos] {
        0 => holds(apic_ids, t[pos + 3] as u32),
        9 => holds(apic_ids, read_u32(t, pos + 4)),
        _ => true,
    }
}

/// Copies the MADT at the start of `bytes` to `out[off..]`, without the local APIC and local x2APIC
/// structures of the processors whose APIC IDs `apic_ids` doesn't list, and returns the copy's
/// length. Leaves `out` unchanged if the table is malformed or `out[off..]` is shorter than it.
pub fn copy_madt(bytes: &[u8], apic_ids: &[u32], out: &mut [u8], off: usize) -> (r: Result<
    usize,
    Error,
>)
    ensures
        r is Ok <==> (spec::madt_at(bytes@) matches Some(t) && off + t.len() <= old(out).len()),
        r matches Ok(n) ==> spec::madt_at(bytes@) matches Some(t) && spec::is_copy(
            t,
            apic_ids@,
            final(out)@.subrange(off as int, off + n),
        ) && spec::filtered(t, apic_ids@, final(out)@.subrange(off as int, off + n)),
        r matches Ok(n) ==> off + n <= old(out).len() && same_outside(
            old(out)@,
            final(out)@,
            off as int,
            off + n,
        ),
        r is Err ==> final(out)@ == old(out)@,
{
    let t = sdt::validate(bytes, SIGNATURE, FIXED_LEN)?;
    if !entries::validate::<MadtKind>(t, FIXED_LEN, t.len()) {
        return Err(Error::Entry);
    }
    if off > out.len() || out.len() - off < t.len() {
        return Err(Error::Space);
    }
    copy(out, off, &t[..FIXED_LEN]);
    let mut pos = FIXED_LEN;
    let mut end = off + FIXED_LEN;
    while pos < t.len()
        invariant
            FIXED_LEN <= pos <= t.len(),
            off + FIXED_LEN <= end <= off + pos,
            off + t.len() <= out.len(),
            entries::spec::entries_valid::<MadtKind>(t@, pos as int, t@.len() as int),
            same_outside(old(out)@, out@, off as int, end as int),
            out@.subrange(off as int, off + FIXED_LEN) == t@.subrange(0, FIXED_LEN as int),
            out@.subrange(off + FIXED_LEN, end as int) + spec::visible_bytes(
                t@,
                pos as int,
                t@.len() as int,
                apic_ids@,
            ) == spec::visible_bytes(t@, FIXED_LEN as int, t@.len() as int, apic_ids@),
        decreases t.len() - pos,
    {
        let len = t[pos + 1] as usize;
        if visible(t, pos, apic_ids) {
            let ghost before = out@;
            copy(out, end, &t[pos..pos + len]);
            proof {
                lemma_append(
                    before,
                    out@,
                    off as int,
                    off + FIXED_LEN,
                    end as int,
                    t@.subrange(pos as int, pos + len),
                    spec::visible_bytes(t@, pos + len, t@.len() as int, apic_ids@),
                    spec::visible_bytes(t@, FIXED_LEN as int, t@.len() as int, apic_ids@),
                )
            }
            end += len;
        }
        pos += len;
    }
    let ghost copied = out@;
    finish(out, off, end);
    proof {
        let structures = copied.subrange(off + FIXED_LEN, end as int);
        assert(structures + spec::visible_bytes(t@, t@.len() as int, t@.len() as int, apic_ids@)
            =~= structures);
        lemma_finished(copied, out@, t@, off as int, end as int, FIXED_LEN as int);
        proofs::lemma_filtered(t@, apic_ids@, out@.subrange(off as int, end as int));
    }
    Ok(end - off)
}

} // verus!
