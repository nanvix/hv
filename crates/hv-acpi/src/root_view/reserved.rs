// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The physical ranges that the root's e820 map must reserve, beyond what the memory map already
//! keeps from it: every RMRR, because the root no longer sees the DMAR that reports them, and the
//! pages of the root's ACPI view.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use super::RootView;
use crate::Error;
use crate::bytes::{read_u16, read_u64};
use crate::dmar::{FIXED_LEN, RMRR, RemappingKind, SIGNATURE};
#[cfg(verus_only)]
use crate::sdt::spec::table_at;
use crate::{entries, sdt};
use vstd::prelude::*;

verus! {

/// The size of a page, which every range is aligned to.
pub const PAGE: u64 = 0x1000;

/// What a reserved range holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReservedKind {
    /// Memory that devices keep using for DMA, reported by an RMRR.
    Rmrr,
    /// The root's ACPI view.
    Tables,
}

/// A physical range `[start, end)` that the root's e820 map must reserve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reserved {
    pub start: u64,
    pub end: u64,
    pub kind: ReservedKind,
}

/// Writes to `out` what the root's e820 map must reserve, and returns how many ranges that is:
/// every RMRR of the DMAR at the start of `dmar`, if hv found a DMAR, in table order, then the
/// pages of the root's ACPI view. Fails if the DMAR is malformed, if an RMRR isn't page-aligned,
/// or if `out` is too short.
pub fn reserved(dmar: Option<&[u8]>, view: &RootView, out: &mut [Reserved]) -> (r: Result<
    usize,
    Error,
>)
    ensures
        r matches Ok(n) ==> {
            &&& n <= final(out)@.len()
            &&& final(out)@.subrange(0, n as int) == spec::reserved(
                match dmar {
                    Some(bytes) => table_at(bytes@),
                    None => None,
                },
                *view,
            )
            &&& forall|i: int| 0 <= i < n ==> spec::pages(#[trigger] final(out)@[i])
        },
{
    let mut n = 0;
    if let Some(bytes) = dmar {
        let t = sdt::validate(bytes, SIGNATURE, FIXED_LEN)?;
        if !entries::validate::<RemappingKind>(t, FIXED_LEN, t.len()) {
            return Err(Error::Entry);
        }
        let mut pos = FIXED_LEN;
        while pos < t.len()
            invariant
                FIXED_LEN <= pos <= t.len(),
                n <= out.len(),
                entries::spec::entries_valid::<RemappingKind>(t@, pos as int, t@.len() as int),
                out@.subrange(0, n as int) + spec::rmrrs(t@, pos as int, t@.len() as int)
                    == spec::rmrrs(t@, FIXED_LEN as int, t@.len() as int),
                forall|i: int| 0 <= i < n ==> spec::pages(#[trigger] out@[i]),
            decreases t.len() - pos,
        {
            let len = read_u16(t, pos + 2) as usize;
            if read_u16(t, pos) == RMRR {
                let (base, limit) = (read_u64(t, pos + 8), read_u64(t, pos + 16));
                if base % PAGE != 0 || limit % PAGE != PAGE - 1 || limit < base || limit
                    == u64::MAX {
                    return Err(Error::Alignment);
                }
                if n == out.len() {
                    return Err(Error::Space);
                }
                let ghost before = out@;
                out[n] = Reserved { start: base, end: limit + 1, kind: ReservedKind::Rmrr };
                proof {
                    assert(out@.subrange(0, n + 1) =~= before.subrange(0, n as int).push(
                        out@[n as int],
                    ));
                    assert(spec::rmrrs(t@, pos as int, t@.len() as int) =~= seq![out@[n as int]]
                        + spec::rmrrs(t@, pos + len, t@.len() as int));
                    assert((before.subrange(0, n as int).push(out@[n as int])) + spec::rmrrs(
                        t@,
                        pos + len,
                        t@.len() as int,
                    ) =~= before.subrange(0, n as int) + (seq![out@[n as int]] + spec::rmrrs(
                        t@,
                        pos + len,
                        t@.len() as int,
                    )));
                }
                n += 1;
            }
            pos += len;
        }
        assert(out@.subrange(0, n as int) + seq![] =~= out@.subrange(0, n as int));
    }
    let end = (view.rsdp as u128) + (view.len as u128);
    if view.len == 0 || end + (PAGE as u128) > u64::MAX as u128 {
        return Err(Error::Space);
    }
    if n == out.len() {
        return Err(Error::Space);
    }
    let end = end as u64;
    let ghost before = out@;
    out[n] = Reserved {
        start: view.rsdp - view.rsdp % PAGE,
        end: end + (PAGE - end % PAGE) % PAGE,
        kind: ReservedKind::Tables,
    };
    proof {
        assert(out@.subrange(0, n + 1) =~= before.subrange(0, n as int).push(out@[n as int]));
    }
    Ok(n + 1)
}

} // verus!
