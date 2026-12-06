// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The physical ranges that the root's e820 map must reserve, beyond what the memory map already
//! keeps from it: every RMRR, because the root no longer sees the DMAR that reports them; every
//! IVMD's range, rounded out to whole pages, since devices may use every page that it touches and
//! the root won't see the IVRS either once hv drives AMD's IOMMUs; and the pages of the root's ACPI
//! view.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use super::RootView;
use crate::Error;
use crate::bytes::{read_u16, read_u64};
use crate::dmar::{FIXED_LEN, RMRR, RemappingKind, SIGNATURE};
use crate::ivrs::{self, BlockKind, IVMD_ALL, IVMD_RANGE, IVMD_SELECT};
#[cfg(verus_only)]
use crate::sdt::spec::table_at;
use crate::{entries, sdt};
use vstd::prelude::*;

verus! {

/// The size of a page, which every range is aligned to.
pub const PAGE: u64 = 0x1000;

/// The highest end that a range can have: the start of the address space's last page, since a
/// range that runs into that page would end at 2^64 once rounded out to whole pages.
pub const MAX_END: u64 = 0xffff_ffff_ffff_f000;

/// What a reserved range holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReservedKind {
    /// Memory that devices keep using for DMA, reported by an RMRR.
    Rmrr,
    /// Memory that an IVMD reports, which devices may use for DMA.
    Ivmd,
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
/// every RMRR of the DMAR at the start of `dmar`, if hv found a DMAR, in table order; the range of
/// every IVMD of the IVRS at the start of `ivrs` that reports any memory, if hv found an IVRS,
/// rounded out to whole pages, in table order; then the pages of the root's ACPI view. Fails if
/// the DMAR or the IVRS is malformed, if an RMRR isn't page-aligned, if an IVMD's range ends past
/// `MAX_END`, or if `out` is too short.
pub fn reserved(
    dmar: Option<&[u8]>,
    ivrs: Option<&[u8]>,
    view: &RootView,
    out: &mut [Reserved],
) -> (r: Result<usize, Error>)
    ensures
        r matches Ok(n) ==> {
            &&& n <= final(out)@.len()
            &&& final(out)@.subrange(0, n as int) == spec::reserved(
                match dmar {
                    Some(bytes) => table_at(bytes@),
                    None => None,
                },
                match ivrs {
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
    let ghost rmrrs = out@.subrange(0, n as int);
    if let Some(bytes) = ivrs {
        let t = sdt::validate(bytes, ivrs::SIGNATURE, ivrs::FIXED_LEN)?;
        if !entries::validate::<BlockKind>(t, ivrs::FIXED_LEN, t.len()) {
            return Err(Error::Entry);
        }
        let mut pos = ivrs::FIXED_LEN;
        while pos < t.len()
            invariant
                ivrs::FIXED_LEN <= pos <= t.len(),
                n <= out.len(),
                entries::spec::entries_valid::<BlockKind>(t@, pos as int, t@.len() as int),
                out@.subrange(0, n as int) + spec::ivmds(t@, pos as int, t@.len() as int) == rmrrs
                    + spec::ivmds(t@, ivrs::FIXED_LEN as int, t@.len() as int),
                forall|i: int| 0 <= i < n ==> spec::pages(#[trigger] out@[i]),
            decreases t.len() - pos,
        {
            let len = read_u16(t, pos + 2) as usize;
            let kind = t[pos];
            if kind == IVMD_ALL || kind == IVMD_SELECT || kind == IVMD_RANGE {
                let (start, length) = (read_u64(t, pos + 16), read_u64(t, pos + 24));
                if length != 0 {
                    if start > MAX_END || length > MAX_END - start {
                        return Err(Error::Range);
                    }
                    if n == out.len() {
                        return Err(Error::Space);
                    }
                    let end = start + length;
                    let ghost before = out@;
                    out[n] = Reserved {
                        start: start - start % PAGE,
                        end: end + (PAGE - end % PAGE) % PAGE,
                        kind: ReservedKind::Ivmd,
                    };
                    proof {
                        assert(out@.subrange(0, n + 1) =~= before.subrange(0, n as int).push(
                            out@[n as int],
                        ));
                        assert(spec::ivmds(t@, pos as int, t@.len() as int) =~= seq![out@[n as int]]
                            + spec::ivmds(t@, pos + len, t@.len() as int));
                        assert((before.subrange(0, n as int).push(out@[n as int])) + spec::ivmds(
                            t@,
                            pos + len,
                            t@.len() as int,
                        ) =~= before.subrange(0, n as int) + (seq![out@[n as int]] + spec::ivmds(
                            t@,
                            pos + len,
                            t@.len() as int,
                        )));
                    }
                    n += 1;
                }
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
