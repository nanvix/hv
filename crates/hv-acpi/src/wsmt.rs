// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Windows SMM Security Mitigations Table (Microsoft's specification of the WSMT, version 1.0),
//! in which the firmware says what its SMI handlers do for the software that calls them. They run
//! above hv, with all of memory in reach, and the root calls them through the SMI command port: one
//! that takes an address from the root, and doesn't check it, reads or writes hv's memory for the
//! root. So hv starts only where the firmware makes all of the table's promises
//! (docs/threat-model.md). They're its word: hv can't check whether it keeps them. Nor do they cover
//! the SMIs that hardware raises, or what a handler writes outside memory, such as an MSR.
//!
//! Some machines' firmware lists two, such as the chipset vendor's and the machine vendor's. Each
//! may speak for other handlers, so hv takes only what both promise.
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use core::fmt;

use crate::Error;
use crate::bytes::{read_u32, read_u64, starts_with};
#[cfg(verus_only)]
use crate::root_view::spec::listed;
use crate::root_view::{self, AcpiMemory};
use crate::rsdp::Rsdp;
use crate::sdt;
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"WSMT";

pub const LEN: usize = 40;

/// `Protection Flags` bit 0: the handlers check that their callers' buffers lie in "the expected
/// fixed memory regions". hv takes these, as EDK2's check does, for what the firmware set aside
/// before it started hvloader, so no memory of hv's is among them.
pub const FIXED_COMM_BUFFERS: u32 = 1 << 0;

/// Bit 1: they check the pointers in those buffers likewise.
pub const COMM_BUFFER_NESTED_PTR_PROTECTION: u32 = 1 << 1;

/// Bit 2: once an OS runs, no software can move the IOMMUs, the interrupt controllers, PCI's
/// configuration space, or a register that ACPI's fixed tables name, such as PM1's, nor change
/// where RAM is, and an address of RAM, or of one of these, reaches it even if a device's BAR has
/// it, too.
pub const SYSTEM_RESOURCE_PROTECTION: u32 = 1 << 2;

/// The flags that hv needs, which are all that the table has.
pub const NEEDED: u32 = FIXED_COMM_BUFFERS | COMM_BUFFER_NESTED_PTR_PROTECTION
    | SYSTEM_RESOURCE_PROTECTION;

/// What the firmware promises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wsmt {
    /// `Protection Flags`.
    pub flags: u32,
}

impl Wsmt {
    pub fn parse(bytes: &[u8]) -> (r: Result<Wsmt, Error>)
        ensures
            r is Ok <==> sdt::spec::has_table(bytes@, SIGNATURE@, LEN as int),
            r matches Ok(w) ==> sdt::spec::table_at(bytes@) matches Some(t) && w == spec::spec_wsmt(
                t,
            ),
    {
        let t = sdt::validate(bytes, SIGNATURE, LEN)?;
        Ok(Wsmt { flags: read_u32(t, 36) })
    }
}

/// What the WSMTs that the RSDP's root table lists promise together: the flags that each one has,
/// or `None` if it lists none. Fails if a table that the root table lists isn't valid, or if a WSMT
/// is too short.
pub fn promises<M: AcpiMemory>(mem: &M, rsdp: &Rsdp) -> (r: Result<Option<Wsmt>, Error>)
    ensures
        r matches Ok(w) ==> w == spec::promises(mem, *rsdp),
{
    let (t, wide) = root_view::primary(mem, rsdp)?;
    let width: usize = if wide {
        8
    } else {
        4
    };
    let mut all: Option<Wsmt> = None;
    let mut pos = sdt::HEADER_LEN;
    while t.len() - pos >= width
        invariant
            sdt::HEADER_LEN <= pos <= t.len(),
            width == root_view::spec::width(wide),
            spec::promises(mem, *rsdp) == spec::both(
                all,
                spec::together(mem, listed(t@, pos as int, wide)),
            ),
        decreases t.len() - pos,
    {
        let address = if wide {
            read_u64(t, pos)
        } else {
            read_u32(t, pos) as u64
        };
        let table = root_view::table(mem, address)?;
        let one = if starts_with(table, 0, &SIGNATURE) {
            Some(Wsmt::parse(table)?)
        } else {
            None
        };
        proof {
            let rest = listed(t@, pos + width, wide);
            assert(listed(t@, pos as int, wide).drop_first() =~= rest);
            proofs::lemma_both(all, one, spec::together(mem, rest));
        }
        let both = match (all, one) {
            (Some(all), Some(one)) => Some(Wsmt { flags: all.flags & one.flags }),
            (Some(all), None) => Some(all),
            (None, one) => one,
        };
        all = both;
        pos += width;
    }
    Ok(all)
}

/// Why hv refuses to start: the firmware lists no WSMT (`None`), or the flags of its WSMT, or those
/// that both have if it lists two, lack one that hv needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refusal(pub Option<u32>);

/// A refusal as hv's log says it, after `hv: error: `: "hv refuses to start: ", then why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused(pub Refusal);

/// Checks that the firmware vouches for its SMI handlers (`proofs::lemma_vouched`), given what
/// `promises` says, `wsmt`: it lists a WSMT, and each one has every flag that hv needs.
pub fn check(wsmt: Option<Wsmt>) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> (wsmt matches Some(w) && w.flags & NEEDED == NEEDED),
{
    match wsmt {
        Some(w) if w.flags & NEEDED == NEEDED => Ok(()),
        Some(w) => Err(Refusal(Some(w.flags))),
        None => Err(Refusal(None)),
    }
}

/// Says what the firmware doesn't promise, naming each flag that's missing, for hv's log. Verus has
/// no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the firmware doesn't vouch for its SMI handlers: ")?;
        let Some(flags) = self.0 else {
            return f.write_str("it lists no WSMT");
        };
        write!(f, "its WSMT's flags, {flags:#x}, lack")?;
        let names = [
            (FIXED_COMM_BUFFERS, "FIXED_COMM_BUFFERS"),
            (COMM_BUFFER_NESTED_PTR_PROTECTION, "COMM_BUFFER_NESTED_PTR_PROTECTION"),
            (SYSTEM_RESOURCE_PROTECTION, "SYSTEM_RESOURCE_PROTECTION"),
        ];
        let missing = names.iter().filter(|(flag, _)| flags & flag == 0);
        for (i, (_, name)) in missing.enumerate() {
            write!(f, "{} {name}", if i == 0 { "" } else { "," })?;
        }
        Ok(())
    }
}

/// Says that hv refuses to start, and why, as hv's log does, and as the bare-metal probe's
/// predictions must. Verus skips this, as it does `Refusal`'s.
#[verifier::external]
impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "hv refuses to start: {}", self.0)
    }
}

} // verus!
