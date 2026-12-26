// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The command protocol of a remapping unit (§11.4.4): hv issues one command at a time, and
//! waits for the unit to complete it for a bounded number of status reads.

use crate::regs::{Bus, Regs, SRTP, TE};
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::regs::spec::*;
#[cfg(test)]
mod tests;

verus! {

/// How many times hv reads a status register before it gives up on a unit.
pub const POLLS: u32 = 1_000_000;

/// The unit didn't complete a command within [`POLLS`] status reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timeout;

/// Points the unit at the root table at `rta`, below 2^HAW: hv writes RTADDR_REG, issues "set
/// root table pointer", and waits until the unit has latched it. Translation stays as it was, so
/// a unit that firmware left translating switches from firmware's tables to hv's.
pub fn set_root_table<B: Bus>(regs: &mut Regs<B>, rta: u64) -> (r: Result<(), Timeout>)
    requires
        rta & 0xfff == 0,
        rta >> old(regs).hw().haw == 0,
        idle(old(regs).hw()),
    ensures
        final(regs).hw().te == old(regs).hw().te,
        kept(old(regs).hw(), final(regs).hw()),
        r is Ok ==> idle(final(regs).hw()) && final(regs).hw().rta == rta,
{
    regs.set_rtaddr(rta);
    regs.set_root_table_pointer();
    let mut polls = 0;
    while polls < POLLS
        invariant
            regs.hw().rtaddr == rta,
            regs.hw().te == old(regs).hw().te,
            regs.hw().te == regs.hw().tes,
            regs.hw().qie == regs.hw().qies,
            regs.hw().ire == regs.hw().ires,
            regs.hw().epm == regs.hw().prs,
            kept(old(regs).hw(), regs.hw()),
            regs.hw().srtp == !regs.hw().rtps,
            !regs.hw().srtp ==> regs.hw().rta == rta,
        decreases POLLS - polls,
    {
        if regs.status() & SRTP != 0 {
            return Ok(());
        }
        polls += 1;
    }
    Err(Timeout)
}

/// Turns DMA remapping on, unless it's on already, and waits until it is.
pub fn enable_translation<B: Bus>(regs: &mut Regs<B>) -> (r: Result<(), Timeout>)
    requires
        idle(old(regs).hw()),
    ensures
        final(regs).hw().rta == old(regs).hw().rta,
        !final(regs).hw().srtp,
        kept(old(regs).hw(), final(regs).hw()),
        r is Ok ==> idle(final(regs).hw()) && final(regs).hw().tes,
{
    if regs.status() & TE != 0 {
        return Ok(());
    }
    regs.set_te();
    let mut polls = 0;
    while polls < POLLS
        invariant
            regs.hw().te,
            !regs.hw().srtp,
            regs.hw().qie == regs.hw().qies,
            regs.hw().ire == regs.hw().ires,
            regs.hw().epm == regs.hw().prs,
            kept(old(regs).hw(), regs.hw()),
            regs.hw().rta == old(regs).hw().rta,
        decreases POLLS - polls,
    {
        if regs.status() & TE != 0 {
            return Ok(());
        }
        polls += 1;
    }
    Err(Timeout)
}

} // verus!
