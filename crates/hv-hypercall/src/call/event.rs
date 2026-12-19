// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The destination-based interrupt input page, shared by setup delivery and the finalized scan.

use hv_abi_verus::event::{interrupt_control, interrupt_type};
#[cfg(verus_only)]
use hv_spec::abi::decode::event::virtual_interrupt;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::input_valid;
use vstd::prelude::*;

use crate::page::{Page, read_u32, read_u64};

#[cfg(verus_keep_ghost)]
mod spec;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Fixed,
    LowestPriority,
    Nmi,
    Lint0,
    Lint1,
}

#[derive(Clone, Copy)]
pub struct Request {
    pub kind: Kind,
    pub dest: u64,
    pub logical: bool,
    pub vector: u32,
    pub level: bool,
}

impl Request {
    /// Read the whole type, destination and vector before applying the delivery rules. The
    /// last four bytes are the VTL and three reserved bytes; all four must be zero.
    pub fn from_page(input: &Page) -> (r: Option<(u64, Self)>)
        ensures
            match r {
                Some((p, q)) => virtual_interrupt(input@) == Some((p as nat, q@)),
                None => virtual_interrupt(input@) is None,
            },
    {
        let c = read_u64(input, 8);
        if c & interrupt_control::RESERVED != 0 || read_u32(input, 28) != 0 {
            return None;
        }
        let t = (c & interrupt_control::TYPE) as u32;
        let kind = if t == interrupt_type::FIXED.0 {
            Kind::Fixed
        } else if t == interrupt_type::LOWEST_PRIORITY.0 {
            Kind::LowestPriority
        } else if t == interrupt_type::NMI.0 {
            Kind::Nmi
        } else if t == interrupt_type::LOCAL_INT0.0 {
            Kind::Lint0
        } else if t == interrupt_type::LOCAL_INT1.0 {
            Kind::Lint1
        } else {
            return None;
        };
        Some(
            (
                read_u64(input, 0),
                Request {
                    kind,
                    dest: read_u64(input, 16),
                    logical: c & interrupt_control::LOGICAL_DESTINATION != 0,
                    vector: read_u32(input, 24),
                    level: c & interrupt_control::LEVEL_TRIGGERED != 0,
                },
            ),
        )
    }

    pub fn valid(self) -> (ok: bool)
        ensures
            ok == input_valid(self@.kind, self.logical, self.vector as nat),
    {
        match self.kind {
            Kind::Fixed | Kind::LowestPriority => self.vector >= 16 && self.vector <= 255,
            Kind::Nmi => true,
            Kind::Lint0 | Kind::Lint1 => !self.logical,
        }
    }
}

} // verus!
