// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events that hv reads from an AMD IOMMU's event log, as hv-hwspec's `amdvi::event` has them.

use hv_hwspec::amdvi::event::{AmdViAccess, AmdViEvent};
use vstd::prelude::*;

use super::{Access, Event};

verus! {

impl View for Access {
    type V = AmdViAccess;

    open spec fn view(&self) -> AmdViAccess {
        match *self {
            Access::Translation => AmdViAccess::Translation,
            Access::Interrupt => AmdViAccess::Interrupt,
            Access::Memory(write) => AmdViAccess::Memory(write),
        }
    }
}

impl View for Event {
    type V = AmdViEvent;

    open spec fn view(&self) -> AmdViEvent {
        match *self {
            Event::IllegalDte { device, addr, access, reserved } => AmdViEvent::IllegalDte {
                device,
                addr,
                access: access@,
                reserved,
            },
            Event::PageFault {
                device,
                addr,
                access,
                present,
                permission,
                reserved,
            } => AmdViEvent::PageFault {
                device,
                addr,
                access: access@,
                present,
                permission,
                reserved,
            },
            Event::DevTabError { device, addr, access, kind } => AmdViEvent::DevTabError {
                device,
                addr,
                access: access@,
                kind,
            },
            Event::PageTabError { device, addr, access, kind } => AmdViEvent::PageTabError {
                device,
                addr,
                access: access@,
                kind,
            },
            Event::InvalidRequest {
                device,
                addr,
                translation,
                kind,
            } => AmdViEvent::InvalidRequest { device, addr, translation, kind },
            Event::Other { code, lo, hi } => AmdViEvent::Other { code, lo, hi },
        }
    }
}

} // verus!
