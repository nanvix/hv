// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::event::interrupt_type;
use hv_spec::abi::decode::event::interrupt_kind;
use hv_spec::hypercall::InterruptRequest;
use vstd::prelude::*;

use super::{Kind, Request};

verus! {

impl View for Request {
    type V = InterruptRequest;

    open spec fn view(&self) -> InterruptRequest {
        let t = match self.kind {
            Kind::Fixed => interrupt_type::FIXED,
            Kind::LowestPriority => interrupt_type::LOWEST_PRIORITY,
            Kind::Nmi => interrupt_type::NMI,
            Kind::Lint0 => interrupt_type::LOCAL_INT0,
            Kind::Lint1 => interrupt_type::LOCAL_INT1,
        };
        InterruptRequest {
            kind: interrupt_kind(t.0)->Some_0,
            dest: self.dest,
            logical: self.logical,
            vector: self.vector as nat,
            level: self.level,
        }
    }
}

} // verus!
