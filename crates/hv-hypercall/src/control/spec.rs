// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The forms of calls, as hv-spec's decoding states them.

use vstd::prelude::*;

use hv_spec::abi::decode;

use super::Form;

verus! {

impl View for Form {
    type V = decode::Form;

    open spec fn view(&self) -> decode::Form {
        match *self {
            Form::Simple { output } => decode::Form::Simple { output },
            Form::Fast => decode::Form::Fast,
            Form::Rep { max, header, element, output } => decode::Form::Rep {
                max: max as nat,
                header: header as nat,
                element,
                output,
            },
        }
    }
}

/// `f` as hv-spec's form, if any.
pub open spec fn form(f: Option<Form>) -> Option<decode::Form> {
    match f {
        Some(f) => Some(f@),
        None => None,
    }
}

} // verus!
