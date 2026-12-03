// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Seals [`super::Bus`], whose implementations the trusted wrappers of [`super::Regs`] rely on.

use vstd::prelude::*;

verus! {

/// Keeps the implementations of [`super::Bus`] in this crate.
pub trait Sealed {

}

} // verus!
