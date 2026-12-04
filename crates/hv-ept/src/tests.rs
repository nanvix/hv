// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the tests of the root's tables and the children's address spaces share: what they read of
//! a page's attributes in either nested format, and a way to run each test on a format.

use hv_paging::ept::{self, Ept};
use hv_paging::hv::PAT;
use hv_paging::nested::Nested;
use hv_paging::npt::{self, Npt};

/// What the tests read of a page's attributes in a nested format, beyond its rights and mark.
pub(crate) trait Observe: Nested {
    /// The format can make a page's memory type override the guest's PAT (`Nested::overrides_pat`).
    const OVERRIDES_PAT: bool;

    /// The code of the memory type of a page with `attrs` (`MemType::code`), and whether the
    /// guest's PAT combines with it.
    fn memtype(attrs: Self::Attrs) -> (u8, bool);
}

impl Observe for Ept {
    const OVERRIDES_PAT: bool = true;

    fn memtype(attrs: ept::Attrs) -> (u8, bool) {
        (attrs.memtype, !attrs.ipat)
    }
}

/// An NPT page's type is the one in the entry of hv's PAT that the page selects.
impl Observe for Npt {
    const OVERRIDES_PAT: bool = false;

    fn memtype(attrs: npt::Attrs) -> (u8, bool) {
        (((PAT >> (8 * attrs.pat)) & 0xff) as u8, true)
    }
}

/// Defines, for each named test function, which is generic over the nested format, a test of the
/// same name that runs it on `$format`.
macro_rules! instances {
    ($format:ty; $($name:ident),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                super::$name::<$format>();
            }
        )*
    };
}

pub(crate) use instances;
