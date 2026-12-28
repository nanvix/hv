// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The control registers CR0, CR2, CR3, and CR4 (SDM Vol. 3A §2.5). Their wrappers are in
//! [`crate::hardware`], with every other privileged instruction's and the model of what each one
//! does. Only the files that docs/TRUSTED.md lists may use `write_cr2` ("Restricted names"), so
//! this module doesn't re-export it.

pub use crate::hardware::{
    read_cr0, read_cr2, read_cr3, read_cr4, write_cr0, write_cr3, write_cr4,
};
