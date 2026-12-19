//! hv's ABI: the boot protocol between hvloader and hv ([`boot`]), and the hypercall interface
//! between the root kernel and hv: its discovery leaves ([`discovery`]), its calling convention
//! ([`hypercall`]) and its calls, by class ([`partition`], [`memory`], [`vp`], [`event`],
//! [`policy`], [`diag`]), the VP registers that they name ([`register`]), and each VP's run page
//! ([`run_page`]) with its exit messages ([`message`]). It also has the TLFS's encoding of the
//! hypercalls that hv handles for a child itself ([`tlfs`]), and the identity of the hv-ctl device,
//! through which hv interrupts the root ([`hvctl`]).
//!
//! This crate is plain Rust with no dependencies, because hv, hvloader, `libhv`, and `hvdrv` all
//! share it. `hvdrv` includes its modules with `#[path]` and builds them with the kernel's rustc and
//! edition 2021, so the code stays `no_std`, free of Verus, edition-neutral, and within
//! `rust-version`, and modules name each other through `super::`, never `crate::`. `hv-spec` specifies
//! the ABI's semantics.

#![no_std]
#![forbid(unsafe_code)]

pub mod boot;
pub mod diag;
pub mod discovery;
pub mod event;
pub mod hvctl;
pub mod hypercall;
pub mod memory;
pub mod message;
pub mod partition;
pub mod policy;
pub mod register;
pub mod run_page;
pub mod tlfs;
pub mod vp;
