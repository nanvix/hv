// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers in a VP's register page, whose dirty fields hv's calls see and take
//! (docs/abi.md, "The run page"), and the TSC.

use std::io;
use std::mem;

use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::register::{InterruptState, RegisterName, SegmentRegister};
use libhv::hv_abi::run_page::RegisterPage;

use crate::fail;
use crate::vp::Vp;

/// The host's TSC, which stands still in the fake: a VP's TSC reads as it plus the partition's
/// offset.
pub(crate) const HOST_TSC: u64 = 1 << 40;

/// A field of the register page.
#[derive(Clone, Copy)]
enum Field {
    Gp(usize),
    Rip,
    Rflags,
    Xmm(usize),
    Segment(usize),
}

/// The registers that the register page holds, with their fields.
fn fields() -> impl Iterator<Item = (u32, Field)> {
    let (rax, xmm0, es) = (
        RegisterName::RAX.0,
        RegisterName::XMM0.0,
        RegisterName::ES.0,
    );
    let numbered = |first: u32, count: usize, field: fn(usize) -> Field| {
        (0..count).map(move |index| (first + index as u32, field(index)))
    };
    let pointer = [
        (RegisterName::RIP.0, Field::Rip),
        (RegisterName::RFLAGS.0, Field::Rflags),
    ];
    numbered(rax, 16, Field::Gp)
        .chain(pointer)
        .chain(numbered(xmm0, 6, Field::Xmm))
        .chain(numbered(es, 6, Field::Segment))
}

/// The register page's fields that the VMM only reads, with their registers.
fn read_only(page: &mut RegisterPage) -> [(RegisterName, &mut u64); 8] {
    [
        (RegisterName::CR0, &mut page.cr0),
        (RegisterName::CR3, &mut page.cr3),
        (RegisterName::CR4, &mut page.cr4),
        (RegisterName::CR8, &mut page.cr8),
        (RegisterName::EFER, &mut page.efer),
        (RegisterName::DR7, &mut page.dr7),
        (
            RegisterName::PENDING_INTERRUPTION,
            &mut page.pending_interruption.0,
        ),
        (RegisterName::INTERRUPT_STATE, &mut page.interrupt_state.0),
    ]
}

impl Field {
    /// The field that holds register `name`, if the page holds it.
    fn of(name: u32) -> Option<Self> {
        fields()
            .find(|&(field_name, _)| field_name == name)
            .map(|(_, field)| field)
    }

    fn dirty_bit(self) -> u32 {
        match self {
            Self::Gp(_) => RegisterPage::DIRTY_GENERAL_PURPOSE,
            Self::Rip => RegisterPage::DIRTY_INSTRUCTION_POINTER,
            Self::Rflags => RegisterPage::DIRTY_FLAGS,
            Self::Xmm(_) => RegisterPage::DIRTY_XMM,
            Self::Segment(_) => RegisterPage::DIRTY_SEGMENTS,
        }
    }

    /// The field's value, in the TLFS format of its register.
    fn get(self, page: &RegisterPage) -> u128 {
        match self {
            Self::Gp(index) => page.gp[index].into(),
            Self::Rip => page.rip.into(),
            Self::Rflags => page.rflags.into(),
            Self::Xmm(index) => page.xmm[index],
            Self::Segment(index) => {
                let segment = page.segments[index];
                u128::from(segment.base)
                    | u128::from(segment.limit) << 64
                    | u128::from(segment.selector) << 96
                    | u128::from(segment.attributes) << 112
            }
        }
    }

    fn set(self, page: &mut RegisterPage, value: u128) {
        match self {
            Self::Gp(index) => page.gp[index] = value as u64,
            Self::Rip => page.rip = value as u64,
            Self::Rflags => page.rflags = value as u64,
            Self::Xmm(index) => page.xmm[index] = value,
            Self::Segment(index) => {
                page.segments[index] = SegmentRegister {
                    base: value as u64,
                    limit: (value >> 64) as u32,
                    selector: (value >> 96) as u16,
                    attributes: (value >> 112) as u16,
                }
            }
        }
    }
}

impl Vp {
    /// Register `name`, as the calls that read registers see it: the register page's field while
    /// it's dirty, else hv's copy.
    ///
    /// # Safety
    /// A request on the VP is in progress, and no thread runs it: libhv then references none of
    /// the register page (`Device`).
    pub(crate) unsafe fn read(&self, name: u32) -> u128 {
        // SAFETY: The run page stays allocated, and the caller vouches that nothing else
        // references its register page.
        let page = unsafe { &(*self.run_page.0.as_ptr()).registers };
        match Field::of(name) {
            Some(field) if page.dirty & field.dirty_bit() != 0 => field.get(page),
            _ => self.register(name),
        }
    }

    /// The register page's XMM0 to XMM5, while they're dirty.
    ///
    /// # Safety
    /// As for [`Vp::read`].
    pub(crate) unsafe fn dirty_xmm(&self) -> Option<[u128; 6]> {
        // SAFETY: As for `read`.
        let page = unsafe { &(*self.run_page.0.as_ptr()).registers };
        (page.dirty & RegisterPage::DIRTY_XMM != 0).then_some(page.xmm)
    }

    /// Fails a call that sees or takes the register page's dirty fields, or a run, with
    /// `INVALID_PARAMETER` while the page has a reserved dirty bit, before it changes anything.
    ///
    /// # Safety
    /// As for [`Vp::read`].
    pub(crate) unsafe fn check_dirty(&self, status: &mut u16) -> io::Result<()> {
        // SAFETY: As for `read`.
        let page = unsafe { &(*self.run_page.0.as_ptr()).registers };
        if page.dirty & RegisterPage::DIRTY_RESERVED != 0 {
            let invalid = io::ErrorKind::InvalidInput;
            return fail(status, invalid, Status::INVALID_PARAMETER);
        }
        Ok(())
    }

    /// Takes the register page's dirty fields into hv's copy, and clears their bits, as the calls
    /// that set registers or state, and runs, do first.
    ///
    /// # Safety
    /// As for [`Vp::read`].
    pub(crate) unsafe fn take_dirty(&mut self) {
        // SAFETY: As for `read`.
        let page = unsafe { &mut (*self.run_page.0.as_ptr()).registers };
        let dirty = mem::take(&mut page.dirty);
        for (name, field) in fields() {
            if dirty & field.dirty_bit() != 0 {
                self.set_register(name, field.get(page));
            }
        }
        // A dirty RIP completes the instruction that exited, which ends an STI or MOV SS shadow.
        // A call that names the interrupt state sets it afterwards.
        if dirty & RegisterPage::DIRTY_INSTRUCTION_POINTER != 0 {
            let name = RegisterName::INTERRUPT_STATE.0;
            let shadow = u128::from(InterruptState::INTERRUPT_SHADOW);
            self.set_register(name, self.register(name) & !shadow);
        }
    }

    /// Rewrites the register page from hv's copy, as hv does when a call changes the registers, and
    /// when a run starts.
    ///
    /// # Safety
    /// As for [`Vp::read`].
    pub(crate) unsafe fn write_page(&mut self) {
        // SAFETY: As for `read`.
        let page = unsafe { &mut (*self.run_page.0.as_ptr()).registers };
        for (name, field) in fields() {
            field.set(page, self.register(name));
        }
        for (name, field) in read_only(page) {
            *field = self.register(name.0) as u64;
        }
    }

    /// Takes the register page into hv's copy, as it stands when the VP exits.
    ///
    /// # Safety
    /// As for [`Vp::read`].
    pub(crate) unsafe fn read_page(&mut self) {
        // SAFETY: As for `read`.
        let page = unsafe { &mut (*self.run_page.0.as_ptr()).registers };
        let pending = self.register(RegisterName::PENDING_INTERRUPTION.0);
        for (name, field) in fields() {
            self.set_register(name, field.get(page));
        }
        for (name, field) in read_only(page) {
            self.set_register(name.0, (*field).into());
        }
        // The fake's runs cut no delivery of the PIC's short: a pending interruption that a run
        // leaves in place of hv's is the vLAPIC's.
        if self.register(RegisterName::PENDING_INTERRUPTION.0) != pending {
            self.set_register(RegisterName::PENDING_INTERRUPTION_ORIGIN.0, 0);
        }
    }
}
