// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's `Processor` for VMX (`cpu::Cpu`): loading, clearing, and entering VMX control blocks
//! (`block::Block`), and invalidating the translations that the processor caches.
//!
//! `valid` is hv-hwspec's `vm_entry_checks_pass` for this processor's capabilities, with the
//! block's controls and guest state and the processor's host state, which `enter` writes to the
//! block before it runs it (T8). After an exit, `enter` checks the state that the exit saved: if it
//! ever failed the checks, the block keeps the state it entered with and the exit is unsupported,
//! so the block stays valid without trusting the processor. A VMX instruction that fails although
//! its operands are sound never returns: the processor stops there. An entry that the
//! processor's gate holds back (`Cpu::set_gate`) runs nothing and reports `Exit::Gated`: the block
//! keeps its launch state, and the injection that the entry planned comes back as the interrupted
//! event, which hv redelivers. A machine check that fails the entry (basic reason 41, §29.9) runs
//! nothing either: the block keeps the state it entered with, and `enter` reports
//! `Exit::MachineCheck` with the planned injection as the interrupted event too. Every other entry
//! that doesn't run the guest reports an unsupported exit with reason `u32::MAX`.
//!
//! `cached` is ghost state that tracks the EPT roots under which the processor may cache
//! translations, exactly as hv-virt says: each entry adds the block's root, and each flush removes
//! what it names.

use hv_intrinsics::vmx::{InveptType, InvvpidType, invept, invvpid, vmclear, vmptrld};
#[cfg(verus_only)]
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::block::spec::Placement;
use hv_virt::caps::Caps as Shared;
use hv_virt::event::Injection;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::flush::Flush;
#[cfg(verus_only)]
use hv_virt::flush::spec::flushed;
#[cfg(verus_only)]
use hv_virt::guest::spec::ran;
use hv_virt::processor::Processor;
use vstd::prelude::*;

use crate::block::Block;
use crate::checks::{controls, guest, host};
use crate::cpu::{Cpu, copy_host};
use crate::exits;
use crate::run;
use crate::view;
use crate::vmcs::Vmcs;

verus! {

/// Stops this processor for good: a VMX instruction failed although hv's contracts rule that
/// out.
#[verifier::exec_allows_no_decreases_clause]
fn stall()
    ensures
        false,
{
    loop {
        hv_intrinsics::cpu::halt();
    }
}

/// The guest state of a VMCS shadow, which `enter` restores if an exit ever saved one that fails
/// the entry checks.
struct Saved {
    guest: hv_hwspec::vmx::guest::VmcsGuest,
    gprs: [u64; 16],
    rsp: u64,
    sysenter_cs: u32,
}

/// The guest state of `v`.
fn save(v: &Vmcs) -> (s: Saved)
    ensures
        s.guest == v.checked.guest && s.gprs == v.gprs,
        s.rsp == v.unchecked.rsp && s.sysenter_cs == v.unchecked.guest_sysenter_cs,
{
    Saved {
        guest: crate::vmcs::copy_guest(&v.checked.guest),
        gprs: v.gprs,
        rsp: v.unchecked.rsp,
        sysenter_cs: v.unchecked.guest_sysenter_cs,
    }
}

impl Cpu {
    /// `Processor::cpu`.
    pub open(crate) spec fn id(&self) -> nat {
        self.index as nat
    }

    /// `Processor::caps`.
    pub open(crate) spec fn spec_shared(&self) -> Shared {
        self.shared
    }

    /// `Processor::current`.
    pub open(crate) spec fn spec_current(&self) -> Option<u64> {
        self.current
    }

    /// `Processor::cached`.
    pub open(crate) spec fn spec_cached(&self) -> Set<u64> {
        self.tags@
    }

    /// `Processor::valid`: the entry checks with the block's controls and guest state and this
    /// processor's capabilities and host state.
    pub open(crate) spec fn entry_valid(&self, block: &Block) -> bool {
        let c = block.vmcs.checked;
        hv_hwspec::vmx::entry::vm_entry_checks_pass(
            self.caps@,
            hv_hwspec::vmx::entry::Vmcs {
                controls: view::spec::in_mode(c.controls, c.guest.efer),
                host: self.host,
                guest: c.guest,
            },
            block.launched,
            block.launched,
        )
    }

    /// The VM-entry checks for `block` on this processor (`Processor::valid`), with the IA-32e mode
    /// control that `enter` derives from the guest's EFER.
    fn passes(&self, block: &Block) -> (ok: bool)
        ensures
            ok == self.entry_valid(block),
    {
        let g = &block.vmcs.checked.guest;
        let c = view::in_mode(&block.vmcs.checked.controls, g.efer);
        controls::controls_modeled(&c) && guest::guest_modeled(g) && controls::controls_ok(
            &self.caps,
            &c,
            g.cr0,
        ) && host::host_state_ok(&self.caps, &c, &self.host) && guest::guest_state_ok(
            &self.caps,
            &c,
            g,
        )
    }
}

impl Processor for Cpu {
    type Block = Block;

    open spec fn cpu(&self) -> nat {
        self.id()
    }

    open spec fn caps(&self) -> Shared {
        self.spec_shared()
    }

    open spec fn current(&self) -> Option<u64> {
        self.spec_current()
    }

    /// The EPT roots (EP4TAs) under which the processor may cache guest-physical or combined
    /// translations: none once it's in VMX operation (`cpu::enter`), then each block that it
    /// entered and that no INVEPT dropped since. An EPT root is a block's nested root: a block
    /// whose nested root isn't page-aligned never enters (`Block::set_translation`).
    open spec fn cached(&self) -> Set<u64> {
        self.spec_cached()
    }

    open spec fn valid(&self, block: &Block) -> bool {
        self.entry_valid(block)
    }

    fn capabilities(&self) -> (caps: Shared) {
        self.shared
    }

    fn check(&self, block: &Block) -> (ok: bool) {
        self.passes(block)
    }

    /// A block that isn't active anywhere is cleared first, which a VMCS region needs before its
    /// first VMPTRLD (SDM Vol. 3C §27.11.3) and which leaves it clear, as hv-virt's placement says.
    fn load(&mut self, block: &mut Block) {
        let region = block.vmcs.region;
        if block.cpu.is_none() {
            // SAFETY: the block's region is a VMCS region of hv's (`Block::new`), active nowhere.
            if unsafe { vmclear(region) }.is_err() {
                stall();
            }
            block.vmcs.launched = false;
        }
        // SAFETY: the region is a VMCS region of hv's, inactive or active on this processor.

        if unsafe { vmptrld(region) }.is_err() {
            stall();
        }
        block.cpu = Some(self.index);
        self.current = Some(region);
        proof {
            assert(block.guest().regs =~= old(block).guest().regs);
        }
    }

    fn clear(&mut self, block: &mut Block) {
        let region = block.vmcs.region;
        // SAFETY: the block's region is a VMCS region of hv's, active on this processor.
        if unsafe { vmclear(region) }.is_err() {
            stall();
        }
        block.vmcs.launched = false;
        block.cpu = None;
        block.launched = false;
        if self.current == Some(region) {
            self.current = None;
        }
        proof {
            assert(block.guest().regs =~= old(block).guest().regs);
        }
    }

    fn enter(&mut self, block: &mut Block) -> (info: ExitInfo) {
        self.tags = Ghost(self.tags@.insert(block.guest().nested_root));
        block.vmcs.checked.host = copy_host(&self.host);
        block.vmcs.unchecked.host_sysenter_cs = self.host_sysenter_cs;
        // The guest's EFER.LMA decides the IA-32e mode control, as `valid` checks it.
        block.vmcs.checked.controls = view::in_mode(
            &block.vmcs.checked.controls,
            block.vmcs.checked.guest.efer,
        );
        let saved = save(&block.vmcs);
        let controls = &block.vmcs.checked.controls;
        let planned = view::injection(
            controls.event,
            controls.event_error_code,
            controls.entry_instruction_length,
        );
        let mut switch = self.switch(block.child, block.spec_ctrl);
        // SAFETY: the block's VMCS is current here, its host state is this processor's, its
        // controls confine the guest to what hv gave it, and the processor supports the
        // mitigations that `set_mitigations` turned on.
        let ran = unsafe {
            run::run(
                &self.caps,
                &mut block.vmcs,
                self.gate,
                &mut switch,
                &mut self.soft,
                block.child,
            )
        };
        block.spec_ctrl = switch.guest_spec_ctrl;
        let gated = matches!(ran, Err(run::NotRun::Gated));
        block.vmcs.checked.controls.event = 0;
        block.vmcs.checked.controls.event_error_code = 0;
        block.vmcs.checked.controls.entry_instruction_length = 0;
        if !gated {
            block.launched = true;
        }
        proof {
            assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
        }
        // The exit reason, which hv's exit statistics count: 0 if no exit reached the processor.
        let mut reason: u32 = 0;
        let decoded = match ran {
            Ok(exit) => {
                reason = exit.reason;
                // A machine check failed the entry (basic reason 41 with bit 31): the guest didn't
                // run, and what the exit saved is stale but for the exit reason (§29.8).
                if exit.reason == 0x8000_0029 {
                    None
                } else {
                    let info = exits::decode(&exit, block);
                    if self.passes(block) {
                        Some(info)
                    } else {
                        None
                    }
                }
            },
            Err(_) => None,
        };
        if let Some(info) = decoded {
            return info;
        }
        // The guest didn't run, or the state that its exit saved fails the checks.

        block.vmcs.checked.guest = saved.guest;
        block.vmcs.gprs = saved.gprs;
        block.vmcs.unchecked.rsp = saved.rsp;
        block.vmcs.unchecked.guest_sysenter_cs = saved.sysenter_cs;
        if !self.passes(block) {
            stall();
        }
        // A gated entry delivered nothing: the injection that it planned is still pending, and
        // goes first at the next entry.

        if gated {
            proof {
                assert(block.guest().regs =~= old(block).guest().regs);
            }
            ExitInfo { exit: Exit::Gated, insn_len: 0, interrupted: planned, reason }
        } else if reason == 0x8000_0029 {
            // Nor did an entry that a machine check failed. The entry checked that an NMI that it
            // injects finds no blocking by NMI (§29.3.1.5), and the state is the one that it
            // checked.
            if matches!(planned, Some(Injection::Nmi)) && block.vmcs.checked.guest.interruptibility
                & 8 != 0 {
                stall();
            }
            ExitInfo { exit: Exit::MachineCheck, insn_len: 0, interrupted: planned, reason }
        } else {
            ExitInfo {
                exit: Exit::Unsupported { reason: u32::MAX },
                insn_len: 0,
                interrupted: None,
                reason,
            }
        }
    }

    /// INVEPT and INVVPID single-context, falling back to all-context for a tag that they can't
    /// name, and INVEPT all-context, which drops the translations under every EPT root and VPID.
    /// A fallback drops more than `f` names, while `cached` keeps the EPT roots that `f` doesn't
    /// name, as hv-virt's exact update says: they remain an upper bound.
    fn flush(&mut self, f: Flush) {
        self.tags = Ghost(flushed(self.tags@, f));
        let named = match f {
            Flush::Partition(tag) => tag & 0xfff == 0 && invept(
                InveptType::SingleContext,
                tag | 0x1e,
            ).is_ok(),
            Flush::Vp(tag) => 0 < tag && tag <= 0xffff && invvpid(
                InvvpidType::SingleContext,
                tag as u16,
                0,
            ).is_ok(),
            Flush::All => false,
        };
        if !named {
            let all = match f {
                Flush::Vp(_) => invvpid(InvvpidType::AllContext, 0, 0).is_ok(),
                _ => invept(InveptType::AllContext, 0).is_ok(),
            };
            if !all {
                stall();
            }
        }
    }
}

} // verus!
