// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks on the VMX control fields (`hv_hwspec::vmx::controls`, SDM Vol. 3C §29.2.1).

use hv_hwspec::vmx::controls::VmcsControls;
use vstd::prelude::*;

use crate::bits::{bit, bits, mask};
use crate::caps::Caps;
use crate::checks::caps::{allowed_settings, phys_addr_ok};

verus! {

/// hwspec's modeled control subsets, `PIN_MODELED` to `ENTRY_MODELED`.
const PIN_MODELED: u64 = 0x7f;

const PROC1_MODELED: u64 = 0xffd9_fffe;

const PROC2_MODELED: u64 = 0x4619_1cee;

const EXIT_MODELED: u64 = 0x0fff_efff;

const ENTRY_MODELED: u64 = 0x2_d3ff;

/// `VmcsControls::proc2_in_effect`: the secondary controls, if "activate secondary controls" is 1.
pub(crate) fn proc2_in_effect(c: &VmcsControls) -> (r: u64)
    ensures
        r == c.proc2_in_effect(),
{
    if bit(c.proc1 as u64, 31) {
        c.proc2 as u64
    } else {
        0
    }
}

/// `hv_hwspec::vmx::controls::controls_modeled`: whether the controls are within the model.
pub fn controls_modeled(c: &VmcsControls) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::controls::controls_modeled(*c),
{
    let proc2 = proc2_in_effect(c);
    let vectors_modeled = c.pin as u64 & !PIN_MODELED == 0 && c.proc1 as u64 & !PROC1_MODELED == 0
        && proc2 & !PROC2_MODELED == 0;
    let transitions_modeled = c.exit as u64 & !EXIT_MODELED == 0 && c.entry as u64 & !ENTRY_MODELED
        == 0;
    let no_msr_lists = c.exit_msr_store_count == 0 && c.exit_msr_load_count == 0
        && c.entry_msr_load_count == 0;
    let ept_modeled = bit(proc2, 1) && !bit(c.eptp, 6) && !bit(c.eptp, 7);
    vectors_modeled && transitions_modeled && ept_modeled && no_msr_lists
}

/// `hv_hwspec::vmx::controls::controls_allowed`: whether the control vectors have allowed
/// settings.
pub fn controls_allowed(caps: &Caps, c: &VmcsControls) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::controls::controls_allowed(caps@, *c),
{
    let execution = allowed_settings(caps.vmx.pinbased, c.pin) && allowed_settings(
        caps.vmx.procbased,
        c.proc1,
    );
    let secondary = !bit(c.proc1 as u64, 31) || allowed_settings(caps.vmx.procbased2, c.proc2);
    let transitions = allowed_settings(caps.vmx.exit, c.exit) && allowed_settings(
        caps.vmx.entry,
        c.entry,
    );
    execution && secondary && transitions
}

/// `hv_hwspec::vmx::controls::page_addr_ok`: whether a bitmap address is 4-KByte aligned and
/// below MAXPHYADDR.
pub fn page_addr_ok(caps: &Caps, addr: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::controls::page_addr_ok(caps@, addr),
{
    addr & 0xfff == 0 && phys_addr_ok(caps, addr)
}

/// `hv_hwspec::vmx::controls::eptp_ok`: whether the EPT pointer passes the VM-entry checks.
pub fn eptp_ok(caps: &Caps, eptp: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::controls::eptp_ok(caps@, eptp),
{
    let cap = caps.vmx.ept_vpid_cap;
    let memory_type = bits(eptp, 2, 0);
    let walk = bits(eptp, 5, 3);
    let memory_type_ok = (memory_type == 0 && bit(cap, 8)) || (memory_type == 6 && bit(cap, 14));
    let walk_ok = (walk == 3 && bit(cap, 6)) || (walk == 4 && bit(cap, 7));
    let flags_ok = !bit(eptp, 6) || bit(cap, 21);
    let address_ok = eptp & mask(11, 7) == 0 && phys_addr_ok(caps, eptp & mask(63, 12));
    memory_type_ok && walk_ok && flags_ok && address_ok
}

/// `hv_hwspec::vmx::controls::execution_controls_ok`: the checks on the VM-execution and
/// VM-exit control fields.
pub fn execution_controls_ok(caps: &Caps, c: &VmcsControls) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::controls::execution_controls_ok(caps@, *c),
{
    let (pin, proc1, proc2) = (c.pin as u64, c.proc1 as u64, proc2_in_effect(c));
    let targets_ok = c.cr3_target_count <= 4 && c.cr3_target_count as u64 <= bits(
        caps.vmx.misc,
        24,
        16,
    );
    let io_ok = !bit(proc1, 25) || (page_addr_ok(caps, c.io_bitmap_a) && page_addr_ok(
        caps,
        c.io_bitmap_b,
    ));
    let msr_ok = !bit(proc1, 28) || page_addr_ok(caps, c.msr_bitmap);
    let nmi_ok = (!bit(pin, 5) || bit(pin, 3)) && (!bit(proc1, 22) || bit(pin, 5));
    let vpid_ok = !bit(proc2, 5) || c.vpid != 0;
    let ept_ok = (!bit(proc2, 1) || eptp_ok(caps, c.eptp)) && (!bit(proc2, 7) || bit(proc2, 1));
    let tsc_ok = !bit(proc2, 25) || c.tsc_multiplier != 0;
    let timer_ok = !bit(c.exit as u64, 22) || bit(pin, 6);
    targets_ok && io_ok && msr_ok && nmi_ok && vpid_ok && ept_ok && tsc_ok && timer_ok
}

/// `hv_hwspec::vmx::controls::exception_has_error_code`: #DF, #TS, #NP, #SS, #GP, #PF, and #AC.
pub fn exception_has_error_code(vector: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::controls::exception_has_error_code(vector),
{
    vector == 8 || vector == 10 || vector == 11 || vector == 12 || vector == 13 || vector == 14
        || vector == 17
}

/// `hv_hwspec::vmx::controls::event_injection_ok`: the checks on the event-injection fields, for a
/// guest whose CR0 field is `guest_cr0`.
pub fn event_injection_ok(caps: &Caps, c: &VmcsControls, guest_cr0: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::controls::event_injection_ok(caps@, *c, guest_cr0),
{
    let e = c.event as u64;
    if !bit(e, 31) {
        return true;
    }
    let kind = bits(e, 10, 8);
    let vector = bits(e, 7, 0);
    let error_code = bit(e, 11);
    let real_mode = bit(proc2_in_effect(c), 7) && !bit(guest_cr0, 0);
    let exception = kind == 3 && !real_mode;
    let length = c.entry_instruction_length;
    let kind_ok = kind != 1 && (kind != 2 || vector == 2) && (kind != 3 || vector <= 31);
    let other_ok = kind != 7 || (vector == 0 && bit(caps.vmx.procbased, 59));
    let error_code_ok = (exception || !error_code) && (!exception || bit(caps.vmx.basic, 56)
        || error_code == exception_has_error_code(vector));
    let nested_ok = !bit(e, 13) || (kind == 3 && bit(caps.vmx.basic, 58));
    let reserved_ok = e & mask(30, 14) == 0 && !bit(e, 12) && (!error_code || c.event_error_code
        >> 16 == 0);
    let length_ok = !(kind == 4 || kind == 5 || kind == 6) || (length <= 15 && (length != 0 || bit(
        caps.vmx.misc,
        30,
    )));
    kind_ok && other_ok && error_code_ok && nested_ok && reserved_ok && length_ok
}

/// `hv_hwspec::vmx::controls::controls_ok`: the checks on the control fields, for a guest whose
/// CR0 field is `guest_cr0`.
pub fn controls_ok(caps: &Caps, c: &VmcsControls, guest_cr0: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::controls::controls_ok(caps@, *c, guest_cr0),
{
    controls_allowed(caps, c) && execution_controls_ok(caps, c) && event_injection_ok(
        caps,
        c,
        guest_cr0,
    )
}

} // verus!
