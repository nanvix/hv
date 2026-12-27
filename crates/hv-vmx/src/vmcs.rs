// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's VMCS shadow (SDM Vol. 3C Chapter 27): an in-memory copy of every VMCS field that hv uses,
//! the guest's general-purpose registers and the registers that no VM transition switches (CR2,
//! DR0 to DR3, and DR6), and the VMCS's launch state.
//!
//! The fields that VM entry checks are hwspec's `Vmcs`. The VMX backend writes them to the
//! hardware VMCS before each entry and reads the guest state back after each exit, so they are the
//! state that the processor enters with and that `check` validates (T8). The fields that VM entry
//! doesn't check live beside them. A block that moves between processors enters with the controls
//! that the processor running it forces on and allows, and from its own only what hv-virt chose
//! (`adopt`).

use hv_hwspec::vmx::controls::VmcsControls;
pub use hv_hwspec::vmx::entry::Vmcs as Checked;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use hv_intrinsics::hardware::machine::{Handle, Receipt};
#[cfg(verus_only)]
use hv_intrinsics::hardware::{PAGE, Purpose, physical};
use vstd::prelude::*;
use vstd::raw_ptr::PointsToRaw;

use crate::caps::{Caps, PROC2_ENCLS, PROC2_NATIVE, PROC2_USER_WAIT};
use crate::checks::vm_entry_checks_pass;
#[cfg(verus_only)]
use crate::cpu::machine_active;

pub mod field;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The VMCS fields that hv writes and VM entry doesn't check.
pub struct Unchecked {
    /// The guest's RSP.
    pub rsp: u64,
    /// The guest's and the host's IA32_SYSENTER_CS.
    pub guest_sysenter_cs: u32,
    pub host_sysenter_cs: u32,
    /// The exceptions that exit, and which page faults among them (§27.6.3).
    pub exception_bitmap: u32,
    pub pf_error_code_mask: u32,
    pub pf_error_code_match: u32,
    /// The CR0 and CR4 bits that hv owns, and the values that the guest reads in them (§27.6.6).
    pub cr0_mask: u64,
    pub cr0_read_shadow: u64,
    pub cr4_mask: u64,
    pub cr4_read_shadow: u64,
    /// What the guest's reads of the time-stamp counter add to it: "use TSC offsetting" is always
    /// on (§27.6.5).
    pub tsc_offset: u64,
    /// The XSS-exiting bitmap: the supervisor state components whose XSAVES and XRSTORS exit while
    /// IA32_XSS enables them (§27.6.20). None in the root's VMCSs, and all in children's: hv's
    /// world switch keeps a child's IA32_XSS at 0, so these never exit, unless the switch ever
    /// left the root's IA32_XSS in place, when they exit rather than reach the root's supervisor
    /// state.
    pub xss_exiting: u64,
}

/// The guest's registers that no VM transition loads or saves, so that hv switches them in
/// software (`run::run`): CR2, DR0 to DR3, and DR6.
#[derive(Clone, Copy)]
pub struct Soft {
    pub cr2: u64,
    pub dr: [u64; 4],
    pub dr6: u64,
}

/// The bits of `Vmcs::soft_set`: CR2, DR0 to DR3, and DR6.
pub const SOFT_CR2: u8 = 1;

pub const SOFT_DR0: u8 = 2;

pub const SOFT_DR1: u8 = 4;

pub const SOFT_DR2: u8 = 8;

pub const SOFT_DR3: u8 = 0x10;

pub const SOFT_DR6: u8 = 0x20;

pub const SOFT_ALL: u8 = 0x3f;

/// The bit of `Vmcs::soft_set` for DR`n`, 0 to 3.
pub fn soft_dr(n: u8) -> (bit: u8)
    ensures
        n < 4 ==> bit == crate::run::soft_spec::bit(hv_hwspec::regs::Reg::Dr(n)),
{
    match n {
        0 => SOFT_DR0,
        1 => SOFT_DR1,
        2 => SOFT_DR2,
        _ => SOFT_DR3,
    }
}

/// A VMCS region of hv's, which the hardware owns: its physical address, which names the VMCS
/// (`base`), and the CPU on which the VMCS is active, if any, by hv's index (`cpu`).
pub struct VmcsRegion {
    pub(crate) base: u64,
    pub(crate) cpu: Option<u32>,
    /// The receipt for the region, which says where the VMCS is active (`cpu::machine_active`).
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    pub(crate) receipt: Tracked<Receipt>,
}

impl VmcsRegion {
    /// The hardware owns the region, a 4-KByte frame, as a VMCS's, which is active on the CPU that
    /// `cpu` names, if any.
    #[verifier::type_invariant]
    pub open(crate) spec fn inv(&self) -> bool {
        &&& self.receipt@.base() == self.base
        &&& self.receipt@.region().purpose == Purpose::Vmcs
        &&& self.receipt@.region().size == PAGE
        &&& self.receipt@.active() == machine_active(self.cpu)
    }

    /// The region's physical address, in specifications.
    pub open(crate) spec fn spec_base(&self) -> u64 {
        self.base
    }

    /// The CPU on which the VMCS is active, if any, in specifications.
    pub open(crate) spec fn spec_cpu(&self) -> Option<u32> {
        self.cpu
    }

    /// Gives the 4-KByte frame at physical address `base`, which `perm` covers, to the hardware,
    /// through `handle`, as a VMCS's region, active nowhere.
    ///
    /// # Safety
    ///
    /// The frame is hv's and starts with the VMCS revision identifier (`Caps::revision`), and
    /// nothing else uses it while the hardware owns it.
    pub unsafe fn new(handle: &Handle, base: u64, Tracked(perm): Tracked<PointsToRaw>) -> (r:
        VmcsRegion)
        requires
            perm.is_range(base as int, PAGE as int),
            perm.provenance() == physical(),
        ensures
            r.spec_base() == base,
            r.spec_cpu() is None,
    {
        let receipt = handle.give(
            Tracked(perm),
            Ghost(base),
            Ghost(Purpose::Vmcs),
            Ghost(PAGE as nat),
        );
        VmcsRegion { base, cpu: None, receipt }
    }

    /// The region's physical address.
    pub fn base(&self) -> (b: u64)
        ensures
            b == self.spec_base(),
    {
        self.base
    }

    /// Takes the region back from the hardware, through `handle`, with its VMCS active nowhere, and
    /// returns the permission to the frame (`Handle::reclaim`). The region stops being a VMCS's.
    pub fn reclaim(self, handle: &Handle) -> (perm: Tracked<PointsToRaw>)
        requires
            self.spec_cpu() is None,
        ensures
            perm@.is_range(self.spec_base() as int, PAGE as int),
            perm@.provenance() == physical(),
    {
        proof {
            use_type_invariant(&self);
        }
        handle.reclaim(self.receipt)
    }
}

/// hv's copy of a VMCS.
pub struct Vmcs {
    pub checked: Checked,
    pub unchecked: Unchecked,
    /// The guest's general-purpose registers by number. RSP's slot is unused: the VMCS holds RSP.
    pub gprs: [u64; 16],
    /// The guest's soft registers. A child's are its own after every run, which saves them; the
    /// root's stay in the processor, so a root's shadow holds only what hv set, its last writes,
    /// which the root's next entry loads.
    pub soft: Soft,
    /// The soft registers that hv set since the guest last ran, which the next entry loads even
    /// where the guest's own are still in the processor.
    pub soft_set: u8,
    /// The launch state: VMLAUNCH makes it launched, and VMCLEAR clear (§27.11.3).
    pub launched: bool,
}

impl Vmcs {
    /// A clear VMCS, with these fields and the guest's registers zeroed.
    pub fn new(checked: Checked, unchecked: Unchecked) -> (v: Vmcs)
        ensures
            v.checked == checked && v.unchecked == unchecked,
            v.soft_set == 0,
            !v.launched,
    {
        Vmcs {
            checked,
            unchecked,
            gprs: [0;16],
            soft: Soft { cr2: 0, dr: [0;4], dr6: 0 },
            soft_set: 0,
            launched: false,
        }
    }

    /// Whether the next entry with this VMCS passes every VM-entry check: VMLAUNCH while it's
    /// clear, and VMRESUME while it's launched.
    pub fn check(&self, caps: &Caps) -> (r: bool)
        ensures
            r == hv_hwspec::vmx::entry::vm_entry_checks_pass(
                caps@,
                self.checked,
                self.launched,
                self.launched,
            ),
    {
        vm_entry_checks_pass(caps, &self.checked, self.launched, self.launched)
    }
}

/// What a VMCS's controls turn on beyond the ones that every VMCS of hv's sets, and where its
/// EPT, VPID, and bitmaps are.
pub struct Choice {
    /// External-interrupt exiting: a child exits at every physical interrupt, which the root then
    /// takes; the root takes them natively.
    pub external_interrupts: bool,
    /// HLT, MWAIT, and MONITOR exiting, which children need and nested VMX forces on.
    pub idle_exits: bool,
    /// "IA-32e mode guest": the guest enters in IA-32e mode.
    pub ia32e: bool,
    /// The VMCS is a root VP's. Its entries then take user wait and pause where the processor
    /// allows it, which a child's leave off (`spec::optional`), so that TPAUSE, UMONITOR, and
    /// UMWAIT run natively (`caps::PROC2_USER_WAIT`).
    pub root_vp: bool,
    pub eptp: u64,
    pub vpid: u16,
    pub io_bitmap_a: u64,
    pub io_bitmap_b: u64,
    pub msr_bitmap: u64,
}

/// The controls that every VMCS of hv's sets (`caps::*_USED`): NMI exiting and virtual NMIs; TSC
/// offsetting, the I/O and MSR bitmaps, and the secondary controls; EPT, VPID, and unrestricted
/// guest; saving debug controls, a 64-bit host, and saving and loading IA32_PAT and IA32_EFER at
/// exits; and loading debug controls, IA32_PAT, and IA32_EFER at entries.
const PIN_ALWAYS: u64 = 0x28;

const PROC_ALWAYS: u64 = 0x9200_0008;

const PROC2_ALWAYS: u64 = 0xa2;

const EXIT_ALWAYS: u64 = 0x3c_0204;

const ENTRY_ALWAYS: u64 = 0xc004;

/// The ENCLS-exiting bitmap of a VMCS that enables ENCLS exiting, as hv's do where the processor
/// allows it (`caps::PROC2_ENCLS`): all ones, so that every leaf of ENCLS exits (§27.6.16,
/// §28.1.3, hv-hwspec's `lemma_encls_all_exit`).
pub const ENCLS_EXITING: u64 = u64::MAX;

/// The controls of a VMCS that hv builds: the ones that the processor forces (the allowed
/// 0-settings) and that hv always sets, the optional secondary controls that the processor
/// allows (`spec::optional`), plus `choice`. IA-32e mode guest is on only where `choice` asks
/// for it, since no processor of hv's forces it (`caps::ENTRY_FORCEABLE`).
pub fn controls(caps: &Caps, choice: &Choice) -> (c: VmcsControls)
    ensures
        c.proc1 & 0x8000_0000 != 0 && c.proc2 & 0x80 != 0,
        c.pin & 0x28 == 0x28 && c.entry & 0xc004 == 0xc004 && c.event == 0,
        c.io_bitmap_a == choice.io_bitmap_a && c.io_bitmap_b == choice.io_bitmap_b,
        c.msr_bitmap == choice.msr_bitmap,
        !choice.root_vp ==> c.proc2 & 0x0400_0000 == 0,
        c.ia32e_guest() == choice.ia32e,
{
    let vmx = caps.vmx();
    let optional = PROC2_ENCLS | if choice.root_vp {
        PROC2_NATIVE
    } else {
        PROC2_NATIVE & !PROC2_USER_WAIT
    };
    proof {
        // The processor forces no secondary control that hv doesn't set (`caps::PROC2_USED`).
        use_type_invariant(caps);
        let f = vmx.procbased2 & 0xffff_ffff;
        let a = vmx.procbased2 >> 32;
        if !choice.root_vp {
            assert(optional & 0x0400_0000 == 0) by (bit_vector)
                requires
                    optional == 0x8000u64 | (0x0410_1008u64 & !0x0400_0000u64),
            ;
            assert((f & !0xa2u64 == 0 && optional & 0x0400_0000 == 0) ==> (((f | 0xa2u64 | (optional
                & a)) as u32) & 0x0400_0000u32 == 0)) by (bit_vector);
        }
    }
    let pin = PIN_ALWAYS | if choice.external_interrupts {
        1
    } else {
        0
    };
    let proc1 = PROC_ALWAYS | if choice.idle_exits {
        0x2000_0480
    } else {
        0
    };
    let entry = ENTRY_ALWAYS | if choice.ia32e {
        0x200
    } else {
        0
    };
    proof {
        let (forced_pin, forced1, forced2, forced_entry) = (
            vmx.pinbased,
            vmx.procbased,
            vmx.procbased2,
            vmx.entry,
        );
        let always = PROC2_ALWAYS;
        assert(always == 0xa2);
        assert(((forced_pin & 0xffff_ffff) | pin) as u32 & 0x28 == 0x28 && ((forced1 & 0xffff_ffff)
            | proc1) as u32 & 0x8000_0000 != 0 && ((forced2 & 0xffff_ffff) | always | (optional & (
        forced2 >> 32))) as u32 & 0x80 != 0 && ((forced_entry & 0xffff_ffff) | entry) as u32
            & 0xc004 == 0xc004) by (bit_vector)
            requires
                pin == (0x28u64 | 1u64) || pin == (0x28u64 | 0u64),
                proc1 == (0x9200_0008u64 | 0x2000_0480u64) || proc1 == (0x9200_0008u64 | 0u64),
                entry == (0xc004u64 | 0x200u64) || entry == (0xc004u64 | 0u64),
                always == 0xa2u64,
        ;
        // IA-32e mode guest is off unless `choice` asks for it: no processor of hv's forces it on.
        use_type_invariant(caps);
        let e = vmx.entry & 0xffff_ffff;
        if choice.ia32e {
            assert(((e | entry) as u32) as u64 & (1u64 << 9u64) != 0) by (bit_vector)
                requires
                    entry == 0xc004u64 | 0x200u64,
            ;
        } else {
            assert(((e | entry) as u32) as u64 & (1u64 << 9u64) == 0) by (bit_vector)
                requires
                    entry == 0xc004u64 | 0u64,
                    e & !0xd1ffu64 == 0,
            ;
        }
    }
    VmcsControls {
        pin: ((vmx.pinbased & 0xffff_ffff) | pin) as u32,
        proc1: ((vmx.procbased & 0xffff_ffff) | proc1) as u32,
        proc2: ((vmx.procbased2 & 0xffff_ffff) | PROC2_ALWAYS | (optional & (vmx.procbased2
            >> 32))) as u32,
        exit: ((vmx.exit & 0xffff_ffff) | EXIT_ALWAYS) as u32,
        entry: ((vmx.entry & 0xffff_ffff) | entry) as u32,
        cr3_target_count: 0,
        io_bitmap_a: choice.io_bitmap_a,
        io_bitmap_b: choice.io_bitmap_b,
        msr_bitmap: choice.msr_bitmap,
        vpid: choice.vpid,
        eptp: choice.eptp,
        tsc_multiplier: 0,
        exit_msr_store_count: 0,
        exit_msr_load_count: 0,
        entry_msr_load_count: 0,
        event: 0,
        event_error_code: 0,
        entry_instruction_length: 0,
    }
}

/// The primary processor-based controls that a block chooses one by one (`view`): interrupt-window
/// exiting (bit 2), HLT, MWAIT, and RDPMC exiting (bits 7, 10, and 11), NMI-window exiting (bit
/// 22), and MONITOR and PAUSE exiting (bits 29 and 30). CR8-load and CR8-store exiting (bits 19
/// and 20) go together, as hv-virt's CR8 exits.
pub const PROC_CHOSEN: u64 = 0x6040_0c84;

/// The controls with which a block whose controls are `c`, with nested root `root` and VP tag
/// `tag`, enters on a processor with capabilities `caps` (`spec::adopted`). A block moves between
/// processors, so an entry takes what the processor forces on and allows from its own
/// capabilities, and from the block only the exits, windows, addresses, and injection that hv-virt
/// chose, and whether it's a root VP's (`root_vp`, `spec::optional`).
pub fn adopt(caps: &Caps, c: &VmcsControls, root: u64, tag: u64, root_vp: bool) -> (r: VmcsControls)
    ensures
        r == spec::adopted(caps@, *c, root, tag, root_vp),
{
    let vmx = caps.vmx();
    let cr8: u64 = if c.proc1 & 0x18_0000 == 0x18_0000 {
        0x18_0000
    } else {
        0
    };
    // A child's block keeps user wait and pause off (`Block::new`), wherever it runs. The choice
    // comes from the block rather than from `c`, which lacks the control after an entry on a
    // processor that doesn't allow it, so that the root's blocks get it back where it does.
    let optional = PROC2_ENCLS | if root_vp {
        PROC2_NATIVE
    } else {
        PROC2_NATIVE & !PROC2_USER_WAIT
    };
    VmcsControls {
        pin: ((vmx.pinbased & 0xffff_ffff) | (c.pin as u64 & 0x29)) as u32,
        proc1: ((vmx.procbased & 0xffff_ffff) | PROC_ALWAYS | (c.proc1 as u64 & PROC_CHOSEN)
            | cr8) as u32,
        proc2: ((vmx.procbased2 & 0xffff_ffff) | PROC2_ALWAYS | (optional & (vmx.procbased2 >> 32))
            | (c.proc2 as u64 & 0x40)) as u32,
        exit: ((vmx.exit & 0xffff_ffff) | EXIT_ALWAYS) as u32,
        entry: ((vmx.entry & 0xffff_ffff) | ENTRY_ALWAYS) as u32,
        cr3_target_count: 0,
        io_bitmap_a: c.io_bitmap_a,
        io_bitmap_b: c.io_bitmap_b,
        msr_bitmap: c.msr_bitmap,
        vpid: if tag <= 0xffff {
            tag as u16
        } else {
            0
        },
        eptp: if root & 0xfff == 0 {
            root | 0x1e
        } else {
            0
        },
        tsc_multiplier: 0,
        exit_msr_store_count: 0,
        exit_msr_load_count: 0,
        entry_msr_load_count: 0,
        event: c.event,
        event_error_code: c.event_error_code,
        entry_instruction_length: c.entry_instruction_length,
    }
}

/// A copy of segment register `s`.
fn copy_segment(s: &Segment) -> (r: Segment)
    ensures
        r == *s,
{
    Segment { selector: s.selector, base: s.base, limit: s.limit, access_rights: s.access_rights }
}

/// A copy of guest state `g`.
pub fn copy_guest(g: &VmcsGuest) -> (r: VmcsGuest)
    ensures
        r == *g,
{
    VmcsGuest {
        cr0: g.cr0,
        cr3: g.cr3,
        cr4: g.cr4,
        dr7: g.dr7,
        rip: g.rip,
        rflags: g.rflags,
        es: copy_segment(&g.es),
        cs: copy_segment(&g.cs),
        ss: copy_segment(&g.ss),
        ds: copy_segment(&g.ds),
        fs: copy_segment(&g.fs),
        gs: copy_segment(&g.gs),
        ldtr: copy_segment(&g.ldtr),
        tr: copy_segment(&g.tr),
        gdtr_base: g.gdtr_base,
        gdtr_limit: g.gdtr_limit,
        idtr_base: g.idtr_base,
        idtr_limit: g.idtr_limit,
        debugctl: g.debugctl,
        sysenter_esp: g.sysenter_esp,
        sysenter_eip: g.sysenter_eip,
        pat: g.pat,
        efer: g.efer,
        activity: g.activity,
        interruptibility: g.interruptibility,
        pending_debug: g.pending_debug,
        link_pointer: g.link_pointer,
        pdpte0: g.pdpte0,
        pdpte1: g.pdpte1,
        pdpte2: g.pdpte2,
        pdpte3: g.pdpte3,
    }
}

/// A segment register with these fields.
fn segment(selector: u16, base: u64, limit: u32, access_rights: u32) -> (s: Segment)
    ensures
        s == (Segment { selector, base, limit, access_rights }),
{
    Segment { selector, base, limit, access_rights }
}

/// The guest state of a guest in real mode at `cs_base` + `rip`, active and with interrupts
/// disabled, as unrestricted guest allows (§27.4, Table 12-1 for the segments). CR0.NE and
/// CR4.VMXE are 1, as VMX operation fixes them; the CR masks can hide them from the guest. Below 4
/// GBytes, it's a guest in real mode that VM entry accepts (`spec::real_mode`). Its state beyond
/// hv-virt's view is canonical (`block::spec::canonical_guest`).
pub fn real_mode_guest(caps: &Caps, cs_base: u64, rip: u64) -> (g: VmcsGuest)
    ensures
        cs_base >> 32 == 0 && rip >> 32 == 0 ==> spec::real_mode(caps@, g),
        crate::block::spec::canonical_guest(g),
{
    let vmx = caps.vmx();
    proof {
        use_type_invariant(caps);
        let c = caps@;
        proofs::lemma_fixed_crs(c);
        proofs::lemma_real_constants(c);
        proofs::lemma_reset_pat();
        proofs::lemma_real_segments(
            c,
            #[verifier::truncate]
            ((cs_base >> 4) as u16),
            cs_base,
        );
    }
    let g = VmcsGuest {
        cr0: ((vmx.cr0_fixed0 & !0x8000_0001) | 0x10) & vmx.cr0_fixed1,
        cr3: 0,
        cr4: vmx.cr4_fixed0 & vmx.cr4_fixed1,
        dr7: 0x400,
        rip,
        rflags: 0x2,
        es: segment(0, 0, 0xffff, 0x93),
        cs: segment((cs_base >> 4) as u16, cs_base, 0xffff, 0x9b),
        ss: segment(0, 0, 0xffff, 0x93),
        ds: segment(0, 0, 0xffff, 0x93),
        fs: segment(0, 0, 0xffff, 0x93),
        gs: segment(0, 0, 0xffff, 0x93),
        ldtr: segment(0, 0, 0xffff, 0x82),
        tr: segment(0, 0, 0xffff, 0x8b),
        gdtr_base: 0,
        gdtr_limit: 0xffff,
        idtr_base: 0,
        idtr_limit: 0xffff,
        debugctl: 0,
        sysenter_esp: 0,
        sysenter_eip: 0,
        pat: 0x0007_0406_0007_0406,
        efer: 0,
        activity: 0,
        interruptibility: 0,
        pending_debug: 0,
        link_pointer: u64::MAX,
        pdpte0: 0,
        pdpte1: 0,
        pdpte2: 0,
        pdpte3: 0,
    };
    proof {
        reveal(crate::block::spec::canonical_guest);
        let (intr, pending) = (g.interruptibility, g.pending_debug);
        assert(intr & !0xb == 0 && intr & 3 != 3 && intr & 1 == 0) by (bit_vector)
            requires
                intr == 0,
        ;
        assert(pending & !0x500f == 0) by (bit_vector)
            requires
                pending == 0,
        ;
        let (data, code, ldt, task) = (
            g.es.access_rights,
            g.cs.access_rights,
            g.ldtr.access_rights,
            g.tr.access_rights,
        );
        assert({
            &&& data < 0x2_0000 && (data & 0x1_0000 != 0) == (data & 0x80 == 0)
            &&& code < 0x2_0000 && (code & 0x1_0000 != 0) == (code & 0x80 == 0)
            &&& ldt < 0x2_0000 && (ldt & 0x1_0000 != 0) == (ldt & 0x80 == 0)
            &&& task < 0x2_0000 && (task & 0x1_0000 != 0) == (task & 0x80 == 0)
        }) by (bit_vector)
            requires
                data == 0x93 && code == 0x9b && ldt == 0x82 && task == 0x8b,
        ;
    }
    g
}

} // verus!
