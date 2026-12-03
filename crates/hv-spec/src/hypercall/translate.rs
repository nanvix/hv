// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.
//! TranslateGva's result (docs/abi.md, "Translation and events"): the walk of a VP's guest page
//! tables as an access with the call's checks would make it in the VP's state, as hv-hwspec models
//! linear-address translation, on the paging features of hv's CPUs, through the child's memory as
//! the call read it (`Inputs::guest`).
//!
//! Some results don't depend on memory. With CR0.PG clear, which includes real mode, the walk
//! reads nothing, and the guest-virtual page's address, truncated to 32 bits, is the guest-physical
//! one. A page at or above 2^52 isn't present. In PAE mode, the walk reads the 4 PDPTEs at CR3 bits
//! 31:5 again, as MOV to CR3 would load them: the model keeps no PDPTE registers. Like MOV to CR3,
//! it refuses them if a present one sets a reserved bit, which the PDPTE registers never hold.
use vstd::prelude::*;

use hv_abi_verus::event::{translate_flags as flags, translate_result as result};
use hv_abi_verus::register::register_name as name;
use hv_hwspec::addr::{AccessKind, PhysMem};
use hv_hwspec::bits::bit;
use hv_hwspec::linear::proofs::reads;
use hv_hwspec::linear::{self, Features, LinearRegs, LinearResult};
use hv_hwspec::pae::{PaeMode, pdpte_reserved_bit_set};
use hv_hwspec::paging::{self, Access, Translation, WalkResult};

use crate::abi::decode::le_u32;
use crate::abi::{host_cpuid, reg, reg_value, xsave};
use crate::prim::*;
use crate::state::*;

verus! {

/// The paging features of hv's CPUs, which every walk uses, whatever the child's CPUID reports:
/// MAXPHYADDR (CPUID.80000008H:EAX bits 7:0), which can't exceed 52; 1-GByte pages
/// (CPUID.80000001H:EDX bit 26); and PSE-36 (CPUID.01H:EDX bit 17).
pub open spec fn features() -> Features {
    let width = host_cpuid((0x8000_0008, 0)).0 as u64 & 0xff;
    Features {
        maxphyaddr: if width > 52 {
            52
        } else {
            width
        },
        page_1g: host_cpuid((0x8000_0001, 0)).3 as u64 & (1u64 << 26) != 0,
        pse36: host_cpuid((1, 0)).3 as u64 & (1u64 << 17) != 0,
    }
}

/// Whether address space `aspace` lets its partition read the 8-byte word at guest-physical address
/// `gpa`: it maps the word's guest frame with the read right.
pub open spec fn readable(aspace: Map<Gfn, Mapping>, gpa: nat) -> bool {
    aspace.contains_key(gpa / 4096) && aspace[gpa / 4096].perms.read
}

/// The result code of a walk that can't read the word at `gpa` through address space `aspace`: its
/// guest frame isn't mapped, or the partition can't read it.
pub open spec fn unreadable(aspace: Map<Gfn, Mapping>, gpa: nat) -> nat {
    if aspace.contains_key(gpa / 4096) {
        result::GPA_NO_READ_ACCESS.0 as nat
    } else {
        result::GPA_UNMAPPED.0 as nat
    }
}

/// A partition's memory through address space `aspace`, as `memory` holds it: a word that the
/// partition can read reads as its value there, and any other word as 0, so a walk that reaches it
/// ends there.
pub open spec fn mem(aspace: Map<Gfn, Mapping>, memory: Map<nat, nat>) -> PhysMem {
    |gpa: u64|
        if readable(aspace, gpa as nat) && memory.contains_key(gpa as nat) {
            memory[gpa as nat] as u64
        } else {
            0
        }
}

/// The PKRU of VP `vp`: PKRU's state, the last component of the VP's XSAVE area, if the VP's CPUID
/// enables it and XSTATE_BV (bit 9, in byte 513) holds it, and 0, its initial configuration,
/// otherwise.
pub open spec fn pkru(vp: Vp) -> u64 {
    let e = xsave::features(vp.cpuid);
    let area = xsave::area(e, vp.regs);
    let size = xsave::layout(9).0;
    let end = xsave::area_size(e);
    if xsave::has(e, 9) && area[513] & 2 != 0 && 4 <= size <= end {
        le_u32(area, end - size) as u64
    } else {
        0
    }
}

/// The address of PDPTE `k` of the table that CR3 value `cr3` locates (SDM Vol. 3A §5.4.1). The
/// four lie in one 32-byte block, so in one guest frame.
pub open spec fn pdpte_addr(cr3: u64, k: u64) -> u64 {
    (cr3 & 0xffff_ffe0) | (k << 3)
}

/// Whether PDPTE `e` is present and sets a reserved bit in PAE paging `mode`, so that MOV to CR3
/// refuses to load it and the other three (SDM Vol. 3A §5.4.1).
pub open spec fn pdpte_refused(mode: PaeMode, e: u64) -> bool {
    bit(e, 0) && pdpte_reserved_bit_set(mode, e)
}

/// The registers that a walk takes from VP registers `r` and PKRU `pkru`, with the PDPTEs `pdptes`.
pub open spec fn linear_regs(r: Regs, pkru: u64, pdptes: Seq<u64>) -> LinearRegs {
    LinearRegs {
        cr0: reg_value(r, reg(name::CR0)) as u64,
        cr3: reg_value(r, reg(name::CR3)) as u64,
        cr4: reg_value(r, reg(name::CR4)) as u64,
        efer: reg_value(r, reg(name::EFER)) as u64,
        pdptes,
        pkru,
        pkrs: 0,
    }
}

/// Whether translation `t`, from a walk with registers `lr`, permits each access that the checks
/// `f` validate: a read, a write, and an instruction fetch, by a VP with registers `r`, at CPL 3 if
/// its SS's DPL (attribute bits 6:5) is 3, and with its RFLAGS.AC. With PRIVILEGE_EXEMPT, the
/// accesses are supervisor ones, with SMEP and SMAP off.
pub open spec fn permits(lr: LinearRegs, t: Translation, f: nat, r: Regs) -> bool {
    let f = f as u64;
    let exempt = f & flags::PRIVILEGE_EXEMPT.0 != 0;
    let checked = if exempt {
        LinearRegs { cr4: lr.cr4 & !(3u64 << 20), ..lr }
    } else {
        lr
    };
    let ss = ((reg_value(r, reg(name::SS)) as u128) >> 112u128) as u64;
    let cpl3 = !exempt && (ss >> 5) & 3 == 3;
    let ac = reg_value(r, reg(name::RFLAGS)) as u64 & (1u64 << 18) != 0;
    let allows = |kind: AccessKind|
        linear::access_permitted(
            features(),
            checked,
            t,
            Access { kind, cpl3, implicit: false, ac },
        );
    &&& f & flags::VALIDATE_READ.0 == 0 || allows(AccessKind::Read)
    &&& f & flags::VALIDATE_WRITE.0 == 0 || allows(AccessKind::Write)
    &&& f & flags::VALIDATE_EXECUTE.0 == 0 || allows(AccessKind::Execute)
}

/// TranslateGva's result code and guest-physical page for guest-virtual page `gva` of VP `v` in
/// `s`, through its partition's address space (`vp_gva`). It depends on nothing else of `s`.
pub open spec fn gva(s: State, v: VpRef, gva: nat, f: nat, dirty: Regs, memory: Map<nat, nat>) -> (
    nat,
    nat,
) {
    vp_gva(s.partitions[v.partition].aspace, s.vp(v), gva, f, dirty, memory)
}

/// The result code and guest-physical page of the walk for guest-virtual page `gva` of VP `vp`,
/// through address space `aspace`, as an access with the checks `f` would make it, with the
/// register-page fields `dirty` in place of the VP's own, and through the partition's memory as
/// `memory` holds it, checked in this order:
/// - a page at or above 2^52: not present;
/// - in PAE mode, PDPTEs that the partition can't read: unmapped, or no read access, as `aspace`
///   says; and PDPTEs that MOV to CR3 refuses, since a present one sets a reserved bit: invalid
///   page-table flags;
/// - a word that the walk reads but the partition can't: unmapped, or no read access;
/// - an entry that isn't present, and a non-canonical address: not present;
/// - a present entry with a reserved bit: invalid page-table flags;
/// - a translation that doesn't permit a validated access: a privilege violation;
/// - otherwise success, with the page.
pub open spec fn vp_gva(
    aspace: Map<Gfn, Mapping>,
    vp: Vp,
    gva: nat,
    f: nat,
    dirty: Regs,
    memory: Map<nat, nat>,
) -> (nat, nat) {
    let r = vp.regs.union_prefer_right(dirty);
    let m = mem(aspace, memory);
    let cr3 = reg_value(r, reg(name::CR3)) as u64;
    let unpaged = linear_regs(r, pkru(vp), seq![0u64, 0, 0, 0]);
    let pae = linear::paging_kind(unpaged) is Pae;
    let pdptes = if pae {
        Seq::new(4, |k: int| m(pdpte_addr(cr3, k as u64)))
    } else {
        seq![0u64, 0, 0, 0]
    };
    let mode = PaeMode { nxe: bit(unpaged.efer, 11), maxphyaddr: features().maxphyaddr };
    let lr = linear_regs(r, pkru(vp), pdptes);
    let la = (gva * 4096) as u64;
    if gva >= 0x10_0000_0000_0000 {
        (result::PAGE_NOT_PRESENT.0 as nat, 0)
    } else if pae && !readable(aspace, pdpte_addr(cr3, 0) as nat) {
        (unreadable(aspace, pdpte_addr(cr3, 0) as nat), 0)
    } else if pae && exists|k: int| 0 <= k < 4 && #[trigger] pdpte_refused(mode, pdptes[k]) {
        (result::INVALID_PAGE_TABLE_FLAGS.0 as nat, 0)
    } else if exists|a: u64| #[trigger]
        reads(m, features(), lr, la, a) && !readable(aspace, a as nat) {
        let a = choose|a: u64| #[trigger]
            reads(m, features(), lr, la, a) && !readable(aspace, a as nat);
        (unreadable(aspace, a as nat), 0)
    } else {
        match linear::translate(m, features(), lr, la) {
            LinearResult::Unpaged(pa) => (result::SUCCESS.0 as nat, (pa / 4096) as nat),
            LinearResult::Paged(WalkResult::Translated(t)) => if permits(lr, t, f, r) {
                (result::SUCCESS.0 as nat, (paging::phys_addr(t, la) / 4096) as nat)
            } else {
                (result::PRIVILEGE_VIOLATION.0 as nat, 0)
            },
            LinearResult::Paged(WalkResult::ReservedBit) => (
                result::INVALID_PAGE_TABLE_FLAGS.0 as nat,
                0,
            ),
            LinearResult::Paged(_) => (result::PAGE_NOT_PRESENT.0 as nat, 0),
        }
    }
}

} // verus!
