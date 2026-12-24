// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.
//! TranslateGva's result (docs/abi.md, "Translation and events"): the walk of a VP's guest page
//! tables as an access with the call's checks would make it in the VP's state, as hv-hwspec models
//! linear-address translation, on the paging features of hv's CPUs, through the child's memory as
//! the call read it (`Inputs::guest`).
//!
//! Some results don't depend on memory. With CR0.PG clear, which includes real mode, the walk
//! reads nothing, and the guest-virtual page's address, truncated to 32 bits, is the guest-physical
//! one. A page at or above 2^52 isn't present, whatever the paging mode. In PAE mode, the walk
//! reads the 4 PDPTEs at CR3 bits 31:5 again, as MOV to CR3 would load them: the model keeps no
//! PDPTE registers. Like MOV to CR3, it refuses them if a present one sets a reserved bit, which
//! the PDPTE registers never hold.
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
/// (CPUID.80000001H:EDX bit 26); PSE-36 (CPUID.01H:EDX bit 17); and AMD's paging, which reserves
/// bit 8 of a PML5E and of a PML4E, on AMD's and Hygon's CPUs (`amd_vendor`).
pub open spec fn features() -> Features {
    let width = host_cpuid((0x8000_0008, 0)).0 as u64 & 0xff;
    let vendor = host_cpuid((0, 0));
    Features {
        maxphyaddr: if width > 52 {
            52
        } else {
            width
        },
        page_1g: host_cpuid((0x8000_0001, 0)).3 as u64 & (1u64 << 26) != 0,
        pse36: host_cpuid((1, 0)).3 as u64 & (1u64 << 17) != 0,
        amd: amd_vendor(vendor.1, vendor.3, vendor.2),
    }
}

/// Whether CPUID.0's vendor, in EBX, EDX, and ECX, is "AuthenticAMD" or "HygonGenuine": AMD's or
/// Hygon's, whose processors follow AMD's paging.
pub open spec fn amd_vendor(ebx: nat, edx: nat, ecx: nat) -> bool {
    ||| ebx == 0x6874_7541 && edx == 0x6974_6e65 && ecx == 0x444d_4163
    ||| ebx == 0x6f67_7948 && edx == 0x6e65_476e && ecx == 0x656e_6975
}

/// Whether address space `aspace` lets its partition read the 8-byte word at guest-physical address
/// `gpa`: it maps the word's guest frame with the read right, to a frame that a physical address
/// can name, one below 2^40, since MAXPHYADDR is at most 52 (SDM Vol. 3A §5.1.4).
pub open spec fn readable(aspace: Map<Gfn, Mapping>, gpa: nat) -> bool {
    &&& aspace.contains_key(gpa / 4096)
    &&& aspace[gpa / 4096].perms.read
    &&& aspace[gpa / 4096].frame < 0x100_0000_0000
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

/// The PKRU of VP `vp`: PKRU's state, if the VP's CPUID enables it, XSTATE_BV (bit 9, in byte 513)
/// holds it, and it lies past the XSAVE header, as on every CPU; and 0, its initial configuration,
/// otherwise. Its state is the last component of the VP's XSAVE area, since PKRU (component 9) is
/// the highest of `xsave::CHILD_XSTATE`.
pub open spec fn pkru(vp: Vp) -> u64 {
    let e = xsave::features(vp.cpuid);
    let area = xsave::area(e, vp.regs);
    let size = xsave::layout(9).0;
    let end = xsave::area_size(e);
    if xsave::has(e, 9) && area[513] & 2 != 0 && 4 <= size && xsave::HEADER_END + size <= end {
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

/// The paging registers that a walk takes from VP registers `r` and PKRU `pkru`. The walk reads
/// the PDPTEs itself (`walk`).
pub open spec fn linear_regs(r: Regs, pkru: u64) -> LinearRegs {
    LinearRegs {
        cr0: reg_value(r, reg(name::CR0)) as u64,
        cr3: reg_value(r, reg(name::CR3)) as u64,
        cr4: reg_value(r, reg(name::CR4)) as u64,
        efer: reg_value(r, reg(name::EFER)) as u64,
        pdptes: seq![0u64, 0, 0, 0],
        pkru,
        pkrs: 0,
    }
}

/// SS's attributes in VP registers `r`: bits 127:112 of its TLFS value.
pub open spec fn ss_attributes(r: Regs) -> u64 {
    ((reg_value(r, reg(name::SS)) as u128) >> 112u128) as u64
}

/// Whether translation `t`, from a walk on CPUs with paging `features` and with registers `lr`,
/// permits each access that the checks `f` validate: a read, a write, and an instruction fetch, at
/// CPL 3 if the DPL in SS's attributes `ss` (bits 6:5) is 3, and with RFLAGS `rflags`' AC. With
/// PRIVILEGE_EXEMPT, the accesses are supervisor ones, with SMEP and SMAP off.
pub open spec fn permits(
    features: Features,
    lr: LinearRegs,
    t: Translation,
    f: nat,
    ss: u64,
    rflags: u64,
) -> bool {
    let f = f as u64;
    let exempt = f & flags::PRIVILEGE_EXEMPT.0 != 0;
    let checked = if exempt {
        LinearRegs { cr4: lr.cr4 & !(3u64 << 20), ..lr }
    } else {
        lr
    };
    let cpl3 = !exempt && (ss >> 5) & 3 == 3;
    let ac = rflags & (1u64 << 18) != 0;
    let allows = |kind: AccessKind|
        linear::access_permitted(features, checked, t, Access { kind, cpl3, implicit: false, ac });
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
/// `memory` holds it: `walk`'s, on hv's CPUs, with the VP's paging registers and PKRU, SS, and
/// RFLAGS.
pub open spec fn vp_gva(
    aspace: Map<Gfn, Mapping>,
    vp: Vp,
    gva: nat,
    f: nat,
    dirty: Regs,
    memory: Map<nat, nat>,
) -> (nat, nat) {
    let r = vp.regs.union_prefer_right(dirty);
    walk(
        features(),
        aspace,
        linear_regs(r, pkru(vp)),
        ss_attributes(r),
        reg_value(r, reg(name::RFLAGS)) as u64,
        gva,
        f,
        memory,
    )
}

/// The result code and guest-physical page of the walk for guest-virtual page `gva` on CPUs with
/// paging `features`, through address space `aspace` and the memory that `memory` holds, with the
/// paging registers `regs`, whose PDPTEs it reads itself in PAE mode, SS's attributes `ss`, and
/// RFLAGS `rflags`, as an access with the checks `f` would make it, checked in this order:
/// - a page at or above 2^52, whatever the paging mode: not present;
/// - in PAE mode, PDPTEs that the partition can't read: unmapped, or no read access, as `aspace`
///   says; and PDPTEs that MOV to CR3 refuses, since a present one sets a reserved bit: invalid
///   page-table flags;
/// - a word that the walk reads but the partition can't: unmapped, or no read access;
/// - an entry that isn't present, and a non-canonical address: not present;
/// - a present entry with a reserved bit: invalid page-table flags;
/// - a translation that doesn't permit a validated access: a privilege violation;
/// - otherwise success, with the page.
pub open spec fn walk(
    features: Features,
    aspace: Map<Gfn, Mapping>,
    regs: LinearRegs,
    ss: u64,
    rflags: u64,
    gva: nat,
    f: nat,
    memory: Map<nat, nat>,
) -> (nat, nat) {
    let m = mem(aspace, memory);
    let pae = linear::paging_kind(regs) is Pae;
    let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
    let lr = LinearRegs { pdptes: pdptes(m, regs), ..regs };
    let la = (gva * 4096) as u64;
    if gva >= 0x10_0000_0000_0000 {
        (result::PAGE_NOT_PRESENT.0 as nat, 0)
    } else if pae && !readable(aspace, pdpte_addr(regs.cr3, 0) as nat) {
        (unreadable(aspace, pdpte_addr(regs.cr3, 0) as nat), 0)
    } else if pae && pdptes_refused(mode, pdptes(m, regs)) {
        (result::INVALID_PAGE_TABLE_FLAGS.0 as nat, 0)
    } else if faults(features, aspace, m, lr, la) {
        (unreadable(aspace, fault(features, aspace, m, lr, la) as nat), 0)
    } else {
        outcome(features, m, lr, la, f, ss, rflags)
    }
}

/// The PDPTEs that a walk with registers `regs` reads through memory `m`: in PAE mode, the 4 at
/// CR3 bits 31:5, as MOV to CR3 loads them; none in the other modes.
pub open spec fn pdptes(m: PhysMem, regs: LinearRegs) -> Seq<u64> {
    if linear::paging_kind(regs) is Pae {
        Seq::new(4, |k: int| m(pdpte_addr(regs.cr3, k as u64)))
    } else {
        seq![0u64, 0, 0, 0]
    }
}

/// Whether MOV to CR3 refuses PDPTEs `pdptes` in PAE paging `mode`: a present one sets a reserved
/// bit.
pub open spec fn pdptes_refused(mode: PaeMode, pdptes: Seq<u64>) -> bool {
    exists|k: int| 0 <= k < 4 && #[trigger] pdpte_refused(mode, pdptes[k])
}

/// Whether translating `la` through memory `m`, with registers `lr` on CPUs with `features`, reads
/// a word that address space `aspace` doesn't let its partition read.
pub open spec fn faults(
    features: Features,
    aspace: Map<Gfn, Mapping>,
    m: PhysMem,
    lr: LinearRegs,
    la: u64,
) -> bool {
    exists|a: u64| #[trigger] reads(m, features, lr, la, a) && !readable(aspace, a as nat)
}

/// The word that translating `la` reads and the partition can't, if `faults` holds. A word that it
/// can't read reads as 0 (`mem`), so translation, which goes on only past present entries, reads at
/// most one such word.
pub open spec fn fault(
    features: Features,
    aspace: Map<Gfn, Mapping>,
    m: PhysMem,
    lr: LinearRegs,
    la: u64,
) -> u64 {
    choose|a: u64| #[trigger] reads(m, features, lr, la, a) && !readable(aspace, a as nat)
}

/// Whether `memory` holds each word that `walk` reads for guest-virtual page `gva` and the
/// partition can read, as `walk` takes them: below page 2^52, in PAE mode, the PDPTEs; and, once
/// they pass, each word that translation reads (`reads`). Since `mem` reads a word that `memory`
/// lacks as 0, `walk` says nothing of a memory that leaves a word out.
pub open spec fn read_all(
    features: Features,
    aspace: Map<Gfn, Mapping>,
    regs: LinearRegs,
    gva: nat,
    memory: Map<nat, nat>,
) -> bool {
    let m = mem(aspace, memory);
    let pae = linear::paging_kind(regs) is Pae;
    let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
    let lr = LinearRegs { pdptes: pdptes(m, regs), ..regs };
    let la = (gva * 4096) as u64;
    gva < 0x10_0000_0000_0000 ==> {
        &&& pae ==> forall|k: u64|
            k < 4 && readable(aspace, pdpte_addr(regs.cr3, k) as nat) ==> memory.contains_key(
                #[trigger] pdpte_addr(regs.cr3, k) as nat,
            )
        &&& (pae ==> readable(aspace, pdpte_addr(regs.cr3, 0) as nat) && !pdptes_refused(
            mode,
            pdptes(m, regs),
        )) ==> forall|a: u64| #[trigger]
            reads(m, features, lr, la, a) && readable(aspace, a as nat) ==> memory.contains_key(
                a as nat,
            )
    }
}

/// `read_all` for VP `vp`'s walk of guest-virtual page `gva`, as `vp_gva` takes it.
pub open spec fn vp_read_all(
    aspace: Map<Gfn, Mapping>,
    vp: Vp,
    gva: nat,
    dirty: Regs,
    memory: Map<nat, nat>,
) -> bool {
    let r = vp.regs.union_prefer_right(dirty);
    read_all(features(), aspace, linear_regs(r, pkru(vp)), gva, memory)
}

/// The result code and guest-physical page of translating `la` through memory `m`, with registers
/// `lr` on CPUs with `features`, SS's attributes `ss`, and RFLAGS `rflags`, as an access with the
/// checks `f` would make it, where the walk reads only words that the partition can read.
pub open spec fn outcome(
    features: Features,
    m: PhysMem,
    lr: LinearRegs,
    la: u64,
    f: nat,
    ss: u64,
    rflags: u64,
) -> (nat, nat) {
    match linear::translate(m, features, lr, la) {
        LinearResult::Unpaged(pa) => (result::SUCCESS.0 as nat, (pa / 4096) as nat),
        LinearResult::Paged(WalkResult::Translated(t)) => if permits(
            features,
            lr,
            t,
            f,
            ss,
            rflags,
        ) {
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

} // verus!
