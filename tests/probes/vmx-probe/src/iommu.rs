//! ACPI DMAR discovery, VT-d register dump, and DMA checks with QEMU's `edu` device: DMA without
//! translation, DMA blocked by an empty root table (fault recorded), and DMA through a
//! second-level mapping.

use core::ptr::{read_unaligned, read_volatile, write_volatile};

use uefi::table::cfg::ConfigTableEntry;

use crate::log;
use crate::mem;
use crate::report::{self, Item};
use crate::x86::{self, inl, outl};

fn r8(a: u64) -> u8 {
    // SAFETY: firmware ACPI tables are identity-mapped and stay valid during boot services.
    unsafe { read_unaligned(a as *const u8) }
}

fn r16(a: u64) -> u16 {
    // SAFETY: as above.
    unsafe { read_unaligned(a as *const u16) }
}

fn r32(a: u64) -> u32 {
    // SAFETY: as above.
    unsafe { read_unaligned(a as *const u32) }
}

fn r64(a: u64) -> u64 {
    // SAFETY: as above.
    unsafe { read_unaligned(a as *const u64) }
}

fn mmio32(a: u64) -> u32 {
    // SAFETY: VT-d or edu registers, identity-mapped MMIO.
    unsafe { read_volatile(a as *const u32) }
}

fn mmio64(a: u64) -> u64 {
    // SAFETY: as above.
    unsafe { read_volatile(a as *const u64) }
}

fn wmmio32(a: u64, v: u32) {
    // SAFETY: as above.
    unsafe { write_volatile(a as *mut u32, v) }
}

fn wmmio64(a: u64, v: u64) {
    // SAFETY: as above.
    unsafe { write_volatile(a as *mut u64, v) }
}

fn sig(a: u64) -> [u8; 4] {
    r32(a).to_le_bytes()
}

fn xsdt() -> Option<u64> {
    let rsdp = uefi::system::with_config_table(|t| {
        t.iter()
            .find(|e| e.guid == ConfigTableEntry::ACPI2_GUID)
            .map(|e| e.address as u64)
    })?;
    Some(r64(rsdp + 24))
}

fn find_table(want: &[u8; 4]) -> Option<u64> {
    let x = xsdt()?;
    let n = (u64::from(r32(x + 4)) - 36) / 8;
    (0..n)
        .map(|i| r64(x + 36 + i * 8))
        .find(|&t| &sig(t) == want)
}

fn list_tables() {
    let Some(x) = xsdt() else {
        return log!("ACPI: no ACPI 2.0 RSDP");
    };
    let n = (u64::from(r32(x + 4)) - 36) / 8;
    for i in 0..n {
        let t = r64(x + 36 + i * 8);
        let s = sig(t);
        log!(
            "ACPI table {} len={} rev={}",
            core::str::from_utf8(&s).unwrap_or("????"),
            r32(t + 4),
            r8(t + 8)
        );
    }
}

fn pci_addr(bus: u8, dev: u8, func: u8, off: u8) -> u32 {
    0x8000_0000
        | u32::from(bus) << 16
        | u32::from(dev) << 11
        | u32::from(func) << 8
        | u32::from(off & 0xfc)
}

fn pci_read(bus: u8, dev: u8, func: u8, off: u8) -> u32 {
    // SAFETY: legacy PCI configuration mechanism #1.
    unsafe {
        outl(0xcf8, pci_addr(bus, dev, func, off));
        inl(0xcfc)
    }
}

fn pci_write(bus: u8, dev: u8, func: u8, off: u8, v: u32) {
    // SAFETY: legacy PCI configuration mechanism #1.
    unsafe {
        outl(0xcf8, pci_addr(bus, dev, func, off));
        outl(0xcfc, v);
    }
}

fn find_edu() -> Option<(u8, u8)> {
    (0..32u8).find_map(|dev| (pci_read(0, dev, 0, 0) == 0x11e8_1234).then_some((0, dev)))
}

const GCMD: u64 = 0x18;
const GSTS: u64 = 0x1c;
const RTADDR: u64 = 0x20;
const CCMD: u64 = 0x28;
const FSTS: u64 = 0x34;
const TE: u32 = 1 << 31;
const SRTP: u32 = 1 << 30;

fn wait(mut cond: impl FnMut() -> bool) -> bool {
    let end = x86::rdtsc() + crate::probes::ms(crate::probes::ctx(), 2000);
    while x86::rdtsc() < end {
        if cond() {
            return true;
        }
        core::hint::spin_loop();
    }
    false
}

/// Sets or clears a persistent GCMD bit (TE) or issues a one-shot command (SRTP).
fn gcmd(base: u64, bit: u32, on: bool) -> bool {
    let sts = mmio32(base + GSTS) & 0x96ff_ffff;
    wmmio32(base + GCMD, if on { sts | bit } else { sts & !bit });
    wait(|| (mmio32(base + GSTS) & bit != 0) == on)
}

fn invalidate_all(base: u64, ecap: u64) -> bool {
    wmmio64(base + CCMD, 1 << 63 | 1 << 61);
    let cc = wait(|| mmio64(base + CCMD) >> 63 == 0);
    let iotlb = base + ((ecap >> 8) & 0x3ff) * 16 + 8;
    wmmio64(iotlb, 1 << 63 | 1 << 60 | 1 << 49 | 1 << 48);
    cc && wait(|| mmio64(iotlb) >> 63 == 0)
}

struct Fault {
    reason: u8,
    sid: u16,
    addr: u64,
    read: bool,
}

/// Reads and clears the primary fault records.
fn take_faults(base: u64, cap: u64, out: &mut [Option<Fault>; 4]) -> usize {
    let fro = ((cap >> 24) & 0x3ff) * 16;
    let nfr = ((cap >> 40) & 0xff) + 1;
    let mut n = 0;
    for i in 0..nfr.min(16) {
        let rec = base + fro + i * 16;
        let (lo, hi) = (mmio64(rec), mmio64(rec + 8));
        if hi >> 63 != 0 {
            if n < out.len() {
                out[n] = Some(Fault {
                    reason: (hi >> 32) as u8,
                    sid: hi as u16,
                    addr: lo & !0xfff,
                    read: hi >> 62 & 1 != 0,
                });
            }
            n += 1;
            wmmio32(rec + 12, 1 << 31);
        }
    }
    wmmio32(base + FSTS, 0x7f);
    n
}

fn edu_dma(bar: u64, src: u64, dst: u64, len: u64, to_ram: bool) -> bool {
    wmmio64(bar + 0x80, src);
    wmmio64(bar + 0x88, dst);
    wmmio64(bar + 0x90, len);
    wmmio64(bar + 0x98, 1 | u64::from(to_ram) << 1);
    wait(|| mmio64(bar + 0x98) & 1 == 0)
}

const EDU_BUF: u64 = 0x40000;
const IOVA_SRC: u64 = 0x1000_0000;
const IOVA_DST: u64 = 0x1000_1000;

/// Copies `pattern` through the edu buffer from `src` to `dst` (IOVAs) and returns what landed.
fn round_trip(
    bar: u64,
    src_page: u64,
    dst_page: u64,
    src: u64,
    dst: u64,
    pattern: u64,
) -> (bool, u64) {
    // SAFETY: probe-owned DMA pages.
    unsafe {
        write_volatile(src_page as *mut u64, pattern);
        write_volatile(dst_page as *mut u64, 0);
    }
    let done = edu_dma(bar, src, EDU_BUF, 8, false) && edu_dma(bar, EDU_BUF, dst, 8, true);
    // SAFETY: probe-owned DMA page.
    (done, unsafe { read_volatile(dst_page as *const u64) })
}

/// Builds a legacy-mode root/context table for (bus, devfn) with a second-level table that maps
/// IOVA_SRC and IOVA_DST; returns the root table.
fn build_tables(bus: u8, devfn: u8, four_level: bool, src_page: u64, dst_page: u64) -> u64 {
    let root = mem::alloc(1);
    let ctx = mem::alloc(1);
    let top = mem::alloc(1);
    let mut table = top;
    let levels = if four_level { 4 } else { 3 };
    // SAFETY: probe-owned translation tables.
    unsafe {
        for level in (2..=levels).rev() {
            let next = mem::alloc(1);
            let idx = (IOVA_SRC >> (12 + 9 * (level - 1))) & 0x1ff;
            write_volatile((table as *mut u64).add(idx as usize), next | 3);
            table = next;
        }
        write_volatile(
            (table as *mut u64).add(((IOVA_SRC >> 12) & 0x1ff) as usize),
            src_page | 3,
        );
        write_volatile(
            (table as *mut u64).add(((IOVA_DST >> 12) & 0x1ff) as usize),
            dst_page | 3,
        );
        write_volatile((root as *mut u64).add(usize::from(bus) * 2), ctx | 1);
        let ce = (ctx as *mut u64).add(usize::from(devfn) * 2);
        write_volatile(ce, top | 1);
        write_volatile(ce.add(1), if four_level { 2 } else { 1 } | 1 << 8);
    }
    root
}

pub fn run(cpu: usize) {
    list_tables();
    let Some(dmar) = find_table(b"DMAR") else {
        return report::fail(cpu, Item::Dmar, format_args!("no DMAR table in the XSDT"));
    };
    let len = u64::from(r32(dmar + 4));
    log!(
        "DMAR len={len} host-address-width={} flags={:#x}",
        r8(dmar + 36) + 1,
        r8(dmar + 37)
    );
    let mut drhd = None;
    let mut off = 48;
    while off + 4 <= len {
        let (ty, slen) = (r16(dmar + off), u64::from(r16(dmar + off + 2)));
        if slen == 0 {
            break;
        }
        match ty {
            0 => {
                let base = r64(dmar + off + 8);
                log!(
                    "DMAR DRHD flags={:#x} segment={} base={base:#x}",
                    r8(dmar + off + 4),
                    r16(dmar + off + 6)
                );
                let mut s = 16;
                while s + 6 <= slen {
                    let (sty, slen2) = (r8(dmar + off + s), u64::from(r8(dmar + off + s + 1)));
                    if slen2 < 6 {
                        break;
                    }
                    let bus = r8(dmar + off + s + 5);
                    let (dev, func) = (r8(dmar + off + s + 6), r8(dmar + off + s + 7));
                    log!(
                        "DMAR   scope type={sty} id={} path={bus:02x}:{dev:02x}.{func}",
                        r8(dmar + off + s + 4)
                    );
                    s += slen2;
                }
                drhd.get_or_insert(base);
            }
            1 => log!(
                "DMAR RMRR base={:#x} limit={:#x}",
                r64(dmar + off + 8),
                r64(dmar + off + 16)
            ),
            _ => log!("DMAR structure type {ty} len {slen}"),
        }
        off += slen;
    }
    let Some(base) = drhd else {
        return report::fail(cpu, Item::Dmar, format_args!("DMAR has no DRHD"));
    };
    report::pass(
        cpu,
        Item::Dmar,
        format_args!("DMAR present, DRHD at {base:#x}"),
    );

    let (ver, cap, ecap, gsts) = (
        mmio32(base),
        mmio64(base + 8),
        mmio64(base + 0x10),
        mmio32(base + GSTS),
    );
    log!(
        "VT-d VER={ver:#x} CAP={cap:#018x} ECAP={ecap:#018x} GSTS={gsts:#x} FSTS={:#x}",
        mmio32(base + FSTS)
    );
    log!(
        "VT-d sagaw={:#x} mgaw={} nfr={} fro={:#x} iro={:#x} qi={} ir={} pt={} sc={}",
        (cap >> 8) & 0x1f,
        ((cap >> 16) & 0x3f) + 1,
        ((cap >> 40) & 0xff) + 1,
        ((cap >> 24) & 0x3ff) * 16,
        ((ecap >> 8) & 0x3ff) * 16,
        (ecap >> 1) & 1,
        (ecap >> 3) & 1,
        (ecap >> 6) & 1,
        (ecap >> 7) & 1
    );
    report::check(
        cpu,
        Item::VtdRegs,
        ver != u32::MAX && ver != 0 && cap != 0,
        format_args!("VER={ver:#x} CAP={cap:#x} ECAP={ecap:#x}"),
    );

    let Some((bus, dev)) = find_edu() else {
        report::skip(cpu, Item::DmaPass, format_args!("no edu device"));
        report::skip(cpu, Item::DmaBlocked, format_args!("no edu device"));
        return report::skip(cpu, Item::DmaRemap, format_args!("no edu device"));
    };
    let bar_lo = pci_read(bus, dev, 0, 0x10);
    let bar = u64::from(bar_lo & !0xf)
        | if bar_lo & 0x6 == 0x4 {
            u64::from(pci_read(bus, dev, 0, 0x14)) << 32
        } else {
            0
        };
    let cmd = pci_read(bus, dev, 0, 0x04);
    pci_write(bus, dev, 0, 0x04, cmd | 0x6);
    let devfn = dev << 3;
    let sid = u16::from(bus) << 8 | u16::from(devfn);
    log!(
        "edu at 00:{dev:02x}.0 (source-id {sid:#x}), BAR0={bar:#x}, id register={:#x}",
        mmio32(bar)
    );

    let (src, dst) = (mem::alloc(1), mem::alloc(1));
    let (done, got) = round_trip(bar, src, dst, src, dst, 0x1111_2222_3333_4444);
    report::check(
        cpu,
        Item::DmaPass,
        done && got == 0x1111_2222_3333_4444,
        format_args!("translation off: RAM->edu->RAM copied {got:#x}"),
    );

    let four_level = (cap >> 8) & 0x4 != 0;
    let empty_root = mem::alloc(1);
    let mut faults = [const { None }; 4];
    take_faults(base, cap, &mut faults);
    wmmio64(base + RTADDR, empty_root);
    let enabled = gcmd(base, SRTP, true) && invalidate_all(base, ecap) && gcmd(base, TE, true);
    let (done, got) = round_trip(bar, src, dst, src, dst, 0x5555_6666_7777_8888);
    let mut faults = [const { None }; 4];
    let nf = take_faults(base, cap, &mut faults);
    for fault in faults.iter().flatten() {
        log!(
            "VT-d fault: reason={:#x} sid={:#x} addr={:#x} {}",
            fault.reason,
            fault.sid,
            fault.addr,
            if fault.read { "read" } else { "write" }
        );
    }
    let blocked = got == 0 && nf > 0 && faults.iter().flatten().all(|f| f.sid == sid);
    report::check(
        cpu,
        Item::DmaBlocked,
        enabled && blocked,
        format_args!(
            "TE on, empty root table: dst={got:#x} faults={nf} dma-completed={done} gsts={:#x}",
            mmio32(base + GSTS)
        ),
    );

    let root = build_tables(bus, devfn, four_level, src, dst);
    wmmio64(base + RTADDR, root);
    let remapped = gcmd(base, SRTP, true) && invalidate_all(base, ecap);
    let (done, got) = round_trip(bar, src, dst, IOVA_SRC, IOVA_DST, 0x9999_aaaa_bbbb_cccc);
    let nf_ok = take_faults(base, cap, &mut faults);
    // SAFETY: probe-owned DMA page.
    unsafe { write_volatile(dst as *mut u64, 0) };
    let stray = edu_dma(bar, EDU_BUF, IOVA_DST + 0x10_0000, 8, true);
    let mut faults = [const { None }; 4];
    let nf_bad = take_faults(base, cap, &mut faults);
    let bad_reason = faults[0].as_ref().map_or(0, |f| f.reason);
    report::check(
        cpu,
        Item::DmaRemap,
        remapped && done && got == 0x9999_aaaa_bbbb_cccc && nf_ok == 0 && nf_bad > 0,
        format_args!(
            "{}-level tables: IOVA {IOVA_SRC:#x}->{IOVA_DST:#x} copied {got:#x}, faults={nf_ok}; unmapped IOVA faults={nf_bad} (reason {bad_reason:#x}, dma-completed={stray})",
            if four_level { 4 } else { 3 }
        ),
    );
    gcmd(base, TE, false);
    log!(
        "VT-d translation disabled again, GSTS={:#x}",
        mmio32(base + GSTS)
    );
}
