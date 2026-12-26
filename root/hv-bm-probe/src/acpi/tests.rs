// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs::{self, OpenOptions};
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use super::{MAX_LISTED, TABLES, collect, table};
use crate::sys;
use crate::testing::{ctx, file, json, scratch};

/// hv-acpi's QEMU fixtures (crates/hv-acpi/tests/fixtures/README.md).
pub fn fixtures(config: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../crates/hv-acpi/tests/fixtures")
        .join(config)
}

/// A sysfs tree under `dir/root` with the tables that Linux lists of QEMU's `config`: all but the
/// RSDP, the RSDT, and the XSDT, which it doesn't list. The fixtures hold no DSDT or FACS.
pub fn machine(dir: &Path, config: &str) -> Vec<(String, Vec<u8>)> {
    let mut tables = Vec::new();
    for entry in fs::read_dir(fixtures(config)).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_str().unwrap().to_owned();
        let root = ["RSDP", "RSDT", "XSDT"].contains(&name.as_str());
        if path.extension().is_some_and(|e| e == "dat") && !root {
            let bytes = fs::read(&path).unwrap();
            file(&dir.join("root"), &format!("{TABLES}/{name}"), &bytes);
            tables.push((name, bytes));
        }
    }
    tables.sort();
    tables
}

/// A FACS of 64 bytes, with its flags.
fn facs(flags: u32) -> Vec<u8> {
    let mut facs = [&b"FACS"[..], &64u32.to_le_bytes(), &[0; 56]].concat();
    facs[20..24].copy_from_slice(&flags.to_le_bytes());
    facs
}

/// A table with this signature and body, whose header names hv's tests and whose checksum holds.
pub fn sdt(signature: &[u8; 4], body: &[u8]) -> Vec<u8> {
    let length = u32::try_from(36 + body.len()).unwrap().to_le_bytes();
    let header = [
        &signature[..],
        &length,
        &[2, 0],
        b"HVTESTHVTABLE ",
        &[0; 12],
    ];
    let mut table = [&header.concat()[..], body].concat();
    table[9] = (table.iter().fold(0u8, |sum, b| sum.wrapping_add(*b))).wrapping_neg();
    table
}

/// An SSDT without AML.
fn ssdt() -> Vec<u8> {
    sdt(b"SSDT", &[])
}

/// The record of the table in `file`.
fn record<'a>(acpi: &'a Value, file: &str) -> &'a Value {
    let tables = acpi["tables"].as_array().unwrap();
    tables.iter().find(|t| t["file"] == file).unwrap()
}

/// A WSMT with the protection flags `flags`.
pub fn wsmt(flags: u32) -> Vec<u8> {
    sdt(b"WSMT", &flags.to_le_bytes())
}

/// Every table goes to acpi/ as Linux gave it, the dynamic ones included, and acpi.json has the
/// fields that hv's checks read, as hv-acpi decodes them.
#[test]
fn records_every_table_and_what_hv_reads() {
    let dir = scratch("acpi");
    let mut tables = machine(&dir, "q35-iommu");
    let root = dir.join("root");
    file(&root, &format!("{TABLES}/FACS"), facs(1));
    // Linux numbers the tables where the firmware lists two.
    file(&root, &format!("{TABLES}/WSMT1"), wsmt(7));
    file(&root, &format!("{TABLES}/WSMT2"), wsmt(3));
    file(&root, &format!("{TABLES}/dynamic/SSDT1"), ssdt());
    file(&root, &format!("{TABLES}/data/BERT"), [0; 8]);
    collect(&ctx(&dir)).unwrap();
    tables.push(("FACS".to_owned(), facs(1)));
    tables.push(("WSMT1".to_owned(), wsmt(7)));
    tables.push(("WSMT2".to_owned(), wsmt(3)));
    tables.push(("dynamic/SSDT1".to_owned(), ssdt()));
    for (name, bytes) in &tables {
        let recorded = fs::read(dir.join(format!("out/acpi/{name}.bin"))).unwrap();
        assert_eq!(&recorded, bytes, "{name}");
    }
    assert!(!dir.join("out/acpi/data").exists());
    let acpi = json(&dir, "acpi.json");
    let files: Vec<_> = (acpi["tables"].as_array().unwrap().iter())
        .map(|t| t["file"].as_str().unwrap())
        .collect();
    let listed = [
        "APIC",
        "BGRT",
        "DMAR",
        "FACP",
        "FACS",
        "HPET",
        "MCFG",
        "WAET",
        "WSMT1",
        "WSMT2",
        "dynamic/SSDT1",
    ];
    assert_eq!(files, listed);
    let apic = record(&acpi, "APIC");
    assert_eq!(apic["oem_id"], "BOCHS");
    assert_eq!(apic["checksum_ok"], true);
    assert_eq!(record(&acpi, "dynamic/SSDT1")["oem_table_id"], "HVTABLE");
    assert_eq!(record(&acpi, "FACS")["checksum_ok"], Value::Null);
    let fadt = &acpi["fadt"];
    let pm1a = json!({
        "space_id": 1, "bit_width": 16, "bit_offset": 0, "access_size": 0, "address": "0x604",
    });
    assert_eq!(fadt["x_pm1a_cnt_blk"], pm1a);
    assert_eq!(fadt["pm1a_cnt_blk"], "0x604");
    assert_eq!(fadt["pm1_cnt_len"], 2);
    assert_eq!(fadt["smi_cmd"], "0x0");
    assert_eq!(fadt["hw_reduced"], false);
    assert_eq!(fadt["sleep_control_reg"], Value::Null);
    let facs = json!({"length": 64, "flags": "0x1", "s4bios_f": true});
    assert_eq!(acpi["facs"], facs);
    assert_eq!(acpi["wsmt"], json!([{"flags": "0x7"}, {"flags": "0x3"}]));
    let processor = |id: u32| json!({"x2apic": false, "uid": id, "apic_id": id, "enabled": true, "online_capable": false});
    let processors: Vec<_> = (0..4).map(processor).collect();
    assert_eq!(acpi["madt"]["processors"], json!(processors));
    fs::remove_dir_all(dir).unwrap();
}

/// A table that hv-acpi rejects is still recorded, with its bad checksum, and why.
#[test]
fn records_why_hv_acpi_rejects_a_table() {
    let dir = scratch("acpi-checksum");
    let tables = machine(&dir, "q35");
    let (_, fadt) = tables.iter().find(|(name, _)| name == "FACP").unwrap();
    let mut corrupt = fadt.clone();
    corrupt[9] = corrupt[9].wrapping_add(1);
    file(&dir.join("root"), &format!("{TABLES}/FACP"), &corrupt);
    collect(&ctx(&dir)).unwrap();
    let acpi = json(&dir, "acpi.json");
    assert_eq!(record(&acpi, "FACP")["checksum_ok"], false);
    assert_eq!(acpi["fadt"], json!({"error": "Checksum"}));
    assert_eq!(acpi["facs"], Value::Null);
    fs::remove_dir_all(dir).unwrap();
}

/// The MSDM's file keeps its header but not the product key, and its record says so, with the
/// checksum of the table that the firmware gave.
#[test]
fn keeps_the_product_key_out_of_the_records() {
    let dir = scratch("acpi-msdm");
    machine(&dir, "q35");
    let msdm = sdt(b"MSDM", b"ABCDE-FGHIJ-KLMNO-PQRST-UVWXY");
    file(&dir.join("root"), &format!("{TABLES}/MSDM"), &msdm);
    collect(&ctx(&dir)).unwrap();
    let recorded = fs::read(dir.join("out/acpi/MSDM.bin")).unwrap();
    assert_eq!((&recorded[..36], recorded.len()), (&msdm[..36], msdm.len()));
    assert!(recorded[36..].iter().all(|&b| b == 0));
    let acpi = json(&dir, "acpi.json");
    let redacted = &record(&acpi, "MSDM")["redacted"];
    assert_eq!(
        (redacted, &record(&acpi, "MSDM")["checksum_ok"]),
        (&json!(true), &json!(true))
    );
    assert_eq!(record(&acpi, "FACP")["redacted"], false);
    fs::remove_dir_all(dir).unwrap();
}

/// `table` gives the first table with a signature: the lone one, or instance 1 of several.
#[test]
fn finds_the_first_table_with_a_signature() {
    let dir = scratch("acpi-table");
    let root = dir.join("root");
    file(&root, &format!("{TABLES}/DMAR"), [1]);
    file(&root, &format!("{TABLES}/SSDT1"), [2]);
    file(&root, &format!("{TABLES}/SSDT2"), [3]);
    let ctx = ctx(&dir);
    assert_eq!(table(&ctx, b"DMAR").unwrap(), Some(vec![1]));
    assert_eq!(table(&ctx, b"SSDT").unwrap(), Some(vec![2]));
    assert_eq!(table(&ctx, b"HPET").unwrap(), None);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn fails_where_linux_lists_no_tables() {
    let dir = scratch("acpi-none");
    assert!(collect(&ctx(&dir)).is_err());
    fs::remove_dir_all(dir).unwrap();
}

/// q35's ACPI regions under OVMF: one with the tables, and the non-volatile storage that holds the
/// FACS.
pub const TABLES_REGION: (u64, u64, &str) = (0x7fb7_4000, 0x7fb7_f000, "ACPI Tables");
pub const NVS_REGION: (u64, u64, &str) = (0x7fbd_d000, 0x7fbe_0000, "ACPI Non-volatile Storage");

/// Where q35's MADT lies there, and where `vouch` puts a WSMT.
pub const MADT: u64 = 0x7fb7_8000;
pub const WSMT: u64 = 0x7fb7_b000;

/// Lists one more table in q35's XSDT under `dir`, after `firmware`: a WSMT with every flag that hv
/// needs, which QEMU's firmware doesn't have. The MADT that the XSDT lists is at `madt`.
pub fn vouch(dir: &Path, madt: u64) {
    let xsdt = fs::read(fixtures("q35").join("XSDT.dat")).unwrap();
    let mut entries = [&xsdt[36..], &WSMT.to_le_bytes()].concat();
    entries[8..16].copy_from_slice(&madt.to_le_bytes());
    poke(dir, WSMT, &wsmt(7));
    poke(dir, 0x7fb7_d0e8, &sdt(b"XSDT", &entries));
}

/// QEMU's `config` under `dir/root`, beyond the tables that Linux lists: UEFI's configuration table
/// with the RSDP, a memory map with RAM, `regions`, and MMIO, and physical memory with every
/// captured table at its address, and stand-ins for the DSDT and the FACS where the FADT points.
pub fn firmware(dir: &Path, config: &str, regions: &[(u64, u64, &str)]) {
    let root = dir.join("root");
    let addresses = fs::read_to_string(fixtures(config).join("addresses.txt")).unwrap();
    let mut placed = vec![(0x7fb7_a000, sdt(b"DSDT", &[])), (0x7fbd_d000, facs(0))];
    for line in addresses.lines() {
        let (signature, address) = line.split_once(" 0x").unwrap();
        let bytes = fs::read(fixtures(config).join(format!("{signature}.dat"))).unwrap();
        placed.push((u64::from_str_radix(address, 16).unwrap(), bytes));
        if signature == "RSDP" {
            file(
                &root,
                "/sys/firmware/efi/systab",
                format!("ACPI20=0x{address}\n"),
            );
        }
    }
    file(&root, "/dev/mem", b"");
    let mem = OpenOptions::new()
        .write(true)
        .open(sys::path(&root, "/dev/mem"));
    mem.unwrap().set_len(1 << 32).unwrap();
    for (address, bytes) in placed {
        poke(dir, address, &bytes);
    }
    let ram = (0, 0xa_0000, "System RAM");
    let mmio = (0xe000_0000, 0xf000_0000, "Reserved");
    let map = [&[ram][..], regions, &[mmio]].concat();
    for (index, (start, end, kind)) in map.into_iter().enumerate() {
        let entry = format!("/sys/firmware/memmap/{index}");
        file(&root, &format!("{entry}/start"), format!("{start:#x}\n"));
        file(&root, &format!("{entry}/end"), format!("{:#x}\n", end - 1));
        file(&root, &format!("{entry}/type"), format!("{kind}\n"));
    }
}

/// Writes `bytes` at `address` in the physical memory under `dir/root`.
pub fn poke(dir: &Path, address: u64, bytes: &[u8]) {
    let mem = OpenOptions::new()
        .write(true)
        .open(sys::path(&dir.join("root"), "/dev/mem"));
    mem.unwrap().write_all_at(bytes, address).unwrap();
}

/// The signatures and verdicts of the tables that the root table `root` lists, and the FADT's
/// targets' verdict.
fn listed(root: &Value) -> (Vec<(Value, Value)>, &Value) {
    let tables = root["tables"].as_array().unwrap();
    let fadt = tables.iter().find(|t| t["signature"] == "FACP").unwrap();
    let listed = (tables.iter())
        .map(|t| (t["signature"].clone(), t["verdict"].clone()))
        .collect();
    (listed, &fadt["targets"])
}

/// The probe finds the RSDP, the XSDT, and the RSDT where hv does, records them raw, and gives
/// hv-acpi's verdict on each of them and on each table that they list, in their order.
#[test]
fn locates_the_root_tables_as_hv_does() {
    let dir = scratch("acpi-roots");
    machine(&dir, "q35");
    firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION]);
    collect(&ctx(&dir)).unwrap();
    for name in ["RSDP", "XSDT", "RSDT"] {
        let recorded = fs::read(dir.join(format!("out/acpi/{name}.bin"))).unwrap();
        let captured = fs::read(fixtures("q35").join(format!("{name}.dat"))).unwrap();
        assert_eq!(recorded, captured, "{name}");
    }
    let acpi = json(&dir, "acpi.json");
    assert_eq!(
        acpi["rsdp"],
        json!({"address": "0x7fb7e014", "verdict": "ok"})
    );
    let regions = json!([
        {"start": "0x7fb74000", "end": "0x7fb7f000", "type": "ACPI Tables"},
        {"start": "0x7fbdd000", "end": "0x7fbe0000", "type": "ACPI Non-volatile Storage"},
    ]);
    assert_eq!(
        (&acpi["regions"], &acpi["regions_error"]),
        (&regions, &Value::Null)
    );
    let roots = acpi["roots"].as_array().unwrap();
    let signatures = ["FACP", "APIC", "HPET", "MCFG", "WAET", "BGRT"];
    let ok: Vec<_> = (signatures.iter())
        .map(|s| (json!(s), json!("ok")))
        .collect();
    for (root, (signature, address)) in roots
        .iter()
        .zip([("XSDT", "0x7fb7d0e8"), ("RSDT", "0x7fb7d074")])
    {
        assert_eq!(
            (&root["signature"], &root["address"]),
            (&json!(signature), &json!(address))
        );
        assert_eq!(root["verdict"], "ok");
        assert_eq!(listed(root), (ok.clone(), &json!("ok")), "{signature}");
    }
    assert_eq!(roots.len(), 2);
    fs::remove_dir_all(dir).unwrap();
}

/// A table outside the ACPI regions gets hv's refusal: here the BGRT, and the FACS that the FADT
/// points at.
#[test]
fn gives_hvs_verdict_on_tables_outside_the_regions() {
    let dir = scratch("acpi-outside");
    machine(&dir, "q35");
    let (_, end, kind) = TABLES_REGION;
    firmware(&dir, "q35", &[(0x7fb7_5000, end, kind)]);
    collect(&ctx(&dir)).unwrap();
    let acpi = json(&dir, "acpi.json");
    let (listed, targets) = listed(&acpi["roots"][0]);
    assert_eq!(listed[5], (Value::Null, json!("Address")));
    assert!(listed[..5].iter().all(|(_, verdict)| verdict == "ok"));
    assert_eq!(targets, "Address");
    fs::remove_dir_all(dir).unwrap();
}

/// Without /dev/mem or the memory map, the probe says why, and gives no verdicts rather than hv's
/// refusals; nor do the root dumps of an earlier run in the same `--out` survive.
#[test]
fn records_why_it_cant_read_the_regions() {
    let missing = [
        ("/dev/mem", "failed to open /dev/mem"),
        ("/sys/firmware/memmap", "/sys/firmware/memmap doesn't exist"),
    ];
    for (path, why) in missing {
        let dir = scratch("acpi-no-mem");
        machine(&dir, "q35");
        firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION]);
        collect(&ctx(&dir)).unwrap();
        let path = sys::path(&dir.join("root"), path);
        fs::remove_file(&path)
            .or_else(|_| fs::remove_dir_all(&path))
            .unwrap();
        collect(&ctx(&dir)).unwrap();
        let acpi = json(&dir, "acpi.json");
        let error = acpi["regions_error"].as_str().unwrap();
        assert!(error.starts_with(why), "{error}");
        let rsdp = json!({"address": "0x7fb7e014", "verdict": null});
        assert_eq!((&acpi["rsdp"], &acpi["roots"]), (&rsdp, &json!([])));
        assert!(!dir.join("out/acpi/RSDP.bin").exists());
        fs::remove_dir_all(dir).unwrap();
    }
}

/// The fixture's RSDP, pointing at an XSDT at `xsdt`.
pub fn rsdp_to(xsdt: u64) -> Vec<u8> {
    let mut rsdp = fs::read(fixtures("q35").join("RSDP.dat")).unwrap();
    rsdp[24..32].copy_from_slice(&xsdt.to_le_bytes());
    rsdp[32] = 0;
    rsdp[32] = (rsdp.iter().fold(0u8, |sum, b| sum.wrapping_add(*b))).wrapping_neg();
    rsdp
}

/// No record holds the MSDM's product key, wherever a pointer or a root table's length leads: the
/// probe records a root structure only if hv-acpi takes it for what it's named after, and a root
/// table only if no MSDM starts in it past its header.
#[test]
fn keeps_the_product_key_out_of_the_root_dumps() {
    let key = b"BCDFG-HJKMP-QRTVW-XY234-6789B";
    let msdm = sdt(b"MSDM", key);
    // Past the XSDT, which ends at 0x7fb7d13c, in the tables region.
    let at = 0x7fb7_d140;
    let (rsdp, xsdt) = (0x7fb7_e014, 0x7fb7_d0e8);
    let fixture = fs::read(fixtures("q35").join("XSDT.dat")).unwrap();
    // The XSDT with its length running over the MSDM: 339 bytes, whose length field sums as the
    // XSDT's 84 does, so that it still sums to zero, or 340, so that it doesn't.
    let overrun = |length: u32| {
        let mut table = fixture.clone();
        table[4..8].copy_from_slice(&length.to_le_bytes());
        table
    };
    // A valid XSDT whose OEM table ID, in its header, names no MSDM.
    let mut named = fixture.clone();
    named[16..24].copy_from_slice(b"MSDMTEST");
    named[9] = 0;
    named[9] = (named.iter().fold(0u8, |sum, b| sum.wrapping_add(*b))).wrapping_neg();
    // acpi.json and XSDT.bin, with `pokes` in physical memory, and ACPI20 at `acpi20`.
    let record = |pokes: &[(u64, &[u8])], acpi20: Option<u64>| {
        let dir = scratch("acpi-root-msdm");
        machine(&dir, "q35");
        firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION]);
        for &(address, bytes) in [(at, &msdm[..])].iter().chain(pokes) {
            poke(&dir, address, bytes);
        }
        if let Some(address) = acpi20 {
            let systab = format!("ACPI20={address:#x}\n");
            file(&dir.join("root"), "/sys/firmware/efi/systab", systab);
        }
        collect(&ctx(&dir)).unwrap();
        let records = fs::read_dir(dir.join("out/acpi")).unwrap();
        let records = records.map(|entry| entry.unwrap().path());
        for path in records.chain([dir.join("out/acpi.json")]) {
            let bytes = fs::read(&path).unwrap();
            assert!(!bytes.windows(key.len()).any(|w| w == key), "{path:?}");
        }
        let found = (
            json(&dir, "acpi.json"),
            fs::read(dir.join("out/acpi/XSDT.bin")).ok(),
        );
        fs::remove_dir_all(dir).unwrap();
        found
    };
    let verdict = |acpi: &Value| acpi["roots"][0]["verdict"].clone();
    let (acpi, dump) = record(&[(rsdp, &rsdp_to(at)[..])], None);
    assert_eq!((verdict(&acpi), dump), (json!("Signature"), None));
    let (acpi, dump) = record(&[(rsdp, &rsdp_to(at + 36)[..])], None);
    assert_eq!((verdict(&acpi), dump), (json!("Truncated"), None));
    let (acpi, _) = record(&[], Some(at + 36));
    let refused = (&json!("Signature"), &json!([]));
    assert_eq!((&acpi["rsdp"]["verdict"], &acpi["roots"]), refused);
    let (acpi, dump) = record(&[(xsdt, &overrun(340)[..])], None);
    assert_eq!((verdict(&acpi), dump), (json!("Checksum"), None));
    // hv-acpi takes this XSDT, whose entries would spell the MSDM's body out.
    let (acpi, dump) = record(&[(xsdt, &overrun(339)[..])], None);
    let root = &acpi["roots"][0];
    assert_eq!(verdict(&acpi), "ok");
    let redacted = (&json!(true), &json!([]), None);
    assert_eq!((&root["redacted"], &root["tables"], dump), redacted);
    // An XSDT at 0x7fb7d400 whose entries point into the key, four characters apart.
    let entries: Vec<u8> = (0..8)
        .flat_map(|i| (at + 36 + 4 * i).to_le_bytes())
        .collect();
    let (pointing, to) = (sdt(b"XSDT", &entries), rsdp_to(0x7fb7_d400));
    let (acpi, _) = record(&[(0x7fb7_d400, &pointing[..]), (rsdp, &to[..])], None);
    let tables = acpi["roots"][0]["tables"].as_array().unwrap();
    assert!(tables.len() == 8 && tables.iter().all(|t| t["signature"].is_null()));
    let (acpi, dump) = record(&[(xsdt, &named[..])], None);
    assert_eq!(acpi["roots"][0]["tables"].as_array().unwrap().len(), 6);
    assert_eq!(dump, Some(named));
}

/// A root table's entries past `MAX_LISTED` count, but get no record.
#[test]
fn records_the_first_tables_of_a_long_root_table() {
    let dir = scratch("acpi-long-root");
    machine(&dir, "q35");
    firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION]);
    let entries: Vec<u8> = (0..=MAX_LISTED)
        .flat_map(|_| 0x7fb7_9000u64.to_le_bytes())
        .collect();
    poke(&dir, 0x7fb7_a800, &sdt(b"XSDT", &entries));
    poke(&dir, 0x7fb7_e014, &rsdp_to(0x7fb7_a800));
    collect(&ctx(&dir)).unwrap();
    let root = &json(&dir, "acpi.json")["roots"][0];
    assert_eq!(root["entries"], MAX_LISTED + 1);
    assert_eq!(root["tables"].as_array().unwrap().len(), MAX_LISTED);
    fs::remove_dir_all(dir).unwrap();
}

/// A memory map range that ends before it starts is an error.
#[test]
fn refuses_a_region_that_ends_before_it_starts() {
    let dir = scratch("acpi-backwards");
    machine(&dir, "q35");
    firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION]);
    file(&dir.join("root"), "/sys/firmware/memmap/1/end", "0x1000\n");
    let error = format!("{:#}", collect(&ctx(&dir)).unwrap_err());
    assert!(
        error.contains("ends at 0x1000, before its start, 0x7fb74000"),
        "{error}"
    );
    fs::remove_dir_all(dir).unwrap();
}
