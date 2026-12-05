use std::fs::{self, File, OpenOptions};
use std::io::{Cursor, Read, Write};
use std::{env, process};

use fatfs::{FatType, FileSystem, FsOptions};

use super::{
    Bounded, CHILD, MIN_RESULTS, RESULTS, Window, base64, copy_results, hv_toml, partition_guid,
    plain_name, public_key, public_keys, update_key, usb_disk, write_esp_disk,
};
use crate::gpt::{self, BASIC_DATA, BLOCK, ESP, LINUX_DATA, Partition};

const MIB: usize = 1 << 20;

#[test]
fn the_usb_hv_toml_boots_the_root_without_development_settings() {
    let cmdline = r#"root=PARTUUID=0f1e ro console=tty0 hv.test="a \b""#;
    let toml = hv_toml(cmdline).unwrap();
    let config = hvloader_core::config::parse(&toml).unwrap();
    assert_eq!(config.hv.image, r"\EFI\hv\hv.elf");
    assert_eq!(config.root.kernel, r"\EFI\hv\vmlinuz");
    assert_eq!(
        config.root.initrd.as_deref(),
        Some(r"\EFI\hv\initramfs.img")
    );
    assert_eq!(config.root.cmdline, cmdline);
    // Development-only settings, such as VT-d's catch-all override, are named unsafe_*.
    assert!(!toml.contains("unsafe"), "{toml}");
}

/// A disk with a partition of each of `kinds`, holding the matching `contents`. Partition `i` has
/// `i + 1` in each byte of its GUID and name, and as its attributes.
fn disk(kinds: &[[u8; 16]], contents: &[Vec<u8>]) -> (Vec<u8>, Vec<Partition>) {
    let sizes: Vec<_> = contents.iter().map(|data| data.len() as u64).collect();
    let (extents, blocks) = gpt::layout(&sizes);
    let partitions: Vec<_> = kinds
        .iter()
        .zip(extents)
        .zip(1..)
        .map(|((&kind, (first_lba, last_lba)), id)| Partition {
            kind,
            guid: [id; 16],
            first_lba,
            last_lba,
            attributes: u64::from(id),
            name: [id; 72],
        })
        .collect();
    let (start, end) = gpt::tables([9; 16], &partitions, blocks).unwrap();
    let mut disk = vec![0; (blocks * BLOCK) as usize];
    disk[..start.len()].copy_from_slice(&start);
    let at = disk.len() - end.len();
    disk[at..].copy_from_slice(&end);
    for (partition, data) in partitions.iter().zip(contents) {
        let at = partition.offset() as usize;
        disk[at..at + data.len()].copy_from_slice(data);
    }
    (disk, partitions)
}

/// The USB image of `root`, with `esp` and `child`, if any, and the smallest HVRESULTS.
fn usb(root: &[u8], esp: &[u8], child: Option<&[u8]>) -> anyhow::Result<Vec<u8>> {
    let mut usb = Cursor::new(Vec::new());
    let mut child = child.map(Cursor::new);
    usb_disk(
        &mut usb,
        esp,
        &mut Cursor::new(root),
        child.as_mut(),
        MIN_RESULTS,
    )?;
    Ok(usb.into_inner())
}

#[test]
fn usb_disks_replace_the_esp_and_keep_the_other_partitions() {
    // An ESP between two partitions; the last one has a MiB of zeros inside.
    let root_fs = [vec![0x22; MIB], vec![0; MIB], vec![0x33; MIB]].concat();
    let contents = [vec![0x44; BLOCK as usize], vec![0x11; MIB], root_fs];
    let (root, old) = disk(&[[0x0b; 16], ESP, [0x4f; 16]], &contents);
    let esp = vec![0x55; 3 * MIB];
    let usb = usb(&root, &esp, None).unwrap();
    let table = gpt::read(&mut Cursor::new(&usb)).unwrap();
    assert_eq!(table.disk_guid, [9; 16]);
    // HVRESULTS follows them.
    assert_eq!(table.partitions.len(), old.len() + 1);
    for (index, (old, new)) in old.iter().zip(&table.partitions).enumerate() {
        let data = if old.kind == ESP {
            &esp
        } else {
            &contents[index]
        };
        assert_eq!(
            (new.kind, new.guid, new.name, new.attributes),
            (old.kind, old.guid, old.name, old.attributes)
        );
        assert_eq!(new.size(), data.len() as u64, "partition {index}");
        let at = new.offset() as usize;
        assert!(usb[at..at + data.len()] == data[..], "partition {index}");
    }
    assert!(usb.len().is_multiple_of(MIB));
}

/// `name` in UTF-16LE, as a GPT entry holds it.
fn utf16(name: &str) -> [u8; 72] {
    let mut bytes = [0; 72];
    for (index, unit) in name.encode_utf16().enumerate() {
        bytes[2 * index..2 * index + 2].copy_from_slice(&unit.to_le_bytes());
    }
    bytes
}

#[test]
fn usb_disks_add_the_childs_disk_and_an_empty_results_volume() {
    let (root, old) = disk(&[ESP, [0x4f; 16]], &[vec![1; MIB], vec![2; MIB]]);
    // A MiB of zeros between the child's data, which the copy seeks over.
    let child = [vec![0x66; MIB], vec![0; MIB], vec![0x77; BLOCK as usize]].concat();
    let usb = usb(&root, &vec![0x55; MIB], Some(&child)).unwrap();
    let table = gpt::read(&mut Cursor::new(&usb)).unwrap();
    let [.., hvchild, results] = &table.partitions[..] else {
        panic!("the disk has {} partitions", table.partitions.len());
    };
    assert_eq!(table.partitions.len(), old.len() + 2);
    assert_eq!(
        (hvchild.kind, hvchild.name, hvchild.attributes),
        (LINUX_DATA, utf16("HVCHILD"), 0)
    );
    assert_eq!(
        (results.kind, results.name, results.attributes),
        (BASIC_DATA, utf16("HVRESULTS"), 0)
    );
    let at = hvchild.offset() as usize;
    assert_eq!(hvchild.size(), child.len() as u64);
    assert!(usb[at..at + child.len()] == child[..]);
    // Version 8 UUIDs of the disk's GUID: each image's are its own.
    for (partition, name) in [(hvchild, CHILD), (results, RESULTS)] {
        assert_eq!(partition.guid, partition_guid(&[9; 16], name));
        assert_ne!(partition.guid, partition_guid(&[8; 16], name));
        assert_eq!((partition.guid[7] >> 4, partition.guid[8] >> 6), (8, 0b10));
    }
    assert_ne!(hvchild.guid, results.guid);
    assert_eq!(results.size(), MIN_RESULTS);
    let at = results.offset() as usize;
    let volume = usb[at..at + MIN_RESULTS as usize].to_vec();
    let fs = FileSystem::new(Cursor::new(volume), FsOptions::new()).unwrap();
    assert_eq!(fs.fat_type(), FatType::Fat32);
    assert_eq!(fs.volume_label(), "HVRESULTS");
    let label = fs.read_volume_label_from_root_dir().unwrap();
    assert_eq!(label.as_deref(), Some("HVRESULTS"));
    let (id, _) = results.guid.split_first_chunk().unwrap();
    assert_eq!(fs.volume_id(), u32::from_le_bytes(*id));
    assert_eq!(fs.root_dir().iter().count(), 0);
}

#[test]
fn scenario_disks_hold_the_esp_then_hvresults_whose_files_copy_out() {
    let dir = env::temp_dir().join(format!("hv-xtask-esp-disk-{}", process::id()));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join("disk.img");
    let esp = vec![0x55; MIB];
    write_esp_disk(&path, &esp).unwrap();
    let table = gpt::read(&mut File::open(&path).unwrap()).unwrap();
    let [first, results] = &table.partitions[..] else {
        panic!("the disk has {} partitions", table.partitions.len());
    };
    assert_eq!((first.kind, first.size()), (ESP, MIB as u64));
    assert_eq!(
        (results.kind, results.name),
        (BASIC_DATA, utf16("HVRESULTS"))
    );
    assert_eq!(results.size(), MIN_RESULTS);
    let disk = fs::read(&path).unwrap();
    let at = first.offset() as usize;
    assert!(disk[at..at + MIB] == esp[..]);
    // What hvloader writes there.
    let mut disk = OpenOptions::new()
        .read(true)
        .write(true)
        .open(&path)
        .unwrap();
    let volume = Window {
        disk: &mut disk,
        offset: results.offset(),
        size: results.size(),
        position: 0,
    };
    let volume = FileSystem::new(volume, FsOptions::new()).unwrap();
    assert_eq!(
        volume.read_volume_label_from_root_dir().unwrap().as_deref(),
        Some("HVRESULTS")
    );
    {
        let boot = volume
            .root_dir()
            .create_dir("boot")
            .unwrap()
            .create_dir("0000")
            .unwrap();
        boot.create_file("hvloader.log")
            .unwrap()
            .write_all(b"hvloader: a line\n")
            .unwrap();
    }
    drop(volume);
    let copy = dir.join("HVRESULTS");
    copy_results(&path, &copy).unwrap();
    let log = fs::read(copy.join("boot").join("0000").join("hvloader.log")).unwrap();
    fs::remove_dir_all(&dir).ok();
    assert_eq!(log, b"hvloader: a line\n");
}

#[test]
fn hvresults_copies_only_entries_with_plain_names() {
    for name in ["prevlog.bin", "0000", "hvloader.log.tmp"] {
        assert_eq!(plain_name(name).unwrap(), name);
    }
    for name in ["", ".", "..", "../hv.log", "boot/0000", "/hv.log", "boot/."] {
        assert!(plain_name(name).is_err(), "{name:?}");
    }
}

#[test]
fn hvresults_copies_fail_on_a_file_that_its_chain_cuts_short() {
    let dir = env::temp_dir().join(format!("hv-xtask-cut-results-{}", process::id()));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join("disk.img");
    write_esp_disk(&path, &vec![0x55; MIB]).unwrap();
    let table = gpt::read(&mut File::open(&path).unwrap()).unwrap();
    let results = &table.partitions[1];
    {
        let mut disk = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&path)
            .unwrap();
        let volume = Window {
            disk: &mut disk,
            offset: results.offset(),
            size: results.size(),
            position: 0,
        };
        let volume = FileSystem::new(volume, FsOptions::new()).unwrap();
        let mut file = volume.root_dir().create_file("A.BIN").unwrap();
        file.write_all(&[1; 100]).unwrap();
    }
    // The file's directory entry says that it has 1 MiB, past the end of its one cluster.
    let mut image = fs::read(&path).unwrap();
    let base = results.offset() as usize;
    let name = image[base..]
        .windows(11)
        .position(|name| name == b"A       BIN");
    let size = base + name.unwrap() + 28;
    image[size..size + 4].copy_from_slice(&(MIB as u32).to_le_bytes());
    fs::write(&path, &image).unwrap();
    let copied = copy_results(&path, &dir.join("HVRESULTS"));
    fs::remove_dir_all(&dir).ok();
    let error = format!("{:#}", copied.unwrap_err());
    assert!(error.contains("could be read"), "{error}");
}

#[test]
fn bounded_volumes_fail_the_reads_past_their_bound() {
    let mut volume = Bounded {
        volume: Cursor::new(vec![7; 64]),
        left: 48,
    };
    let mut buffer = [0; 32];
    assert_eq!(volume.read(&mut buffer).unwrap(), 32);
    let error = volume.read(&mut buffer).unwrap_err();
    assert!(error.to_string().contains("loops"), "{error}");
}

#[test]
fn usb_disks_need_a_results_volume_of_whole_mib_and_a_childs_disk_of_whole_blocks() {
    let (root, _) = disk(&[ESP, [0x4f; 16]], &[vec![1; MIB], vec![2; MIB]]);
    let esp = vec![0x55; MIB];
    for (child, results, expected) in [
        (None, MIN_RESULTS - (1 << 20), "at least 64 MiB"),
        (None, MIN_RESULTS + BLOCK, "a whole number of MiB"),
        (
            Some(vec![6; MIB + 1]),
            MIN_RESULTS,
            "whole number of blocks",
        ),
    ] {
        let mut child = child.map(Cursor::new);
        let mut usb = Cursor::new(Vec::new());
        let written = usb_disk(
            &mut usb,
            &esp,
            &mut Cursor::new(&root),
            child.as_mut(),
            results,
        );
        let error = written.unwrap_err().to_string();
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn usb_disks_need_a_root_disk_with_one_esp() {
    let esp = vec![0x55; MIB];
    for kinds in [[[0x4f; 16], [0x4f; 16]], [ESP, ESP]] {
        let (root, _) = disk(&kinds, &[vec![1; MIB], vec![2; MIB]]);
        let error = usb(&root, &esp, None).unwrap_err().to_string();
        assert!(error.contains("one ESP"), "{error}");
    }
}

#[test]
fn ssh_keys_are_public_openssh_keys_that_sshd_takes() {
    let ed25519 = "ssh-ed25519 \
        AAAAC3NzaC1lZDI1NTE5AAAAIHyiQKw+t6oQc7bRv5X4rUqzti68kcGjpC1aFMlV6Zef lab@host";
    let ecdsa = "ecdsa-sha2-nistp256 AAAAE2VjZHNhLXNoYTItbmlzdHAyNTYAAAAIbmlzdHAyNTYAAABBBDc2Q53TfKYa\
        QtXbqsWHxCF20pl5fv5nVEVLfIsKJPN8AHBO53YBpP5WbfAZLaU4469Zip+JBZQsN9HMy8L+cm0=";
    let text = format!(
        "# the lab's keys; keep each PRIVATE KEY on its client\n{ed25519}\r\n\n  {ecdsa}  \n"
    );
    assert_eq!(public_keys(&text).unwrap(), format!("{ed25519}\n{ecdsa}\n"));
    let error = |text: &str| public_keys(text).unwrap_err().to_string();
    let private = "-----BEGIN OPENSSH PRIVATE KEY-----\nb3BlbnNzaC1rZXktdjEAAAAA\n";
    assert!(error(private).contains("private key"), "{}", error(private));
    assert!(error("-----BEGIN RSA PRIVATE KEY-----\nMIIE\n").contains("private key"));
    assert!(error("\n# none\n").contains("no public key"));
    assert!(error(&format!("{ed25519}\nssh-rsa\n")).contains("line 2"));
    let blob = ed25519.split(' ').nth(1).unwrap();
    for line in [
        "ssh-ed25519 ====".to_owned(),
        "ssh-not-a-key AAAA".to_owned(),
        // The blob says Ed25519.
        format!("ssh-rsa {blob}"),
        // The blob ends inside the key.
        format!("ssh-ed25519 {}", &blob[..blob.len() - 4]),
        format!("ssh-ed25519 {}$", &blob[..blob.len() - 1]),
        // Framed, but with an empty key.
        "ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAAA==".to_owned(),
    ] {
        assert!(error(&line).contains("line 1"), "{line}: {}", error(&line));
    }
}

#[test]
fn base64_decodes_padded_text_only() {
    assert_eq!(base64("QUJD").unwrap(), b"ABC");
    assert_eq!(base64("QUI=").unwrap(), b"AB");
    assert_eq!(base64("QQ==").unwrap(), b"A");
    for text in ["", "QUJ", "Q===", "QQ==QUJD", "QU=D", "QUJ*"] {
        assert!(base64(text).is_none(), "{text:?}");
    }
}

#[test]
fn keys_hold_their_types_fields() {
    let ed25519 = [7; 32];
    // Points of the right size and form, not on their curves: public_key checks only the structure.
    let point = |size: usize| [vec![4], vec![1; 2 * size]].concat();
    let (p256, p384) = (point(32), point(48));
    assert!(public_key("ssh-ed25519", &[&ed25519]));
    assert!(!public_key("ssh-ed25519", &[&ed25519[1..]]));
    assert!(!public_key("ssh-ed25519", &[]));
    assert!(public_key("ecdsa-sha2-nistp384", &[b"nistp384", &p384]));
    assert!(!public_key("ecdsa-sha2-nistp384", &[b"nistp256", &p256]));
    assert!(!public_key(
        "ecdsa-sha2-nistp256",
        &[b"nistp256", &p256[1..]]
    ));
    // 1024 bits, after the sign byte that keeps the mpint positive.
    let modulus = [vec![0], vec![0xc5; 128]].concat();
    let exponent = [1, 0, 1];
    assert!(public_key("ssh-rsa", &[&exponent, &modulus]));
    assert!(!public_key("ssh-rsa", &[&exponent, &modulus[..64]]));
    assert!(!public_key("ssh-rsa", &[&exponent, &modulus[1..]]));
    assert!(public_key(
        "sk-ssh-ed25519@openssh.com",
        &[&ed25519, b"ssh:"]
    ));
    assert!(!public_key("sk-ssh-ed25519@openssh.com", &[&ed25519, b""]));
    assert!(!public_key("ssh-dss", &[&exponent, &modulus]));
}

#[test]
fn an_update_key_is_one_ed25519_public_key() {
    let ed25519 = "ssh-ed25519 \
        AAAAC3NzaC1lZDI1NTE5AAAAIHyiQKw+t6oQc7bRv5X4rUqzti68kcGjpC1aFMlV6Zef lab@host";
    assert_eq!(
        update_key(&format!("{ed25519}\r\n")).unwrap(),
        format!("{ed25519}\n")
    );
    assert!(update_key(&format!("{ed25519}\n{ed25519}\n")).is_err());
    // A tab between the fields, which OpenSSH takes too.
    let tabbed = ed25519.replace(' ', "\t");
    assert_eq!(update_key(&tabbed).unwrap(), format!("{tabbed}\n"));
    let ecdsa = "ecdsa-sha2-nistp256 AAAAE2VjZHNhLXNoYTItbmlzdHAyNTYAAAAIbmlzdHAyNTYAAABBBDc2Q53TfKYa\
        QtXbqsWHxCF20pl5fv5nVEVLfIsKJPN8AHBO53YBpP5WbfAZLaU4469Zip+JBZQsN9HMy8L+cm0=";
    assert!(update_key(ecdsa).is_err());
}
