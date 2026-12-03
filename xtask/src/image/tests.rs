use std::io::Cursor;

use super::{base64, hv_toml, public_key, public_keys, usb_disk};
use crate::gpt::{self, BLOCK, ESP, Partition};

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

#[test]
fn usb_disks_replace_the_esp_and_keep_the_other_partitions() {
    // An ESP between two partitions; the last one has a MiB of zeros inside.
    let root_fs = [vec![0x22; MIB], vec![0; MIB], vec![0x33; MIB]].concat();
    let contents = [vec![0x44; BLOCK as usize], vec![0x11; MIB], root_fs];
    let (root, old) = disk(&[[0x0b; 16], ESP, [0x4f; 16]], &contents);
    let esp = vec![0x55; 3 * MIB];
    let mut usb = Cursor::new(Vec::new());
    usb_disk(&mut usb, &esp, &mut Cursor::new(&root)).unwrap();
    let usb = usb.into_inner();
    let table = gpt::read(&mut Cursor::new(&usb)).unwrap();
    assert_eq!(table.disk_guid, [9; 16]);
    assert_eq!(table.partitions.len(), old.len());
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

#[test]
fn usb_disks_need_a_root_disk_with_one_esp() {
    let esp = vec![0x55; MIB];
    for kinds in [[[0x4f; 16], [0x4f; 16]], [ESP, ESP]] {
        let (root, _) = disk(&kinds, &[vec![1; MIB], vec![2; MIB]]);
        let error = usb_disk(&mut Cursor::new(Vec::new()), &esp, &mut Cursor::new(&root));
        let error = error.unwrap_err().to_string();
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
