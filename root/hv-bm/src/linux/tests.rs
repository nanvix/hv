// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Params, mounted, oneshot, reason, upload_url};
use crate::plan::Stage;

#[test]
fn the_command_line_says_what_the_boot_is() {
    let native =
        "BOOT_IMAGE=vmlinuz root=PARTUUID=0 ro hv.bm.stage=native iomem=relaxed hv.bm.seq=0007";
    assert_eq!(
        Params::parse(native).unwrap(),
        Params {
            stage: Stage::Native,
            variant: None,
            seq: Some(7),
        }
    );
    // Without hvloader's directory, there's no hv.bm.seq. The last of a repeated parameter counts.
    let hv = "hv.bm.stage=native hv.bm.stage=hv hv.bm.variant=release hv.bm.stagex=native";
    assert_eq!(
        Params::parse(hv).unwrap(),
        Params {
            stage: Stage::Hv,
            variant: Some("release".to_owned()),
            seq: None,
        }
    );
    for (cmdline, error) in [
        ("ro quiet", "hv.bm.stage is None"),
        ("hv.bm.stage=probe", "hv.bm.stage is Some(\"probe\")"),
        ("hv.bm.stage=hv", "no hv.bm.variant"),
        (
            "hv.bm.stage=native hv.bm.variant=release",
            "a native boot has",
        ),
        ("hv.bm.stage=native hv.bm.seq=x", "hv.bm.seq is \"x\""),
    ] {
        let message = format!("{:#}", Params::parse(cmdline).unwrap_err());
        assert!(message.contains(error), "{cmdline:?}: {message}");
    }
}

#[test]
fn mounts_are_found_by_their_mount_point() {
    let mountinfo = "\
        23 1 8:2 / / rw,relatime shared:1 - ext4 /dev/sda2 rw\n\
        61 23 8:4 / /run/hv-stick/results rw,nosuid shared:30 - vfat /dev/sda4 rw,flush\n";
    assert!(mounted(mountinfo, "/run/hv-stick/results"));
    assert!(mounted(mountinfo, "/"));
    assert!(!mounted(mountinfo, "/run/hv-stick"));
    assert!(!mounted(mountinfo, "/dev/sda4"));
}

#[test]
fn a_failed_tests_reason_is_its_last_line() {
    let output = b"checking 4 CPUs\nFAIL: CPU 2 is offline  \n\n";
    assert_eq!(reason(output).as_deref(), Some("FAIL: CPU 2 is offline"));
    assert_eq!(reason(&[b'x'; 300]).unwrap().len(), 200);
    assert_eq!(reason(b" \n"), None);
}

#[test]
fn the_one_shot_names_the_next_boot() {
    assert_eq!(oneshot(Stage::Native, None, false), "native\n");
    assert_eq!(oneshot(Stage::Hv, Some("release"), false), "hv release\n");
    assert_eq!(
        oneshot(Stage::Hv, Some("test-crash"), true),
        "hv test-crash fresh\n"
    );
}

#[test]
fn uploads_go_to_the_directory_url_with_its_query() {
    let base = "https://lab.blob.core.windows.net/runs/lab-a?sv=2025-01-05&sp=cw&sig=a%2Bb%3D\n";
    assert_eq!(
        upload_url(base, "lab-a.tar.gz").unwrap(),
        "https://lab.blob.core.windows.net/runs/lab-a/lab-a.tar.gz?sv=2025-01-05&sp=cw&sig=a%2Bb%3D"
    );
    assert_eq!(
        upload_url("https://lab.example/runs/", "lab-a.sha256").unwrap(),
        "https://lab.example/runs/lab-a.sha256"
    );
    for (base, error) in [
        ("http://lab.example/runs?sig=x", "https://"),
        ("https://lab.example/runs?sig=\"x", "a quote"),
        ("https://lab.example/a b?sig=x", "a space"),
    ] {
        let message = upload_url(base, "lab-a.tar.gz").unwrap_err().to_string();
        assert!(message.contains(error), "{base:?}: {message}");
        // The URL carries a write token, which no error shows.
        assert!(!message.contains("sig="), "{message}");
    }
}
