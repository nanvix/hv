// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The self-update's commit and its recovery, and its check of a new run, on a stick of the test's
//! own, in a scratch directory of Cargo's target directory.

use std::fs;
use std::path::{Path, PathBuf};

use hv_bm::linux::wired_nics;
use hv_bm::plan::Plan;
use hv_bm::state::State;
use hv_bm::update::{Stick, commit, new_run, recover, staging};

/// An empty stick of the test's own: its HVRESULTS, and its ESP, with the variant `release`.
fn volumes(test: &str) -> (PathBuf, PathBuf) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("hv-bm-update")
        .join(test);
    fs::remove_dir_all(&dir).ok();
    let (results, esp) = (dir.join("results"), dir.join("esp"));
    fs::create_dir_all(&results).unwrap();
    fs::create_dir_all(esp.join("EFI/hv/v/release")).unwrap();
    (results, esp)
}

/// Stages `data` for the file at `path`, as an update's download does.
fn stage(path: &Path, data: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(staging(path), data).unwrap();
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap()
}

#[test]
fn a_commit_puts_the_staged_files_in_place() {
    let (results, esp) = volumes("commit");
    let stick = Stick {
        results: &results,
        esp: &esp,
    };
    let (elf, crash) = (
        stick.target("EFI/hv/v/release/hv.elf"),
        stick.target("EFI/hv/v/test-crash/hv.toml"),
    );
    let plan = stick.target("plan.toml");
    assert_eq!(plan, results.join("plan.toml"));
    fs::write(&elf, "old").unwrap();
    fs::write(&plan, "old plan").unwrap();
    stage(&elf, "new");
    stage(&crash, "crash");
    stage(&plan, "new plan");
    stage(&results.join("manifest.toml"), "manifest");
    commit(&stick, "lab-a-002").unwrap();
    assert_eq!(read(&elf), "new");
    assert_eq!(read(&crash), "crash");
    assert_eq!(read(&plan), "new plan");
    assert_eq!(read(&results.join("manifest.toml")), "manifest");
    for path in [&elf, &crash, &plan] {
        assert!(!staging(path).exists(), "{}", path.display());
    }
    assert!(!results.join("update.commit").exists());
}

#[test]
fn recovery_finishes_a_marked_commit_or_drops_a_download() {
    let (results, esp) = volumes("recover");
    let stick = Stick {
        results: &results,
        esp: &esp,
    };
    let (elf, toml) = (
        stick.target("EFI/hv/v/release/hv.elf"),
        stick.target("EFI/hv/v/release/hv.toml"),
    );
    let plan = stick.target("plan.toml");
    fs::write(&plan, "old plan").unwrap();
    // A reset cut a commit short, once it had marked it and renamed hv.elf.
    fs::write(&elf, "new").unwrap();
    stage(&toml, "new toml");
    stage(&plan, "new plan");
    fs::write(results.join("update.commit"), "lab-a-002\n").unwrap();
    recover(&stick).unwrap();
    assert_eq!(
        (read(&elf), read(&toml), read(&plan)),
        (
            "new".to_owned(),
            "new toml".to_owned(),
            "new plan".to_owned()
        )
    );
    assert!(!results.join("update.commit").exists());
    assert!(!staging(&toml).exists() && !staging(&plan).exists());
    // Without the mark, the staged files are a download's that didn't finish, and nothing changes.
    stage(&elf, "partial");
    stage(&plan, "next plan");
    recover(&stick).unwrap();
    assert_eq!(
        (read(&elf), read(&plan)),
        ("new".to_owned(), "new plan".to_owned())
    );
    assert!(!staging(&elf).exists() && !staging(&plan).exists());
    // A file among the variants' directories is no variant, and holds nothing to recover.
    fs::write(esp.join("EFI/hv/v/notes.txt"), "notes").unwrap();
    recover(&stick).unwrap();
    // A stick with nothing staged, and without variants, has nothing to recover.
    let (results, esp) = volumes("recover-empty");
    fs::remove_dir_all(esp.join("EFI")).unwrap();
    let empty = Stick {
        results: &results,
        esp: &esp,
    };
    recover(&empty).unwrap();
}

#[test]
fn only_a_run_new_to_the_stick_is_an_update() {
    let (results, _) = volumes("new-run");
    let plan = r#"format = 1
run = "lab-a-001"
budget_minutes = 60
max_boots = 8

[[step]]
name = "probe"
stage = "native"
timeout_minutes = 10
"#;
    let plan = Plan::parse(plan).unwrap();
    let state = State::new("lab-a-000", 0);
    let new = |run| new_run(run, &plan, Some(&state), &results).unwrap();
    assert!(!new("lab-a-001"));
    assert!(!new("lab-a-000"));
    assert!(new("lab-a-002"));
    // Archived runs aren't new either, even while their archive is partial.
    fs::create_dir_all(results.join("runs/lab-a-002/boot")).unwrap();
    fs::create_dir_all(results.join("runs/lab-a-003.partial/boot")).unwrap();
    assert!(!new("lab-a-002"));
    assert!(!new("lab-a-003"));
    assert!(new("lab-a-004"));
    // FAT compares names without regard to case, and so does the check.
    fs::create_dir_all(results.join("runs/LAB-A-005/boot")).unwrap();
    fs::create_dir_all(results.join("runs/Lab-A-006.PARTIAL/boot")).unwrap();
    assert!(!new("lab-a-005"));
    assert!(!new("lab-a-006"));
}

/// Whether the host has OpenSSH's ssh-keygen, which signs updates and checks them.
#[cfg(unix)]
fn has_keygen() -> bool {
    std::process::Command::new("ssh-keygen")
        .arg("-?")
        .output()
        .is_ok()
}

/// Runs ssh-keygen with `args` in `dir`.
#[cfg(unix)]
fn keygen(dir: &Path, args: &[&str]) {
    let status = (std::process::Command::new("ssh-keygen")
        .args(args)
        .current_dir(dir))
    .status();
    assert!(status.unwrap().success(), "ssh-keygen {args:?}");
}

/// Makes a key in `dir`, and returns the stick's file of it, `allowed_signers`.
#[cfg(unix)]
fn key(dir: &Path) -> PathBuf {
    keygen(
        dir,
        &["-q", "-t", "ed25519", "-N", "", "-C", "", "-f", "key"],
    );
    let signers = dir.join("allowed_signers");
    let public = read(&dir.join("key.pub"));
    let line = format!("hv-bm-update namespaces=\"hv-bm-update\" {public}");
    fs::write(&signers, line).unwrap();
    signers
}

/// Signs `manifest` with `dir`'s key for `namespace`, as `dir/manifest.toml`, and returns the
/// manifest and its signature.
#[cfg(unix)]
fn sign(dir: &Path, manifest: &str, namespace: &str) -> (Vec<u8>, Vec<u8>) {
    fs::write(dir.join("manifest.toml"), manifest).unwrap();
    fs::remove_file(dir.join("manifest.toml.sig")).ok();
    keygen(
        dir,
        &[
            "-Y",
            "sign",
            "-q",
            "-n",
            namespace,
            "-f",
            "key",
            "manifest.toml",
        ],
    );
    let signature = fs::read(dir.join("manifest.toml.sig")).unwrap();
    (manifest.as_bytes().to_vec(), signature)
}

#[cfg(unix)]
#[test]
fn a_manifest_checks_out_only_with_its_signature_from_the_sticks_key() {
    use hv_bm::update::fetch::verify;

    if !has_keygen() {
        return;
    }
    let (results, _) = volumes("signature");
    let signers = key(&results);
    let (manifest, signature) = (
        results.join("manifest.toml"),
        results.join("manifest.toml.sig"),
    );
    sign(&results, "format = 1\n", "hv-bm-update");
    verify(&signers, &manifest, &signature).unwrap();
    // A changed manifest doesn't check out, nor does a signature for another namespace.
    fs::write(&manifest, "format = 2\n").unwrap();
    assert!(verify(&signers, &manifest, &signature).is_err());
    sign(&results, "format = 1\n", "other");
    assert!(verify(&signers, &manifest, &signature).is_err());
}

/// A plan of the run `run`: a native step, and then, with `hv`, a step of the variant release.
#[cfg(unix)]
fn plan_of(run: &str, hv: bool) -> String {
    let mut plan = format!("format = 1\nrun = \"{run}\"\nbudget_minutes = 60\nmax_boots = 8\n");
    plan += "\n[[step]]\nname = \"probe\"\nstage = \"native\"\ntimeout_minutes = 10\n";
    if hv {
        plan += "\n[[step]]\nname = \"hv\"\nstage = \"hv\"\nvariant = \"release\"\ntimeout_minutes = 10\n";
    }
    plan
}

/// The variant release's hv.toml, which boots its own build and the stick's root.
#[cfg(unix)]
const HV_TOML: &str = r#"[hv]
image = '\EFI\hv\v\release\hv.elf'

[root]
kernel = '\EFI\hv\vmlinuz'
initrd = '\EFI\hv\initramfs.img'
cmdline = "ro hv.bm.stage=hv hv.bm.variant=release"
"#;

/// The manifest's entry for the file at `path` that holds `data`.
#[cfg(unix)]
fn listed(path: &str, data: &[u8]) -> String {
    use std::io::{self, Cursor};

    let (size, sha256) =
        hv_bm::update::fetch::copy_limited(&mut Cursor::new(data), &mut io::sink(), u64::MAX)
            .unwrap();
    format!("\n[[file]]\npath = \"{path}\"\nsha256 = \"{sha256}\"\nsize = {size}\n")
}

/// The staged files under `dir`.
#[cfg(unix)]
fn staged_under(dir: &Path) -> Vec<PathBuf> {
    let mut staged = Vec::new();
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            staged.extend(staged_under(&path));
        } else if path.extension().is_some_and(|extension| extension == "tmp") {
            staged.push(path);
        }
    }
    staged
}

/// A stick of the test's own whose run lab-a-001 has ended, with the variant release, a key in a
/// directory beside it, and the update's directory that a test serves.
#[cfg(unix)]
struct Lab {
    results: PathBuf,
    esp: PathBuf,
    keys: PathBuf,
}

#[cfg(unix)]
impl Lab {
    const BUILD: [(&str, &str); 3] = [
        ("EFI/hv/v/release/hv.elf", "old build"),
        ("EFI/hv/v/release/hv.toml", HV_TOML),
        ("EFI/hv/v/release/build.json", "{}"),
    ];

    fn new(test: &str) -> Self {
        let (results, esp) = volumes(test);
        let keys = results.parent().unwrap().join("keys");
        fs::create_dir_all(&keys).unwrap();
        key(&keys);
        let lab = Self { results, esp, keys };
        fs::write(lab.stick().target("plan.toml"), plan_of("lab-a-001", false)).unwrap();
        for (path, data) in Self::BUILD {
            fs::write(lab.stick().target(path), data).unwrap();
        }
        lab
    }

    fn stick(&self) -> Stick<'_> {
        Stick {
            results: &self.results,
            esp: &self.esp,
        }
    }

    /// Takes the update that `manifest`, signed, lists, from a directory with `files`, and returns
    /// what it took and the paths that it downloaded.
    fn take(
        &self,
        manifest: &str,
        files: &[(&str, &[u8])],
    ) -> (Result<Option<String>, String>, Vec<String>) {
        use std::collections::BTreeMap;
        use std::io::Cursor;

        use hv_bm::state::End;
        use hv_bm::update::fetch::{copy_limited, take_from};

        let (manifest, signature) = sign(&self.keys, manifest, "hv-bm-update");
        let mut directory = BTreeMap::from([
            ("manifest.toml", manifest),
            ("manifest.toml.sig", signature),
        ]);
        directory.extend(files.iter().map(|(path, data)| (*path, data.to_vec())));
        let plan = Plan::parse(&plan_of("lab-a-001", false)).unwrap();
        let mut state = State::new("lab-a-001", 0);
        state.end = Some(End::PlanDone);
        let mut fetched = Vec::new();
        let mut download = |path: &str, to: &Path, limit: u64| -> anyhow::Result<(u64, String)> {
            fetched.push(path.to_owned());
            let data = directory
                .get(path)
                .ok_or_else(|| anyhow::anyhow!("no {path}"))?;
            Ok(copy_limited(
                &mut Cursor::new(data),
                &mut fs::File::create(to)?,
                limit,
            )?)
        };
        let signers = self.keys.join("allowed_signers");
        let taken = take_from(&self.stick(), &signers, &plan, Some(&state), &mut download);
        (taken.map_err(|error| format!("{error:#}")), fetched)
    }

    /// Checks that nothing staged is left, and no commit is marked.
    fn settled(&self) {
        assert!(staged_under(&self.results).is_empty() && staged_under(&self.esp).is_empty());
        assert!(!self.results.join("update.commit").exists());
    }
}

#[cfg(unix)]
#[test]
fn a_fetch_that_fails_leaves_the_stick_as_it_was() {
    if !has_keygen() {
        return;
    }
    let lab = Lab::new("failed-fetch");
    let (native, hv) = (plan_of("lab-a-002", false), plan_of("lab-a-002", true));
    let head = |plan: &str| {
        format!(
            "format = 1\nrun = \"lab-a-002\"\n{}",
            listed("plan.toml", plan.as_bytes())
        )
    };
    let elf = "EFI/hv/v/release/hv.elf";
    // The plan arrives whole, but the build that follows isn't the one that the manifest lists.
    let mut cases = vec![(
        head(&native) + &listed(elf, b"one build"),
        native.clone(),
        vec!["plan.toml", elf],
    )];
    // Files too big to add up, alone or with the margin, fail before any of them arrives.
    for count in [2, 3] {
        let builds = (["release", "debug", "test-crash"].iter().take(count))
            .map(|variant| {
                let path = format!("EFI/hv/v/{variant}/hv.elf");
                format!(
                    "\n[[file]]\npath = \"{path}\"\nsha256 = \"{}\"\nsize = {}\n",
                    "0".repeat(64),
                    i64::MAX
                )
            })
            .collect::<String>();
        cases.push((head(&native) + &builds, native.clone(), vec![]));
    }
    // A variant's hv.toml that the stick wouldn't boot fails once it arrives, before the commit.
    let bad = HV_TOML.replace("[root]", "unsafe_unlocked_platform = true\n\n[root]");
    let manifest = head(&hv)
        + &listed(elf, b"new build")
        + &listed("EFI/hv/v/release/hv.toml", bad.as_bytes())
        + &listed("EFI/hv/v/release/build.json", b"{}");
    cases.push((
        manifest,
        hv.clone(),
        vec!["plan.toml", elf, "EFI/hv/v/release/hv.toml"],
    ));
    for (manifest, plan, downloads) in cases {
        let served: [(&str, &[u8]); 3] = [
            ("plan.toml", plan.as_bytes()),
            (elf, b"new build"),
            ("EFI/hv/v/release/hv.toml", bad.as_bytes()),
        ];
        let (taken, fetched) = lab.take(&manifest, &served);
        let error = taken.unwrap_err();
        let expected = ["manifest.toml", "manifest.toml.sig"]
            .into_iter()
            .chain(downloads);
        assert_eq!(fetched, expected.collect::<Vec<_>>(), "{error}");
        // The stick's plan and its build are its own.
        lab.settled();
        assert_eq!(
            read(&lab.stick().target("plan.toml")),
            plan_of("lab-a-001", false)
        );
        for (path, data) in Lab::BUILD {
            assert_eq!(read(&lab.stick().target(path)), data, "{error}");
        }
    }
}

#[cfg(unix)]
#[test]
fn a_taken_update_brings_only_the_files_that_changed() {
    if !has_keygen() {
        return;
    }
    let lab = Lab::new("taken");
    let plan = plan_of("lab-a-002", true);
    let (elf, toml, json) = (
        "EFI/hv/v/release/hv.elf",
        "EFI/hv/v/release/hv.toml",
        "EFI/hv/v/release/build.json",
    );
    let manifest = format!(
        "format = 1\nrun = \"lab-a-002\"\n{}",
        listed("plan.toml", plan.as_bytes())
    ) + &listed(elf, b"new build")
        + &listed(toml, HV_TOML.as_bytes())
        + &listed(json, b"{\"profile\": \"release\"}");
    let served: [(&str, &[u8]); 3] = [
        ("plan.toml", plan.as_bytes()),
        (elf, b"new build"),
        (json, b"{\"profile\": \"release\"}"),
    ];
    let (taken, fetched) = lab.take(&manifest, &served);
    assert_eq!(taken, Ok(Some("lab-a-002".to_owned())));
    // The stick's hv.toml is the manifest's already, so it stays, and only the rest arrive.
    assert_eq!(
        fetched,
        ["manifest.toml", "manifest.toml.sig", "plan.toml", elf, json]
    );
    lab.settled();
    let stick = lab.stick();
    assert_eq!(read(&stick.target("plan.toml")), plan);
    assert_eq!(read(&stick.target(elf)), "new build");
    assert_eq!(read(&stick.target(toml)), HV_TOML);
    assert_eq!(read(&stick.target(json)), "{\"profile\": \"release\"}");
    assert!(
        lab.results.join("manifest.toml").is_file()
            && lab.results.join("manifest.toml.sig").is_file()
    );
}

#[test]
fn wake_on_lan_arms_the_wired_nics_only() {
    let (dir, _) = volumes("nics");
    let net = dir.join("net");
    for (nic, kind, device, wireless) in [
        ("eth1", "1", true, false),
        ("eth0", "1", true, false),
        ("wlan0", "1", true, true),
        ("br0", "1", false, false),
        ("lo", "772", false, false),
    ] {
        fs::create_dir_all(net.join(nic)).unwrap();
        fs::write(net.join(nic).join("type"), format!("{kind}\n")).unwrap();
        if device {
            fs::create_dir(net.join(nic).join("device")).unwrap();
        }
        if wireless {
            fs::create_dir(net.join(nic).join("wireless")).unwrap();
        }
    }
    assert_eq!(wired_nics(&net), ["eth0", "eth1"]);
    assert!(wired_nics(&dir.join("none")).is_empty());
}
