// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The self-update's commit and its recovery, and its check of a new run, on a stick of the test's
//! own, in a scratch directory of Cargo's target directory.

use std::fs;
use std::path::{Path, PathBuf};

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

/// A plan of the run `run`, with one native step.
#[cfg(unix)]
fn plan_of(run: &str) -> String {
    let step = "[[step]]\nname = \"probe\"\nstage = \"native\"\ntimeout_minutes = 10\n";
    format!("format = 1\nrun = \"{run}\"\nbudget_minutes = 60\nmax_boots = 8\n\n{step}")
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

#[cfg(unix)]
#[test]
fn a_fetch_that_fails_leaves_the_stick_as_it_was() {
    use std::collections::BTreeMap;
    use std::io::{self, Cursor};

    use hv_bm::state::End;
    use hv_bm::update::fetch::{copy_limited, take_from};

    if !has_keygen() {
        return;
    }
    let (results, esp) = volumes("failed-fetch");
    let keys = results.parent().unwrap().join("keys");
    fs::create_dir_all(&keys).unwrap();
    let signers = key(&keys);
    let stick = Stick {
        results: &results,
        esp: &esp,
    };
    // The stick ran lab-a-001 to its end, with the variant release's build.
    let old = plan_of("lab-a-001");
    let elf = stick.target("EFI/hv/v/release/hv.elf");
    fs::write(stick.target("plan.toml"), &old).unwrap();
    fs::write(&elf, "old build").unwrap();
    let plan = Plan::parse(&old).unwrap();
    let mut state = State::new("lab-a-001", 0);
    state.end = Some(End::PlanDone);
    let sha256 = |data: &[u8]| {
        let mut data = Cursor::new(data);
        copy_limited(&mut data, &mut io::sink(), u64::MAX)
            .unwrap()
            .1
    };
    let new = plan_of("lab-a-002");
    let file = |path: &str, sha256: &str, size: u64| {
        format!("\n[[file]]\npath = \"{path}\"\nsha256 = \"{sha256}\"\nsize = {size}\n")
    };
    let listed_plan = file("plan.toml", &sha256(new.as_bytes()), new.len() as u64);
    // The plan arrives whole, but the build that follows isn't the one that the manifest lists.
    let mut manifests = vec![format!(
        "format = 1\nrun = \"lab-a-002\"\n{listed_plan}{}",
        file("EFI/hv/v/release/hv.elf", &sha256(b"new build"), 9)
    )];
    // Files too big to add up, alone or with the margin, fail before any of them arrives.
    for count in [2, 3] {
        let builds = (["release", "debug", "test-crash"].iter().take(count))
            .map(|variant| {
                file(
                    &format!("EFI/hv/v/{variant}/hv.elf"),
                    &"0".repeat(64),
                    i64::MAX as u64,
                )
            })
            .collect::<String>();
        manifests.push(format!(
            "format = 1\nrun = \"lab-a-002\"\n{listed_plan}{builds}"
        ));
    }
    for (index, manifest) in manifests.iter().enumerate() {
        let (manifest, signature) = sign(&keys, manifest, "hv-bm-update");
        let directory = BTreeMap::from([
            ("manifest.toml", manifest),
            ("manifest.toml.sig", signature),
            ("plan.toml", new.clone().into_bytes()),
            ("EFI/hv/v/release/hv.elf", b"bad build".to_vec()),
        ]);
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
        let error = take_from(&stick, &signers, &plan, Some(&state), &mut download).unwrap_err();
        let expected = if index == 0 {
            [
                "manifest.toml",
                "manifest.toml.sig",
                "plan.toml",
                "EFI/hv/v/release/hv.elf",
            ]
            .as_slice()
        } else {
            ["manifest.toml", "manifest.toml.sig"].as_slice()
        };
        assert_eq!(fetched, expected, "{error:#}");
        // Nothing staged is left, no commit is marked, and the stick's plan and build are its own.
        assert!(staged_under(&results).is_empty() && staged_under(&esp).is_empty());
        assert!(!results.join("update.commit").exists());
        assert_eq!(
            (read(&stick.target("plan.toml")), read(&elf)),
            (old.clone(), "old build".to_owned())
        );
    }
}
