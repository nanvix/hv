use std::path::Path;

use hv_bm::state::{End, Outcome};

use super::{Bus, DiskFormat, Exit, Scenario};

/// A manifest that `cargo xtask qemu` refuses fails here, and not only on the KVM lane.
#[test]
fn the_repositorys_scenarios_load() {
    let scenarios = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/scenarios");
    let mut loaded = 0;
    for entry in std::fs::read_dir(scenarios).unwrap() {
        let path = entry.unwrap().path();
        if path
            .extension()
            .is_some_and(|extension| extension == "toml")
        {
            if let Err(error) = Scenario::load(&path) {
                panic!("{error:#}");
            }
            loaded += 1;
        }
    }
    assert_ne!(loaded, 0);
}

#[test]
fn a_scenario_passes_through_debug_exit_or_shutdown() {
    let parse = |exit: &str, serial: &str| {
        Scenario::parse(&format!("timeout-secs = 1\n{exit}{serial}"))
            .map(|scenario| scenario.exit())
    };
    let markers = "[serial]\ncom2 = [\"reboot: Power down\"]\n";
    assert_eq!(
        parse("debug-exit = 0x72\n", "").unwrap(),
        Exit::DebugExit(0x72)
    );
    assert_eq!(parse("shutdown = true\n", markers).unwrap(), Exit::Shutdown);
    let error = |exit: &str, serial: &str| parse(exit, serial).unwrap_err().to_string();
    assert!(error("debug-exit = 0x72\nshutdown = true\n", markers).contains("not both"));
    assert!(error("", markers).contains("needs debug-exit"));
    assert!(error("shutdown = false\n", markers).contains("needs debug-exit"));
    assert!(error("shutdown = true\n", "").contains("needs serial markers"));
    assert!(error("shutdown = true\n", "[serial]\ncom1 = []\n").contains("needs serial markers"));
    let empty = "[serial]\ncom1 = [\"\"]\ncom2 = [\"\"]\n";
    assert!(error("shutdown = true\n", empty).contains("needs serial markers"));
    let one = "[serial]\ncom1 = [\"\"]\ncom2 = [\"reboot: Power down\"]\n";
    assert_eq!(parse("shutdown = true\n", one).unwrap(), Exit::Shutdown);
    assert!(error("debug-exit = 0\n", "").contains("0x01..=0x7f"));
}

#[test]
fn a_scenario_needs_vt_x_or_svm_not_both() {
    let parse = |cpu: &str| Scenario::parse(&format!("timeout-secs = 1\ndebug-exit = 0x10\n{cpu}"));
    let scenario = parse("svm = true\n").unwrap();
    assert!(scenario.svm && !scenario.vmx);
    let error = parse("vmx = true\nsvm = true\n").err();
    let error = error.map(|error| error.to_string()).unwrap_or_default();
    assert!(error.contains("VT-x or SVM, not both"), "{error:?}");
}

#[test]
fn usb_scenarios_lay_their_root_disk_out_as_the_usb_image() {
    let root = "timeout-secs = 1\ndebug-exit = 0x10\n[root]\ndisk = \"target/images/root.raw\"\n\
        boot = \"target/images/root-boot\"\n";
    let usb = |text: &str| Scenario::parse(&format!("{root}{text}")).map(|scenario| scenario.usb);
    let plain = usb("[usb]\n").unwrap().unwrap();
    assert_eq!(
        (plain.bus, plain.child, plain.results_mib),
        (Bus::Usb, None, 64)
    );
    let stick = usb("[usb]\nchild = \"target/images/child.raw\"\nresults-mib = 128\n");
    let stick = stick.unwrap().unwrap();
    assert_eq!(stick.child.as_deref(), Some("target/images/child.raw"));
    assert_eq!(stick.results_mib, 128);
    assert_eq!(
        usb("[usb]\nbus = \"nvme\"\n").unwrap().unwrap().bus,
        Bus::Nvme
    );
    assert!(usb("[usb]\nbus = \"sata\"\n").is_err());
    // HVRESULTS's size fits an image's, so its bytes can't overflow.
    for mib in ["63", "65537", "17592186044480"] {
        let error = usb(&format!("[usb]\nresults-mib = {mib}\n")).err();
        let error = error.map(|error| error.to_string()).unwrap_or_default();
        assert!(error.contains("from 64 to 65536"), "{mib}: {error:?}");
    }
    assert_eq!(
        usb("[usb]\nresults-mib = 65536\n")
            .unwrap()
            .unwrap()
            .results_mib,
        65536
    );
    let error = Scenario::parse("timeout-secs = 1\ndebug-exit = 0x10\n[usb]\n").err();
    let error = error.map(|error| error.to_string()).unwrap_or_default();
    assert!(error.contains("needs a [root] disk"), "{error:?}");
}

#[test]
fn root_scenarios_boot_a_disk_through_the_esp() {
    let root = "timeout-secs = 1\ndebug-exit = 0x30\n[root]\ndisk = \"target/images/root.raw\"\n\
        boot = \"target/images/root-boot\"\ncmdline = \"hv.test=child-payload\"\n";
    let scenario = Scenario::parse(root).unwrap();
    let root_disk = scenario.root.unwrap();
    assert_eq!(root_disk.disk, "target/images/root.raw");
    assert_eq!(root_disk.cmdline.as_deref(), Some("hv.test=child-payload"));
    assert_eq!(root_disk.partitions, None);
    assert!(!root_disk.smt);
    let smt = Scenario::parse(&format!("{root}smt = true\n")).unwrap();
    assert!(smt.root.unwrap().smt);
    let cap = |count: u32| Scenario::parse(&format!("{root}partitions = {count}\n"));
    assert_eq!(cap(5).unwrap().root.unwrap().partitions, Some(5));
    for count in [0, 16385] {
        let error = cap(count).err().map(|error| error.to_string());
        assert!(error.unwrap_or_default().contains("isn't from 1 to 16384"));
    }
    let kernel = "[kernel]\npackage = \"payloads\"\n";
    let error = Scenario::parse(&format!("{root}{kernel}")).err();
    let error = error.map(|error| error.to_string()).unwrap_or_default();
    assert!(error.contains("without a root disk"), "{error:?}");
}

#[test]
fn a_local_disk_goes_to_the_root_from_the_local_images_directory() {
    let root = "timeout-secs = 1\ndebug-exit = 0x30\n[root]\ndisk = \"target/images/root.raw\"\n\
        boot = \"target/images/root-boot\"\n";
    let local = |image: &str, format: &str, serial: &str| {
        format!(
            "[local-disk]\nimage = \"{image}\"\nformat = \"{format}\"\nserial = \"{serial}\"\n\
             made-by = \"a tool\"\n"
        )
    };
    let windows = local("windows-server-2025/windows.vhd", "vpc", "hvchild");
    let disk = Scenario::parse(&format!("{root}{windows}"))
        .unwrap()
        .local_disk
        .unwrap();
    assert_eq!(disk.image, "windows-server-2025/windows.vhd");
    assert_eq!((disk.format, disk.format.name()), (DiskFormat::Vpc, "vpc"));
    assert_eq!(
        (disk.serial.as_str(), disk.made_by.as_str()),
        ("hvchild", "a tool")
    );
    let raw = Scenario::parse(&format!("{root}{}", local("child.raw", "raw", "hvchild2")));
    assert_eq!(raw.unwrap().local_disk.unwrap().format, DiskFormat::Raw);
    let error = |text: &str| {
        let error = Scenario::parse(text).err();
        error.map(|error| error.to_string()).unwrap_or_default()
    };
    assert!(error(&format!("{root}{}", local("x.vhdx", "vhdx", "hvchild"))).contains("vhdx"));
    let alone = "timeout-secs = 1\ndebug-exit = 0x30\n";
    assert!(error(&format!("{alone}{windows}")).contains("needs [root], and no [usb]"));
    assert!(error(&format!("{root}[usb]\n{windows}")).contains("needs [root], and no [usb]"));
    for image in [
        "",
        "/images/windows.vhd",
        "../windows.vhd",
        "images/../windows.vhd",
    ] {
        let error = error(&format!("{root}{}", local(image, "vpc", "hvchild")));
        assert!(
            error.contains("isn't a relative path inside"),
            "{image}: {error:?}"
        );
    }
    for serial in [
        "",
        "hv-child",
        "hvroot",
        "hvesp",
        "hvusb",
        "a23456789012345678901",
    ] {
        let error = error(&format!("{root}{}", local("windows.vhd", "vpc", serial)));
        assert!(
            error.contains("isn't 1 to 20 letters and digits"),
            "{serial}: {error:?}"
        );
    }
    let unnamed = windows.replace("a tool", "");
    assert!(error(&format!("{root}{unnamed}")).contains("made-by can't be empty"));
}

#[test]
fn kvm_runs_take_their_own_esp_files() {
    let scenario = Scenario::parse(
        "timeout-secs = 1\ndebug-exit = 0x20\n[esp.files]\n'EFI/hv/hv.toml' = \"hv.toml\"\n\
         'EFI/hv/plan.toml' = \"plan.toml\"\n[esp.kvm-files]\n'EFI/hv/hv.toml' = \"hv-kvm.toml\"\n",
    )
    .unwrap();
    let elsewhere = scenario.esp.files_for(false);
    assert_eq!(elsewhere["EFI/hv/hv.toml"], "hv.toml");
    let kvm = scenario.esp.files_for(true);
    assert_eq!(kvm["EFI/hv/hv.toml"], "hv-kvm.toml");
    assert_eq!(kvm["EFI/hv/plan.toml"], "plan.toml");
    assert_eq!(kvm.len(), 2);
    // A KVM run's file replaces one of the others: it adds none.
    let error = Scenario::parse(
        "timeout-secs = 1\ndebug-exit = 0x20\n[esp.kvm-files]\n'EFI/hv/hv.toml' = \"hv-kvm.toml\"\n",
    )
    .err()
    .map(|error| error.to_string())
    .unwrap_or_default();
    assert!(error.contains("replaces [esp.files]' files"), "{error:?}");
}

#[test]
fn kvm_runs_skip_their_own_markers() {
    let scenario = Scenario::parse(
        "timeout-secs = 1\ndebug-exit = 0x20\n[serial]\ncom1 = [\"a\", \"b\", \"c\", \"b\"]\n\
         com2 = [\"d\"]\nkvm-skip = [\"b\", \"d\"]\n",
    )
    .unwrap();
    let elsewhere = scenario.serial.for_run(false);
    assert_eq!(elsewhere.com1, ["a", "b", "c", "b"]);
    assert_eq!(elsewhere.com2, ["d"]);
    let kvm = scenario.serial.for_run(true);
    assert_eq!(kvm.com1, ["a", "c"]);
    assert!(kvm.com2.is_empty());
    // A skipped marker must be one of the ports': a misspelled one would skip nothing.
    let error = |text: &str| {
        let error = Scenario::parse(text).err();
        error.map(|error| error.to_string()).unwrap_or_default()
    };
    let typo =
        "timeout-secs = 1\ndebug-exit = 0x20\n[serial]\ncom1 = [\"a\"]\nkvm-skip = [\"A\"]\n";
    assert!(error(typo).contains("isn't a marker"), "{:?}", error(typo));
    // Under KVM too, a shutdown scenario's markers must tell its power-off from a guest that died.
    let shutdown = "timeout-secs = 1\nshutdown = true\n[serial]\ncom2 = [\"off\"]\n";
    assert!(Scenario::parse(&format!("{shutdown}kvm-skip = []\n")).is_ok());
    let skipped = error(&format!("{shutdown}kvm-skip = [\"off\"]\n"));
    assert!(skipped.contains("not in kvm-skip"), "{skipped:?}");
}

#[test]
fn kernel_scenarios_boot_without_an_esp() {
    let kernel = "timeout-secs = 1\ndebug-exit = 0x20\n[kernel]\npackage = \"payloads\"\n";
    assert!(Scenario::parse(kernel).is_ok());
    for esp in [
        "[esp]\nboot = \"hvloader\"\n",
        "[esp.files]\n'EFI/hv/hv.toml' = \"hv.toml\"\n",
        "[esp.kvm-files]\n'EFI/hv/hv.toml' = \"hv.toml\"\n",
        "[esp.kernels]\n'EFI/hv/vmlinuz' = \"payloads\"\n",
        "[esp.payloads]\n'hv-test/payload.bin' = \"child-payload\"\n",
        "[esp]\nresults = []\n",
    ] {
        let error = Scenario::parse(&format!("{kernel}{esp}")).err();
        let error = error.map(|error| error.to_string()).unwrap_or_default();
        assert!(error.contains("without an ESP"), "{esp:?}: {error:?}");
    }
}

#[test]
fn results_are_paths_inside_hvresults() {
    let parse = |files: &str| {
        Scenario::parse(&format!(
            "timeout-secs = 1\ndebug-exit = 0x10\n[esp]\nresults = [{files}]\n"
        ))
    };
    let scenario = parse(r#""boot/0000/hvloader.log", "boot/0001/prevlog.bin""#).unwrap();
    assert_eq!(scenario.esp.results.unwrap().len(), 2);
    for file in [
        r#""""#,
        r#""../hv.log""#,
        r#""boot/../../hv.log""#,
        r#""/etc/x""#,
        r#""./x""#,
    ] {
        let error = parse(file).err().map(|error| error.to_string());
        assert!(
            error.unwrap_or_default().contains("inside HVRESULTS"),
            "{file}"
        );
    }
}

#[test]
fn kernel_scenarios_boot_a_package_or_an_image() {
    let parse = |kernel: &str| {
        Scenario::parse(&format!(
            "timeout-secs = 1\nshutdown = true\n[serial]\ncom1 = [\"ready\"]\n[kernel]\n{kernel}"
        ))
    };
    let error = |kernel: &str| {
        parse(kernel)
            .err()
            .map(|e| e.to_string())
            .unwrap_or_default()
    };
    let image = "image = \"target/images/minimal/vmlinuz\"\n";
    let initrd_image = "initrd-image = \"target/images/minimal/initramfs.img\"\n";
    let scenario = parse(&format!(
        "{image}{initrd_image}cmdline = \"console=ttyS0\"\n"
    ))
    .unwrap();
    let kernel = scenario.kernel.unwrap();
    assert_eq!(
        (kernel.package, kernel.image.as_deref()),
        (None, Some("target/images/minimal/vmlinuz"))
    );
    assert_eq!(
        kernel.initrd_image.as_deref(),
        Some("target/images/minimal/initramfs.img")
    );
    let one_of = "needs one of package, image, and manifest";
    assert!(error(&format!("package = \"payloads\"\n{image}")).contains(one_of));
    assert!(error("cmdline = \"console=ttyS0\"\n").contains(one_of));
    let manifest = "manifest = \"tests/probes/svm-probe/Cargo.toml\"\n";
    let probe = parse(manifest).unwrap().kernel.unwrap();
    assert_eq!(
        probe.manifest.as_deref(),
        Some("tests/probes/svm-probe/Cargo.toml")
    );
    assert!(error(&format!("{manifest}{image}")).contains(one_of));
    let initrds = format!("{image}initrd = \"payloads\"\n{initrd_image}");
    assert!(error(&initrds).contains("one initrd"));
    let features = Scenario::parse(&format!(
        "timeout-secs = 1\nshutdown = true\nhv-features = [\"test-dma\"]\n[serial]\n\
         com1 = [\"ready\"]\n[kernel]\n{image}"
    ));
    let features = features.err().map(|e| e.to_string()).unwrap_or_default();
    assert!(features.contains("builds no hv"), "{features:?}");
}

#[test]
fn hv_features_are_feature_names_in_order() {
    let parse = |features: &str| {
        Scenario::parse(&format!(
            "timeout-secs = 1\ndebug-exit = 0x11\nhv-features = {features}\n"
        ))
    };
    let scenario = parse(r#"["test-ud", "test-pf", "test-ud"]"#).unwrap();
    assert_eq!(scenario.hv_features, ["test-pf", "test-ud"]);
    for features in [r#"[""]"#, r#"["test-ud,test-pf"]"#, r#"[" test-ud"]"#] {
        let Err(error) = parse(features) else {
            panic!("{features} parsed");
        };
        assert!(error.to_string().contains("isn't the name"), "{error}");
    }
}

#[test]
fn kvm_cpu_flags_are_single_qemu_cpu_flags() {
    let parse = |flags: &str| {
        Scenario::parse(&format!(
            "timeout-secs = 1\ndebug-exit = 0x20\nkvm-cpu-flags = {flags}\n"
        ))
    };
    let scenario = parse(r#"["-spec-ctrl", "ibrs=off"]"#).unwrap();
    assert_eq!(scenario.kvm_cpu_flags, ["-spec-ctrl", "ibrs=off"]);
    for flags in [r#"[""]"#, r#"["-stibp,-ssbd"]"#, r#"["-stibp "]"#] {
        let Err(error) = parse(flags) else {
            panic!("{flags} parsed");
        };
        assert!(
            error.to_string().contains("isn't one QEMU CPU flag"),
            "{error}"
        );
    }
}

#[test]
fn a_kvm_timeout_only_lengthens_the_timeout() {
    let parse = |kvm: u64| {
        Scenario::parse(&format!(
            "timeout-secs = 600\nkvm-timeout-secs = {kvm}\ndebug-exit = 0x20\n"
        ))
    };
    assert_eq!(parse(1500).unwrap().kvm_timeout_secs, Some(1500));
    for kvm in [600, 300] {
        let Err(error) = parse(kvm) else {
            panic!("kvm-timeout-secs = {kvm} parsed");
        };
        assert!(
            error.to_string().contains("longer than timeout-secs"),
            "{error}"
        );
    }
}

#[test]
fn a_screen_check_has_a_marker_a_color_and_a_share() {
    let parse = |screen: &str| {
        Scenario::parse(&format!(
            "timeout-secs = 1\ndebug-exit = 0x10\n[screen]\n{screen}\n"
        ))
    };
    let scenario = parse("after = \"hv: error\"\ncolor = 0xa00000\nat-least = 0.5").unwrap();
    let screen = scenario.screen.unwrap();
    assert_eq!(
        (screen.after.as_str(), screen.color, screen.at_least),
        ("hv: error", 0xa0_0000, 0.5)
    );
    for (screen, message) in [
        ("after = \"\"\ncolor = 0\nat-least = 0.5", "can't be empty"),
        ("after = \"x\"\ncolor = 0x1000000\nat-least = 0.5", "24-bit"),
        ("after = \"x\"\ncolor = 0\nat-least = 0.0", "share"),
        ("after = \"x\"\ncolor = 0\nat-least = 1.5", "share"),
    ] {
        let Err(error) = parse(screen) else {
            panic!("{screen:?} parsed");
        };
        assert!(error.to_string().contains(message), "{screen:?}: {error}");
    }
}

#[test]
fn a_monitor_command_has_a_marker_and_one_line() {
    let parse =
        |tables: &str| Scenario::parse(&format!("timeout-secs = 1\ndebug-exit = 0x10\n{tables}\n"));
    let monitor = parse("[monitor]\nafter = \"spins\"\ncommand = \"nmi\"")
        .unwrap()
        .monitor;
    let monitor = monitor.map(|monitor| (monitor.after, monitor.command));
    assert_eq!(monitor, Some(("spins".to_owned(), "nmi".to_owned())));
    let screen = "[screen]\nafter = \"x\"\ncolor = 0\nat-least = 0.5\n";
    for (tables, message) in [
        (
            "[monitor]\nafter = \"\"\ncommand = \"nmi\"",
            "can't be empty",
        ),
        ("[monitor]\nafter = \"x\"\ncommand = \"\"", "one line"),
        (
            "[monitor]\nafter = \"x\"\ncommand = \"nmi\\nquit\"",
            "one line",
        ),
        (
            "[monitor]\nafter = \"x\"\ncommand = \"nmi\\rquit\"",
            "one line",
        ),
        (
            &format!("{screen}[monitor]\nafter = \"x\"\ncommand = \"nmi\""),
            "takes one command",
        ),
    ] {
        let Err(error) = parse(tables) else {
            panic!("{tables:?} parsed");
        };
        assert!(error.to_string().contains(message), "{tables:?}: {error}");
    }
}

#[test]
fn a_ladders_scenario_boots_its_own_stick_until_it_powers_off() {
    let head = "timeout-secs = 1\nshutdown = true\n[serial]\ncom2 = [\"reboot: Power down\"]\n\
        [root]\ndisk = \"target/images/root.raw\"\nboot = \"target/images/root-boot\"\n";
    let usb = "[usb]\nladder = \"tests/scenarios/rehearsal/plan.toml\"\n";
    let checks = "[ladder]\nend = \"plan-done\"\nsteps = { probe = \"passed\", hv = \"hung\" }\n";
    let parse = |text: &str| Scenario::parse(&format!("{head}{text}"));
    let scenario = parse(&format!("{usb}{checks}")).unwrap();
    let ladder = scenario.ladder.unwrap();
    assert_eq!(ladder.end, End::PlanDone);
    assert_eq!(
        ladder.steps.into_iter().collect::<Vec<_>>(),
        [
            ("hv".to_owned(), Outcome::Hung),
            ("probe".to_owned(), Outcome::Passed)
        ]
    );
    let error = |text: &str| {
        parse(text)
            .err()
            .map(|error| error.to_string())
            .unwrap_or_default()
    };
    // The stick has its own ESP, and reboots, so a screen can't tell which boot it shows.
    assert!(error(&format!("{usb}[esp]\nboot = \"efi-stub\"\n")).contains("its own ESP"));
    let features = Scenario::parse(&format!("hv-features = [\"test-ud\"]\n{head}{usb}"));
    let features = features.err().map(|error| error.to_string());
    assert!(features.unwrap_or_default().contains("its own ESP"));
    let screen = "[screen]\nafter = \"x\"\ncolor = 0\nat-least = 0.5\n";
    assert!(error(&format!("{usb}{screen}")).contains("no [screen]"));
    assert!(error(checks).contains("needs [usb] ladder"));
    // The stick boots from USB with its own command line.
    let nvme = usb.replace("[usb]\n", "[usb]\nbus = \"nvme\"\n");
    assert!(error(&nvme).contains("boots from USB"));
    let cmdline = head.replace("boot = ", "cmdline = \"quiet\"\nboot = ");
    let cmdline = Scenario::parse(&format!("{cmdline}{usb}"));
    let cmdline = cmdline
        .err()
        .map(|error| error.to_string())
        .unwrap_or_default();
    assert!(cmdline.contains("takes no cmdline"), "{cmdline}");
    // Nor hv.toml's SMT setting, which the stick's hv.toml leaves off.
    let smt = head.replace("boot = ", "smt = true\nboot = ");
    let smt = Scenario::parse(&format!("{smt}{usb}")).err();
    let smt = smt.map(|error| error.to_string()).unwrap_or_default();
    assert!(smt.contains("or smt"), "{smt}");
    assert!(error(&format!("{usb}[ladder]\nend = \"done\"\n")).contains("unknown variant"));
    let debug_exit = Scenario::parse(&format!(
        "timeout-secs = 1\ndebug-exit = 0x10\n{}{usb}",
        &head["timeout-secs = 1\nshutdown = true\n".len()..]
    ));
    let debug_exit = debug_exit.err().map(|error| error.to_string());
    assert!(debug_exit.unwrap_or_default().contains("shutdown = true"));
}

#[test]
fn native_records_are_bootinfo_files_that_results_lists() {
    let parse = |records: &str| {
        let results = r#"results = ["boot/0000/bootinfo.bin", "boot/0000/notbootinfo.bin"]"#;
        let esp = format!("[esp]\n{results}\nnative-records = {records}\n");
        Scenario::parse(&format!("timeout-secs = 1\ndebug-exit = 0x10\n{esp}"))
    };
    let scenario = parse(r#"["boot/0000/bootinfo.bin"]"#).unwrap();
    assert_eq!(
        scenario.esp.native_records.as_deref(),
        Some(&["boot/0000/bootinfo.bin".to_owned()][..])
    );
    // A record that results doesn't list, and a file that xtask doesn't take for a record.
    for records in [
        r#"["boot/0001/bootinfo.bin"]"#,
        r#"["boot/0000/notbootinfo.bin"]"#,
    ] {
        let Err(error) = parse(records) else {
            panic!("{records} parsed");
        };
        assert!(
            error.to_string().contains("native-records"),
            "{records}: {error}"
        );
    }
}

#[test]
fn a_plan_of_its_own_rehearses_another_stick() {
    let root = "timeout-secs = 1\nshutdown = true\n[serial]\ncom1 = [\"hvloader\"]\n\
        [root]\ndisk = \"target/images/root.raw\"\nboot = \"target/images/root-boot\"\n";
    let ladder = "[usb]\nladder = \"tests/scenarios/rehearsal/plan.toml\"\n\
        [ladder]\nend = \"plan-done\"\n";
    let mut scenario = Scenario::parse(&format!("{root}{ladder}")).unwrap();
    scenario.with_plan(Path::new("iteration.toml")).unwrap();
    let plan = scenario.usb.unwrap().ladder.unwrap();
    assert!(Path::new(&plan).is_absolute() && plan.ends_with("iteration.toml"));
    assert!(scenario.ladder.is_none() && scenario.serial.com1.is_empty());
    assert_eq!(scenario.serial.com2, ["reboot: Power down"]);
    let mut plain = Scenario::parse(&format!("{root}[usb]\n")).unwrap();
    let error = plain.with_plan(Path::new("iteration.toml")).unwrap_err();
    assert!(error.to_string().contains("[usb] ladder"), "{error}");
    // A path that isn't UTF-8 is refused rather than rewritten.
    #[cfg(unix)]
    let path = {
        use std::os::unix::ffi::OsStrExt;
        std::ffi::OsStr::from_bytes(b"\xff.toml").to_owned()
    };
    #[cfg(windows)]
    let path = {
        use std::os::windows::ffi::OsStringExt;
        std::ffi::OsString::from_wide(&[0xd800, u16::from(b'x')])
    };
    let mut scenario = Scenario::parse(&format!("{root}{ladder}")).unwrap();
    let error = scenario.with_plan(Path::new(&path)).unwrap_err();
    assert!(error.to_string().contains("isn't UTF-8"), "{error}");
}
