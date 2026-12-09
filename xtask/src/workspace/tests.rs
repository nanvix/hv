use std::path::{Path, PathBuf};

use super::{Origin, parse_builds_on, parse_packages};

#[test]
fn packages_take_their_kind_from_package_metadata() {
    let json = br#"{"packages": [
        {"name": "xtask", "manifest_path": "/ws/xtask/Cargo.toml", "metadata": null},
        {"name": "lib", "manifest_path": "/ws/lib/Cargo.toml",
         "metadata": {"verus": {"verify": true}, "hv": {"rlimit": 10}},
         "dependencies": [{"name": "vstd"}, {"name": "verus_state_machines_macros"}],
         "targets": [{"kind": ["lib"], "src_path": "/ws/lib/api.rs"}]},
        {"name": "hv", "manifest_path": "/ws/hv/Cargo.toml",
         "metadata": {"hv": {"target": "x86_64-unknown-none", "lint-features": ["svm-root", "a,b"]}},
         "dependencies": [{"name": "vstd", "source": "registry+https://github.com/rust-lang/crates.io-index"},
                          {"name": "lib", "path": "/ws/lib"},
                          {"name": "outside", "path": "/ws/third_party/outside"},
                          {"name": "probe", "path": "/ws/xtask", "kind": "dev"}],
         "targets": [{"kind": ["bin"], "src_path": "/ws/hv/src/main.rs"},
                     {"kind": ["custom-build"], "src_path": "/ws/hv/build.rs"},
                     {"kind": ["test"], "src_path": "/ws/hv/tests/boot.rs"}]},
        {"name": "derive", "manifest_path": "/ws/derive/Cargo.toml", "metadata": null,
         "targets": [{"kind": ["proc-macro"], "src_path": "/ws/derive/src/lib.rs"}]},
        {"name": "tool", "manifest_path": "/ws/tool/Cargo.toml",
         "metadata": {"hv": {"os": "linux"}}}
    ]}"#;
    let packages = parse_packages(json).unwrap();
    assert_eq!(packages[1].dir, Path::new("/ws/lib"));
    // A workspace dependency is a path dependency on a member's directory.
    assert_eq!(packages[2].dependencies, ["lib", "xtask"]);
    // A package's roots are those of its library and binaries, wherever its manifest puts them.
    let roots: Vec<_> = packages.iter().map(|p| p.roots.clone()).collect();
    let root = |path: &str| vec![PathBuf::from(path)];
    assert_eq!(
        roots,
        [
            Vec::new(),
            root("/ws/lib/api.rs"),
            root("/ws/hv/src/main.rs"),
            root("/ws/derive/src/lib.rs"),
            Vec::new(),
        ]
    );
    let targets: Vec<_> = packages.iter().map(|p| p.target.as_deref()).collect();
    assert_eq!(
        targets,
        [None, None, Some("x86_64-unknown-none"), None, None]
    );
    let os: Vec<_> = packages.iter().map(|p| p.os.as_deref()).collect();
    assert_eq!(os, [None, None, None, None, Some("linux")]);
    let verified: Vec<_> = packages.iter().map(|p| p.verified).collect();
    assert_eq!(verified, [false, true, false, false, false]);
    let rlimits: Vec<_> = packages.iter().map(|p| p.rlimit).collect();
    assert_eq!(rlimits, [None, Some(10), None, None, None]);
    // Each set of lint features is one comma-separated list.
    assert_eq!(packages[2].lint_features, ["svm-root", "a,b"]);
    assert!(packages[1].lint_features.is_empty());
    let verus_sync: Vec<_> = packages.iter().map(|p| p.verus_sync).collect();
    assert_eq!(verus_sync, [false, true, false, false, false]);
    let proc_macros: Vec<_> = packages.iter().map(|p| p.proc_macro).collect();
    assert_eq!(proc_macros, [false, false, false, true, false]);
}

#[test]
fn packages_build_on_what_cargo_resolves() {
    let members = br#"{"packages": [
        {"name": "lib", "manifest_path": "/ws/lib/Cargo.toml"},
        {"name": "hv", "manifest_path": "/ws/hv/Cargo.toml"}
    ]}"#;
    // hv's vstd comes from a `[patch]` with a path, and so does the crate that its crates.io
    // verus_state_machines_macros builds on; its other dependencies are as declared.
    let resolved = br#"{
        "workspace_members": ["path+file:///ws/lib#0.1.0", "path+file:///ws/hv#0.1.0"],
        "packages": [
            {"name": "lib", "id": "path+file:///ws/lib#0.1.0", "source": null},
            {"name": "hv", "id": "path+file:///ws/hv#0.1.0", "source": null},
            {"name": "vstd", "id": "path+file:///ws/forks/vstd#0.1.0", "source": null},
            {"name": "verus_builtin", "id": "registry+https://github.com/rust-lang/crates.io-index#verus_builtin@0.1.0",
             "source": "registry+https://github.com/rust-lang/crates.io-index"},
            {"name": "verus_state_machines_macros",
             "id": "registry+https://github.com/rust-lang/crates.io-index#verus_state_machines_macros@0.1.0",
             "source": "registry+https://github.com/rust-lang/crates.io-index"},
            {"name": "verus_builtin_macros", "id": "path+file:///ws/forks/verus_builtin_macros#0.1.0",
             "source": null},
            {"name": "cc", "id": "sparse+https://index.crates.io/#cc@1.0.0",
             "source": "sparse+https://index.crates.io/"},
            {"name": "forked", "id": "git+https://example.com/forked#0.1.0", "source": "git+https://example.com/forked"},
            {"name": "probe", "id": "sparse+https://index.crates.io/#probe@1.0.0",
             "source": "sparse+https://index.crates.io/"}
        ],
        "resolve": {"nodes": [
            {"id": "path+file:///ws/lib#0.1.0", "deps": []},
            {"id": "path+file:///ws/hv#0.1.0", "deps": [
                {"name": "vstd", "pkg": "path+file:///ws/forks/vstd#0.1.0",
                 "dep_kinds": [{"kind": null, "target": null}]},
                {"name": "verus_builtin",
                 "pkg": "registry+https://github.com/rust-lang/crates.io-index#verus_builtin@0.1.0",
                 "dep_kinds": [{"kind": null, "target": null}]},
                {"name": "verus_state_machines_macros",
                 "pkg": "registry+https://github.com/rust-lang/crates.io-index#verus_state_machines_macros@0.1.0",
                 "dep_kinds": [{"kind": null, "target": null}]},
                {"name": "lib", "pkg": "path+file:///ws/lib#0.1.0",
                 "dep_kinds": [{"kind": "dev", "target": null}, {"kind": null, "target": null}]},
                {"name": "cc", "pkg": "sparse+https://index.crates.io/#cc@1.0.0",
                 "dep_kinds": [{"kind": "build", "target": null}]},
                {"name": "forked", "pkg": "git+https://example.com/forked#0.1.0",
                 "dep_kinds": [{"kind": null, "target": "cfg(unix)"}]},
                {"name": "probe", "pkg": "sparse+https://index.crates.io/#probe@1.0.0",
                 "dep_kinds": [{"kind": "dev", "target": null}]}
            ]},
            {"id": "path+file:///ws/forks/vstd#0.1.0", "deps": []},
            {"id": "registry+https://github.com/rust-lang/crates.io-index#verus_state_machines_macros@0.1.0", "deps": [
                {"name": "verus_builtin_macros", "pkg": "path+file:///ws/forks/verus_builtin_macros#0.1.0",
                 "dep_kinds": [{"kind": null, "target": null}]}
            ]}
        ]}
    }"#;
    let mut packages = parse_packages(members).unwrap();
    parse_builds_on(&mut packages, resolved).unwrap();
    assert!(packages[0].builds_on.is_empty());
    // What a package builds on leaves its dev-dependencies out, and each comes with its origin.
    let builds_on = |name: &str, origin: Origin| (name.to_owned(), origin);
    assert_eq!(
        packages[1].builds_on,
        [
            builds_on("vstd", Origin::Other),
            builds_on("verus_builtin", Origin::CratesIo),
            builds_on("verus_state_machines_macros", Origin::Other),
            builds_on("lib", Origin::Member),
            builds_on("cc", Origin::CratesIo),
            builds_on("forked", Origin::Other),
        ]
    );
    // A member that the graph doesn't resolve stops the report.
    let more = br#"{"packages": [
        {"name": "lib", "manifest_path": "/ws/lib/Cargo.toml"},
        {"name": "hv", "manifest_path": "/ws/hv/Cargo.toml"},
        {"name": "orphan", "manifest_path": "/ws/orphan/Cargo.toml"}
    ]}"#;
    let mut packages = parse_packages(more).unwrap();
    assert!(parse_builds_on(&mut packages, resolved).is_err());
}
