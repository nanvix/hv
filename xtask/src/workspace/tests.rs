use std::path::Path;

use super::parse_packages;

#[test]
fn packages_take_their_kind_from_package_metadata() {
    let json = br#"{"packages": [
        {"name": "xtask", "manifest_path": "/ws/xtask/Cargo.toml", "metadata": null},
        {"name": "lib", "manifest_path": "/ws/lib/Cargo.toml",
         "metadata": {"verus": {"verify": true}, "hv": {"rlimit": 10}},
         "dependencies": [{"name": "vstd"}, {"name": "verus_state_machines_macros"}]},
        {"name": "hv", "manifest_path": "/ws/hv/Cargo.toml",
         "metadata": {"hv": {"target": "x86_64-unknown-none"}},
         "dependencies": [{"name": "vstd"}, {"name": "lib", "path": "/ws/lib"},
                          {"name": "outside", "path": "/ws/third_party/outside"}]},
        {"name": "tool", "manifest_path": "/ws/tool/Cargo.toml",
         "metadata": {"hv": {"os": "linux"}}}
    ]}"#;
    let packages = parse_packages(json).unwrap();
    assert_eq!(packages[1].dir, Path::new("/ws/lib"));
    // A workspace dependency is a path dependency on a member's directory.
    assert_eq!(packages[2].dependencies, ["lib"]);
    let targets: Vec<_> = packages.iter().map(|p| p.target.as_deref()).collect();
    assert_eq!(targets, [None, None, Some("x86_64-unknown-none"), None]);
    let os: Vec<_> = packages.iter().map(|p| p.os.as_deref()).collect();
    assert_eq!(os, [None, None, None, Some("linux")]);
    let verified: Vec<_> = packages.iter().map(|p| p.verified).collect();
    assert_eq!(verified, [false, true, false, false]);
    let rlimits: Vec<_> = packages.iter().map(|p| p.rlimit).collect();
    assert_eq!(rlimits, [None, Some(10), None, None]);
    let verus_sync: Vec<_> = packages.iter().map(|p| p.verus_sync).collect();
    assert_eq!(verus_sync, [false, true, false, false]);
}
