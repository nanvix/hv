//! `cargo xtask trust-report`: the inventory of what the verified crates trust rather than prove,
//! checked against docs/TRUSTED.md (docs/PLAN.md section 6.4).

mod outside;
mod restricted;
mod scan;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::iter;
use std::mem;
use std::path::{Path, PathBuf};
use std::ptr;

use anyhow::{Context, Result, bail, ensure};

use self::outside::{Module, Outside, blind_spots, outside};
use self::restricted::{Found, assembly, references, theorem};
use self::scan::{Finding, scan};
use crate::workspace::{self, Origin, Package, Workspace};

/// The calls that docs/TRUSTED.md can't list: they fail the report outright.
const FORBIDDEN: [&str; 2] = ["assume", "admit"];

/// The kind of an item outside `verus!` in a verified crate, which fails the report too.
const UNVERIFIED: &str = "unverified";

/// The crates that Verus ships, whose macros the report trusts as part of Verus.
const VERUS_CRATES: [&str; 4] = [
    "vstd",
    "verus_builtin",
    "verus_builtin_macros",
    "verus_state_machines_macros",
];

/// The packages of the binaries that run on the processor in VMX root operation or before it:
/// with the workspace packages that they build on, the code that may use a restricted name.
const BINARIES: [&str; 2] = ["hv", "hvloader"];

pub fn run(workspace: &Workspace) -> Result<()> {
    let foundations = foundations(&workspace.packages);
    let findings = inventory(workspace, &foundations.members)?;
    let trusted = workspace.root.join("docs").join("TRUSTED.md");
    // Until the file exists, nothing is listed. A file that exists but can't be read is an error:
    // the stale-entry check depends on it.
    let text = match fs::read_to_string(&trusted) {
        Ok(text) => text,
        Err(error) if error.kind() == io::ErrorKind::NotFound => String::new(),
        Err(error) => {
            return Err(error).with_context(|| format!("failed to read {}", trusted.display()));
        }
    };
    let entries = entries(&text);
    let (mut calls, mut unverified, mut unlisted) = (0, 0, 0);
    for (location, Finding { kind, item, line }) in &findings {
        let status = if *kind == UNVERIFIED {
            unverified += 1;
            "UNVERIFIED"
        } else if FORBIDDEN.contains(kind) {
            calls += 1;
            "FORBIDDEN"
        } else if entries.contains(&(item.clone(), location.clone())) {
            "listed"
        } else {
            unlisted += 1;
            "UNLISTED"
        };
        println!("{status:<10} {kind:<28} {item}  {location}:{line}");
    }
    // An entry for a Rust item (a path in a .rs file) must still match a finding, or else name the
    // module that the file defines, as the hardware models' entries do.
    let stale: Vec<_> = (entries.iter())
        .filter(|(item, location)| item.contains("::") && location.ends_with(".rs"))
        .filter(|(item, location)| {
            !findings
                .iter()
                .any(|(l, f)| f.item == *item && l == location)
        })
        .filter(|(item, location)| module_at(workspace, location).as_ref() != Some(item))
        .collect();
    for (item, location) in &stale {
        println!("{:<10} {item}  {location}", "STALE");
    }
    // Each trusted item has exactly one entry, which names its path and file. So no entry may
    // appear twice, and no two trusted items in one file may share a path: one row would stand for
    // both.
    let duplicates = repeated(entries.iter().map(|(item, location)| (item, location)));
    for ((item, location), count) in &duplicates {
        println!(
            "{:<10} {item}  {location}: listed {count} times",
            "DUPLICATE"
        );
    }
    let trusted_items = (findings.iter())
        .filter(|(_, finding)| finding.kind != UNVERIFIED && !FORBIDDEN.contains(&finding.kind))
        .map(|(location, finding)| (&finding.item, location));
    let shared = repeated(trusted_items);
    for ((item, location), count) in &shared {
        println!("{:<10} {item}  {location}: {count} trusted items", "SHARED");
    }
    for chain in &foundations.foreign {
        // The last package of the chain comes from the manifest of the one before it.
        let declaring = (workspace.packages.iter())
            .find(|package| chain.len() > 1 && package.name == chain[chain.len() - 2]);
        let manifest = declaring.map(|package| package.dir.join("Cargo.toml"));
        let location = (manifest.as_deref())
            .and_then(|manifest| manifest.strip_prefix(&workspace.root).ok())
            .map(|manifest| manifest.to_string_lossy().replace('\\', "/"))
            .unwrap_or_default();
        let proc_macro = (workspace.packages.iter())
            .any(|package| chain.last() == Some(&package.name) && package.proc_macro);
        let what = if proc_macro {
            " (a procedural macro)"
        } else {
            ""
        };
        println!("{:<10} {}{what}  {location}", "FOREIGN", chain.join(" -> "));
    }
    let (trusted, stale) = (findings.len() - calls - unverified, stale.len());
    // The items that share an entry, and the rows beyond each entry's first.
    let sharing: usize = shared.iter().map(|(_, count)| count).sum();
    let extra: usize = duplicates.iter().map(|(_, count)| count - 1).sum();
    let foreign = foundations.foreign.len();
    println!(
        "{trusted} trusted items, {unlisted} unlisted, {sharing} sharing an entry; {stale} stale \
         and {extra} duplicate TRUSTED.md rows; {unverified} unverified items; {foreign} foreign \
         dependencies"
    );
    // The uses of restricted names, each in a file that lists it or not, the listed sites that no
    // use matches, and where code that the scan doesn't read comes in.
    let scanned = restricted_references(workspace)?;
    let references: Vec<_> = (scanned.iter())
        .flat_map(|(location, found)| {
            found
                .uses
                .iter()
                .map(move |reference| (location, reference))
        })
        .collect();
    let sites = sites(&text, "names");
    let mut misplaced = 0;
    for &(location, reference) in &references {
        let name = reference.name;
        let listed = (sites.iter()).any(|(site, file)| site == name && file == location);
        let status = if listed {
            "listed"
        } else {
            misplaced += 1;
            "UNLISTED"
        };
        let kind = if reference.assembly {
            format!("{} restricted in assembly", theorem(name))
        } else {
            format!("{} restricted name", theorem(name))
        };
        println!(
            "{status:<10} {kind:<28} {name}  {location}:{}",
            reference.line
        );
    }
    let unused: Vec<_> = (sites.iter())
        .filter(|(name, location)| {
            !(references.iter())
                .any(|&(file, reference)| reference.name == name && file == location)
        })
        .collect();
    for (name, location) in &unused {
        println!(
            "{:<10} {:<28} {name}  {location}",
            "STALE", "restricted-name site"
        );
    }
    let repeated_sites = repeated(sites.iter().map(|(name, location)| (name, location)));
    for ((name, location), count) in &repeated_sites {
        println!(
            "{:<10} {:<28} {name}  {location}: listed {count} times",
            "DUPLICATE", "restricted-name site"
        );
    }
    let unread: Vec<_> = (scanned.iter())
        .flat_map(|(location, found)| {
            (found.unread.iter()).map(move |(line, what)| (location, line, what))
        })
        .collect();
    for (location, line, what) in &unread {
        println!(
            "{:<10} {:<28} {what}  {location}:{line}",
            "UNREAD", "code the scan can't read"
        );
    }
    let files = (scanned.values())
        .filter(|found| !found.uses.is_empty())
        .count();
    let extra_sites: usize = repeated_sites.iter().map(|(_, count)| count - 1).sum();
    println!(
        "{} uses of restricted names in {files} files, {misplaced} unlisted; {} stale and \
         {extra_sites} duplicate sites; {} unread sources",
        references.len(),
        unused.len(),
        unread.len()
    );
    // The privileged instructions that the same code executes, each in a file that lists it or
    // not, and the listed sites that no instruction matches.
    let executed: Vec<_> = (scanned.iter())
        .flat_map(|(location, found)| {
            (found.privileged.iter()).map(move |&(line, name)| (location, line, name))
        })
        .collect();
    let executors = self::sites(&text, "instructions");
    let mut unlisted_instructions = 0;
    for &(location, line, name) in &executed {
        let listed = (executors.iter()).any(|(site, file)| site == name && file == location);
        let status = if listed {
            "listed"
        } else {
            unlisted_instructions += 1;
            "UNLISTED"
        };
        println!(
            "{status:<10} {:<28} {name}  {location}:{line}",
            "privileged instruction"
        );
    }
    let unexecuted: Vec<_> = (executors.iter())
        .filter(|(name, location)| {
            !(executed.iter()).any(|&(file, _, executed)| executed == name && file == location)
        })
        .collect();
    for (name, location) in &unexecuted {
        println!(
            "{:<10} {:<28} {name}  {location}",
            "STALE", "privileged-instruction site"
        );
    }
    let repeated_executors = repeated(executors.iter().map(|(name, location)| (name, location)));
    for ((name, location), count) in &repeated_executors {
        println!(
            "{:<10} {:<28} {name}  {location}: listed {count} times",
            "DUPLICATE", "privileged-instruction site"
        );
    }
    let executing = (scanned.values())
        .filter(|found| !found.privileged.is_empty())
        .count();
    let extra_executors: usize = repeated_executors.iter().map(|(_, count)| count - 1).sum();
    println!(
        "{} privileged instructions in {executing} files, {unlisted_instructions} unlisted; {} \
         stale and {extra_executors} duplicate sites",
        executed.len(),
        unexecuted.len()
    );
    ensure!(
        calls == 0,
        "assume and admit aren't allowed on main: {calls} found"
    );
    ensure!(
        unverified == 0,
        "a verified crate's code belongs in verus!: move each UNVERIFIED item into it (with \
         #[verifier::external_body] and a docs/TRUSTED.md entry if it can't be verified), into a \
         #[cfg(test)] module, or out of the crate; rename each UNVERIFIED macro or import that \
         takes the name of one that the report trusts, or a name that a macro generates; replace \
         include! with modules, and remove the identifier include; and declare each UNVERIFIED \
         module among a module's items, where the report follows it to its file"
    );
    ensure!(
        foreign == 0,
        "a verified crate builds only on workspace packages and Verus's crates, whose macros the \
         report scans or trusts: remove each FOREIGN dependency from what verified crates build on"
    );
    ensure!(
        unlisted == 0 && stale == 0 && duplicates.is_empty(),
        "docs/TRUSTED.md doesn't match the code: add an entry for each UNLISTED item, fix or \
         remove each STALE entry, and remove each DUPLICATE one"
    );
    ensure!(
        shared.is_empty(),
        "trusted items that SHARE a path in one file can't each have their own entry: rename \
         them, or move them apart"
    );
    ensure!(
        misplaced == 0 && unused.is_empty() && repeated_sites.is_empty() && unread.is_empty(),
        "only the files that docs/TRUSTED.md's \"Restricted names\" table lists may use a \
         restricted name. T8 rests on its review fact that only hv-vmx's checked path executes \
         VMWRITE, VMLAUNCH, and VMRESUME, and makes no other VMCS current in between, and that \
         only hv-svm's Block::run_raw executes VMRUN, T6 on the one that while hv runs guests, \
         only the switch between them writes a register that hv must switch in software, T1 on the \
         one that TranslateGva's walk loads a word of RAM only where the child's address space maps \
         it, and T4 on the one that hv's run loop makes each CPU's only slot for its checks before \
         an entry, and that only hv-svm's run takes a check back from a loan of it: write the VMCS \
         and enter guests through hv_vmx::run or hv-svm's Runner, leave CR2 and the debug registers \
         alone, read a child's page tables through hv-partition's SpaceMemory, and make a check of \
         the CPU's own before each entry, in the run loop's slot, instead of each UNLISTED use, \
         and rename each UNLISTED symbol that rustc doesn't mangle, or list its file in the table, \
         a trusted-base change that needs the orchestrator's approval; fix or remove each STALE \
         site, and each DUPLICATE one; and keep hv's binaries' code where the report reads it: \
         replace each UNREAD include! with a module, declare each UNREAD module among a module's \
         items, use each UNREAD assembly macro under its own name, write out as string literals \
         the assembly that each UNREAD template or directive brings in, write out each UNREAD word \
         that assembly pastes together, a register's number among them, without .altmacro, .mri, \
         ##, or a line that ends with a backslash, rename each symbol that rustc doesn't mangle \
         whose name holds an UNREAD directive or such a word, write out each UNREAD symbol's name, \
         the item that it names, and each UNREAD extern block rather than have a macro or a \
         metavariable give them, and move each UNREAD #![no_mangle] out of its item, and each \
         UNREAD no_mangle out of a macro's arguments"
    );
    ensure!(
        unlisted_instructions == 0 && unexecuted.is_empty() && repeated_executors.is_empty(),
        "only the files that docs/TRUSTED.md's \"Privileged instructions\" table lists may \
         execute a privileged instruction, so that hv_intrinsics::hardware's model describes \
         each step that hv takes on the hardware: call that module's wrapper instead of each \
         UNLISTED instruction, adding one with its model if there's none, and rename each \
         UNLISTED symbol that rustc doesn't mangle, or list its file in the table, a \
         trusted-base change that needs the owner's approval; fix or remove each STALE site, \
         and each DUPLICATE one"
    );
    Ok(())
}

/// The (item, location) pairs that `pairs` holds more than once, with their counts.
fn repeated<'a>(
    pairs: impl IntoIterator<Item = (&'a String, &'a String)>,
) -> Vec<((&'a String, &'a String), usize)> {
    let mut counts = BTreeMap::new();
    for pair in pairs {
        *counts.entry(pair).or_insert(0) += 1;
    }
    counts.into_iter().filter(|&(_, count)| count > 1).collect()
}

/// The trust annotations of the verified crates and of the `macro_rules!` of `members`, the
/// workspace packages that they build on, and the verified crates' code outside `verus!` outside
/// tests, each with its repository-relative file.
fn inventory(workspace: &Workspace, members: &[&Package]) -> Result<Vec<(String, Finding)>> {
    let mut inventory = Vec::new();
    for package in workspace.packages.iter().filter(|package| package.verified) {
        inventory.extend(findings(workspace, package)?);
        inventory.extend(unverified(workspace, package)?);
        inventory.extend(blind(workspace, package)?);
    }
    for package in members {
        inventory.extend(macros(workspace, package)?);
    }
    dedup_unverified(&mut inventory);
    Ok(inventory)
}

/// Sorts `inventory`, and keeps one of each UNVERIFIED finding: a macro that takes a trusted name
/// outside `verus!` in a verified crate is both code outside `verus!` and a blind spot. Trust
/// annotations stay apart even when they look alike, such as `#[cfg]` alternatives on one line, so
/// that the SHARED check sees them.
fn dedup_unverified(inventory: &mut Vec<(String, Finding)>) {
    inventory.sort_by(|(l1, f1), (l2, f2)| {
        (l1, f1.line, f1.kind, &f1.item).cmp(&(l2, f2.line, f2.kind, &f2.item))
    });
    inventory.dedup_by(|later, earlier| later.1.kind == UNVERIFIED && later == earlier);
}

/// What the verified crates build on, directly or through workspace packages.
#[derive(Default)]
struct Foundations<'a> {
    /// The workspace packages among them that aren't verified crates.
    members: Vec<&'a Package>,
    /// The chains of packages, from a verified crate, that lead to a crate from outside the
    /// workspace that Verus doesn't ship, or to a procedural macro in the workspace: the report
    /// never sees what their macros expand to.
    foreign: Vec<Vec<String>>,
}

/// What the verified crates among `packages`, the workspace's, build on.
fn foundations(packages: &[Package]) -> Foundations<'_> {
    let mut foundations = Foundations::default();
    for verified in packages.iter().filter(|package| package.verified) {
        // Each chain of packages from `verified`, with whether its last one is a workspace package.
        let mut chains = vec![(vec![verified.name.clone()], true)];
        let mut visited = BTreeSet::new();
        while let Some((chain, is_member)) = chains.pop() {
            let name = chain.last().expect("a chain names a package");
            if !visited.insert((name.clone(), is_member)) {
                continue;
            }
            let member = (packages.iter()).find(|package| package.name == *name);
            let package = match member {
                Some(package) if is_member && !package.proc_macro => package,
                _ => {
                    foundations.foreign.push(chain);
                    continue;
                }
            };
            let known = |known: &&Package| ptr::eq(*known, package);
            if !package.verified && !foundations.members.iter().any(known) {
                foundations.members.push(package);
            }
            for (dependency, origin) in &package.builds_on {
                // Verus's crates count as Verus's only from crates.io, where the names are its.
                if *origin == Origin::CratesIo && VERUS_CRATES.contains(&dependency.as_str()) {
                    continue;
                }
                let mut chain = chain.clone();
                chain.push(dependency.clone());
                chains.push((chain, *origin == Origin::Member));
            }
        }
    }
    foundations
}

/// The trust annotations in the `macro_rules!` of `package`, a workspace package that a verified
/// crate builds on, and what the report can't see through there ([`blind_spots`]): its macros
/// expand in the verified crate.
fn macros(workspace: &Workspace, package: &Package) -> Result<Vec<(String, Finding)>> {
    // The walk checks that every file that the package compiles is one that the scans below read.
    walk(&workspace.root, package)?;
    let mut found = macro_annotations(workspace, package)?;
    found.extend(blind(workspace, package)?);
    Ok(found)
}

/// The trust annotations in the `macro_rules!` of `package`.
fn macro_annotations(workspace: &Workspace, package: &Package) -> Result<Vec<(String, Finding)>> {
    // Inside a `macro_rules!`, an item's path is the macro's: `crate::module::name!`.
    let mut found = findings(workspace, package)?;
    found.retain(|(_, finding)| finding.item.ends_with('!'));
    Ok(found)
}

/// The trust annotations in the `macro_rules!` of the workspace packages that `package`, a verified
/// crate, builds on, directly or not, verified or not: their macros expand in it, so like its own
/// annotations, they keep it from taking `--no-cheating`.
pub fn borrowed(workspace: &Workspace, package: &Package) -> Result<Vec<(String, Finding)>> {
    let mut found = Vec::new();
    for member in reachable_members(&workspace.packages, package) {
        found.extend(macro_annotations(workspace, member)?);
    }
    Ok(found)
}

/// The workspace packages among `packages` that `package` builds on, directly or through others.
fn reachable_members<'a>(packages: &'a [Package], package: &'a Package) -> Vec<&'a Package> {
    let (mut reached, mut queue) = (Vec::<&Package>::new(), vec![package]);
    while let Some(current) = queue.pop() {
        for (dependency, origin) in &current.builds_on {
            let member = (packages.iter()).find(|package| package.name == *dependency);
            if let Some(member) = member.filter(|_| *origin == Origin::Member)
                && !reached.iter().any(|known| ptr::eq(*known, member))
            {
                reached.push(member);
                queue.push(member);
            }
        }
    }
    reached
}

/// What the report can't see through in `package` ([`blind_spots`]), each with its
/// repository-relative file.
fn blind(workspace: &Workspace, package: &Package) -> Result<Vec<(String, Finding)>> {
    let mut found = Vec::new();
    let src = package.dir.join("src");
    for file in workspace::rust_files(&src)? {
        let module = module(&package.name, file.strip_prefix(&src)?);
        let source = fs::read_to_string(&file)
            .with_context(|| format!("failed to read {}", file.display()))?;
        let location = file.strip_prefix(&workspace.root)?.to_string_lossy();
        let location = location.replace('\\', "/");
        let spots = blind_spots(&source, &module)
            .with_context(|| format!("failed to tokenize {location}"))?;
        found.extend(spots.into_iter().map(|(item, line)| {
            let kind = UNVERIFIED;
            (location.clone(), Finding { kind, item, line })
        }));
    }
    Ok(found)
}

/// The trust annotations of `package`, each with its repository-relative file.
pub fn findings(workspace: &Workspace, package: &Package) -> Result<Vec<(String, Finding)>> {
    let mut findings = Vec::new();
    let src = package.dir.join("src");
    for file in workspace::rust_files(&src)? {
        let module = module(&package.name, file.strip_prefix(&src)?);
        let source = fs::read_to_string(&file)
            .with_context(|| format!("failed to read {}", file.display()))?;
        let location = file.strip_prefix(&workspace.root)?.to_string_lossy();
        let location = location.replace('\\', "/");
        let found =
            scan(&source, &module).with_context(|| format!("failed to tokenize {location}"))?;
        findings.extend(found.into_iter().map(|finding| (location.clone(), finding)));
    }
    Ok(findings)
}

/// The items of `package` outside `verus!`, each with its repository-relative file, in the files
/// that the crate compiles outside tests ([`walk`]).
fn unverified(workspace: &Workspace, package: &Package) -> Result<Vec<(String, Finding)>> {
    let mut findings = Vec::new();
    for (location, outside) in walk(&workspace.root, package)? {
        findings.extend(outside.unverified.into_iter().map(|(item, line)| {
            let kind = UNVERIFIED;
            (location.clone(), Finding { kind, item, line })
        }));
    }
    findings.sort_by_key(|(location, finding)| (location.clone(), finding.line));
    Ok(findings)
}

/// What the scans for restricted names ([`references`], [`assembly`]) find in the code of
/// [`BINARIES`], by repository-relative file: in the files that those packages, and the workspace
/// packages that they build on with all their features, compile outside tests ([`walk`]), and in
/// the assembly files (`.s` and `.S`) in those packages' directories.
fn restricted_references(workspace: &Workspace) -> Result<BTreeMap<String, Found>> {
    let mut packages: Vec<&Package> = Vec::new();
    for name in BINARIES {
        let binary = (workspace.packages.iter())
            .find(|package| package.name == name)
            .with_context(|| {
                format!("there's no package {name}, whose code may not use restricted names")
            })?;
        for package in iter::once(binary).chain(reachable_members(&workspace.packages, binary)) {
            if !packages.iter().any(|known| ptr::eq(*known, package)) {
                packages.push(package);
            }
        }
    }
    // A file that the walk reaches twice, as a mod-rs file and as another one, counts once.
    let mut found = BTreeMap::new();
    for package in packages {
        for (location, _) in walk(&workspace.root, package)? {
            let file = workspace.root.join(&location);
            let source = fs::read_to_string(&file)
                .with_context(|| format!("failed to read {}", file.display()))?;
            let scan = references(&source, package.verified)
                .with_context(|| format!("failed to tokenize {location}"))?;
            found.insert(location, scan);
        }
        for file in workspace::files(&package.dir, &["s", "S"])? {
            let source = fs::read_to_string(&file)
                .with_context(|| format!("failed to read {}", file.display()))?;
            let location = file.strip_prefix(&workspace.root)?.to_string_lossy();
            found.insert(location.replace('\\', "/"), assembly(&source));
        }
    }
    Ok(found)
}

/// The files that `package` compiles outside tests, each with its location relative to `root`, the
/// workspace's, and what [`outside`] finds in it: its crate roots ([`Package::roots`]), and the
/// file of each module that one of those files declares outside `#[cfg(test)]`, and so on. Each
/// must be one of the files that the report's other scans read ([`readable`]).
fn walk(root: &Path, package: &Package) -> Result<Vec<(String, Outside)>> {
    let src = package.dir.join("src");
    let readable = readable(&src)?;
    let check = |file: &Path, what: &str| -> Result<()> {
        // Past `..` and symbolic links.
        let real =
            fs::canonicalize(file).with_context(|| format!("failed to find {}", file.display()))?;
        ensure!(
            readable.contains(&real),
            "{what} {} isn't a file that the trust report reads, a .rs file in {} outside any \
             directory named target: move or rename it",
            file.display(),
            src.display()
        );
        Ok(())
    };
    let module = vec![package.name.replace('-', "_")];
    // Each file to scan, with its module, whether its submodules' files sit beside it, and whether
    // `verus!` marks its module.
    let mut files = Vec::new();
    for file in &package.roots {
        check(file, &format!("{}'s crate root", package.name))?;
        files.push((file.clone(), module.clone(), true, false));
    }
    let (mut scanned, mut walked) = (BTreeSet::new(), Vec::new());
    while let Some((file, module, mod_rs, marked)) = files.pop() {
        // A file reached as a mod-rs file and as another one has submodules in both places, and
        // one reached in a module that `verus!` marks and in one that it doesn't has different
        // items outside `verus!`.
        if !scanned.insert((file.clone(), mod_rs, marked)) {
            continue;
        }
        let source = fs::read_to_string(&file)
            .with_context(|| format!("failed to read {}", file.display()))?;
        let location = file.strip_prefix(root)?.to_string_lossy();
        let location = location.replace('\\', "/");
        let outside = outside(&source, &module, marked)
            .with_context(|| format!("failed to scan {location}"))?;
        for declaration in &outside.modules {
            let (child, child_mod_rs) = module_file(&file, mod_rs, declaration)?;
            check(
                &child,
                &format!("{location}: module {}'s file", declaration.name),
            )?;
            let mut path = module.clone();
            path.extend(declaration.inline.iter().cloned());
            path.push(declaration.name.clone());
            files.push((child, path, child_mod_rs, declaration.marked));
        }
        walked.push((location, outside));
    }
    Ok(walked)
}

/// The files in `src` that the report's scans read ([`workspace::rust_files`]), canonicalized.
fn readable(src: &Path) -> Result<BTreeSet<PathBuf>> {
    (workspace::rust_files(src)?.iter())
        .map(|file| {
            fs::canonicalize(file).with_context(|| format!("failed to find {}", file.display()))
        })
        .collect()
}

/// The file of the module that `declaration` declares in `file`, by Rust's rules, and whether that
/// file is a mod-rs file, whose submodules' files sit beside it rather than in a directory named
/// after it. `mod_rs` says whether `file` is one: a crate root, a `mod.rs`, or a `#[path]` file.
fn module_file(file: &Path, mod_rs: bool, declaration: &Module) -> Result<(PathBuf, bool)> {
    let dir = file.parent().context("a module's file is in a directory")?;
    let name = &declaration.name;
    ensure!(
        !declaration.conditional,
        "{}: module {name} may take its file from a #[path] under #[cfg_attr], which the trust \
         report can't follow: give it an unconditional #[path], or none",
        file.display()
    );
    // Where the files of the submodules of the declaration's inline modules sit: in a file that
    // isn't a mod-rs file, under a directory named after it, unless the outermost inline module's
    // `#[path]` starts them from the file's own directory.
    let mut base = match file.file_stem() {
        Some(stem) if !mod_rs && declaration.stem => dir.join(stem),
        _ => dir.to_path_buf(),
    };
    base.extend(&declaration.dirs);
    if let Some(path) = &declaration.path {
        // `#[path]` is relative to the file's directory, or inside inline modules, to theirs.
        let child = if declaration.dirs.is_empty() {
            dir.join(path)
        } else {
            base.join(path)
        };
        ensure!(
            child.is_file(),
            "{}: module {name}'s file {} doesn't exist",
            file.display(),
            child.display()
        );
        return Ok((child, true));
    }
    let (flat, nested) = (
        base.join(format!("{name}.rs")),
        base.join(name).join("mod.rs"),
    );
    match (flat.is_file(), nested.is_file()) {
        (true, false) => Ok((flat, false)),
        (false, true) => Ok((nested, true)),
        _ => bail!(
            "{}: module {name} needs exactly one file, {} or {}",
            file.display(),
            flat.display(),
            nested.display()
        ),
    }
}

/// The module path of the file at `relative` in the `src` directory of the crate `package`.
fn module(package: &str, relative: &Path) -> Vec<String> {
    let mut module = vec![package.replace('-', "_")];
    let parts = relative.with_extension("");
    module.extend(parts.iter().map(|part| part.to_string_lossy().into_owned()));
    // lib.rs and main.rs are the crate root, and foo/mod.rs is the module foo.
    let last = module.last().map(String::as_str);
    if module.len() > 1 && matches!(last, Some("lib" | "main" | "mod")) {
        module.pop();
    }
    module
}

/// The path of the module that the existing file `location` (repository-relative) defines.
fn module_at(workspace: &Workspace, location: &str) -> Option<String> {
    let file = workspace.root.join(location);
    if !file.is_file() {
        return None;
    }
    workspace.packages.iter().find_map(|package| {
        let relative = file.strip_prefix(package.dir.join("src")).ok()?;
        Some(module(&package.name, relative).join("::"))
    })
}

/// The (item, location) pairs in the rows of the Markdown tables that have Item and Location
/// columns, outside code blocks and HTML comments.
fn entries(markdown: &str) -> Vec<(String, String)> {
    (rows(markdown, ["item", "location"]).into_iter())
        .map(|[item, location]| (item, location))
        .collect()
}

/// The (name, location) pairs in the rows of the Markdown tables that have `column` and Location
/// columns, outside code blocks and HTML comments: one for each of the comma-separated names in a
/// row's `column` cell. In the "Names" column, they're the sites where restricted names may be
/// used; in the "Instructions" column, where privileged instructions may be executed.
fn sites(markdown: &str, column: &str) -> Vec<(String, String)> {
    let mut sites = Vec::new();
    for [names, location] in rows(markdown, [column, "location"]) {
        let names = names.split(',').map(str::trim);
        for name in names.filter(|name| !name.is_empty()) {
            sites.push((name.to_owned(), location.clone()));
        }
    }
    sites
}

/// The cells of the rows of the Markdown tables that have both `columns` (in any case), outside
/// code blocks and HTML comments: each row's cells in those columns.
fn rows(markdown: &str, columns: [&str; 2]) -> Vec<[String; 2]> {
    let mut rows = Vec::new();
    // Inside a table: the positions of `columns`, if it has them.
    let mut table = None;
    for line in live_lines(markdown) {
        let Some(cells) = cells(&line) else {
            table = None;
            continue;
        };
        let column = |name: &str| {
            cells
                .iter()
                .position(|cell| cell.eq_ignore_ascii_case(name))
        };
        // The delimiter row under the header, such as `---|:---:`.
        let delimiter =
            |cell: &str| !cell.is_empty() && cell.chars().all(|c| matches!(c, '-' | ':'));
        match table {
            None => table = Some(column(columns[0]).zip(column(columns[1]))),
            Some(Some((first, second))) => {
                if let (Some(first), Some(second)) = (cells.get(first), cells.get(second))
                    && !delimiter(first)
                {
                    rows.push([first.clone(), second.clone()]);
                }
            }
            Some(None) => {}
        }
    }
    rows
}

/// The lines of `markdown` that a reader sees: a line of a fenced code block becomes empty, and so
/// does the text of an HTML comment. An example or a commented-out row then lists nothing, and an
/// empty line ends a table, as the code block or comment does.
fn live_lines(markdown: &str) -> Vec<String> {
    let mut lines = Vec::new();
    // The fence of the open code block, and whether an HTML comment is open.
    let mut fence = None;
    let mut comment = false;
    for line in markdown.lines() {
        let start = line.trim_start();
        if let Some(open) = fence {
            if start.starts_with(open) {
                fence = None;
            }
            lines.push(String::new());
            continue;
        }
        if !comment && let Some(open) = ["```", "~~~"].into_iter().find(|f| start.starts_with(f)) {
            fence = Some(open);
            lines.push(String::new());
            continue;
        }
        let mut live = String::new();
        let mut rest = line;
        loop {
            let delimiter = if comment { "-->" } else { "<!--" };
            let Some(at) = rest.find(delimiter) else {
                if !comment {
                    live.push_str(rest);
                }
                break;
            };
            if !comment {
                live.push_str(&rest[..at]);
            }
            comment = !comment;
            rest = &rest[at + delimiter.len()..];
        }
        lines.push(live);
    }
    lines
}

/// The cells of `line` if it's a table row, without backticks: a row contains a `|`, its outer pipes
/// are optional, and `\|` is a pipe inside a cell.
fn cells(line: &str) -> Option<Vec<String>> {
    let line = line.trim();
    if !line.contains('|') {
        return None;
    }
    let line = line.strip_prefix('|').unwrap_or(line);
    let line = (line.strip_suffix('|'))
        .filter(|rest| !rest.ends_with('\\'))
        .unwrap_or(line);
    let mut cells = Vec::new();
    let mut cell = String::new();
    let mut chars = line.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' if chars.as_str().starts_with('|') => {
                chars.next();
                cell.push('|');
            }
            '|' => cells.push(mem::take(&mut cell)),
            c => cell.push(c),
        }
    }
    cells.push(cell);
    Some(
        cells
            .iter()
            .map(|cell| cell.trim().replace('`', ""))
            .collect(),
    )
}

#[cfg(test)]
mod tests;
