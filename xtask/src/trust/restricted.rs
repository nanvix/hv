// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Finds the uses of restricted names: the names of instructions that a review fact confines to a
//! few files, of the wrappers that execute them, of a load, and of a ghost value's maker. Only the
//! files that docs/TRUSTED.md's "Restricted names" table lists may use one. It finds the privileged
//! instructions that code executes the same way, which only the files that its "Privileged
//! instructions" table lists may execute.

use std::str::FromStr;

use anyhow::{Result, anyhow};
use proc_macro2::{Delimiter, TokenStream, TokenTree};

use super::outside::{ITEMS, cfg_test, end, is_punct, unraw};

/// The restricted names, each with the theorem whose review fact confines it. T8's is that only
/// hv-vmx's checked path executes VMWRITE, VMLAUNCH, and VMRESUME: hv-intrinsics' wrappers of the
/// same names execute them, VMLAUNCH and VMRESUME in the entry trampoline, `vm_enter`, and that
/// path reaches VMWRITE through hv-vmx's `write_fields`, and the latter two through its functions
/// named `enter_checked`. And that path makes no other VMCS current in between, so its files don't
/// name `vmptrld`. Under SVM, T8's is that only hv-svm's `Block::run_raw` executes VMRUN:
/// hv-intrinsics' wrapper `vmrun_guest` calls its trampoline, `svm_enter`, which executes it. A
/// function in a listed file that executes or calls one of these, directly or not, is restricted
/// too, and belongs here, unless it's private to the file and runs only on the listed paths, or
/// it's one of the exceptions that docs/TRUSTED.md's "Policy" names, such as the checked path's
/// entry. T6's is that while hv runs guests, only the switch between them writes a register that hv
/// must switch in software: hv-intrinsics' wrappers `write_cr2`, `write_dr`, and `write_dr6` write
/// those, and so does its `general_detect_write_dr0`, which hv's test-db hook calls. So, through
/// hv's #DB handler, do its `general_detect_read_dr0` and `write_dr7`, which the hook calls too:
/// they set DR7.GD, or may, as `general_detect_write_dr0` does, and then the next MOV of a debug
/// register raises a general-detect #DB, after which the handler writes DR6. Under VMX, where hv
/// switches DR6 in software, a VM exit clears GD, so in hv only these three set it. T1's is that
/// TranslateGva's walk loads a word of RAM only where the child's address space maps it: `load_ram`
/// is hv-paging's load for that walk, and hv-partition's port to it. T4's is that each CPU has one
/// slot for its checks before an entry (hv-virt's `CheckSlot`), so that a check's token is of the
/// CPU's latest one: `check_slot` is the one function that makes a slot, and only hv-svm's run
/// takes a check back from a loan of one (`callers_check`), for its first VMRUN.
const RESTRICTED: [(&str, &str); 18] = [
    ("callers_check", "T4"),
    ("check_slot", "T4"),
    ("enter_checked", "T8"),
    ("general_detect_read_dr0", "T6"),
    ("general_detect_write_dr0", "T6"),
    ("load_ram", "T1"),
    ("svm_enter", "T8"),
    ("vm_enter", "T8"),
    ("vmlaunch", "T8"),
    ("vmptrld", "T8"),
    ("vmresume", "T8"),
    ("vmrun_guest", "T8"),
    ("vmwrite", "T8"),
    ("write_fields", "T8"),
    ("write_cr2", "T6"),
    ("write_dr", "T6"),
    ("write_dr6", "T6"),
    ("write_dr7", "T6"),
];

/// The names that are restricted in assembly alone, since Rust code may give them to its own items:
/// VMRUN's, which is also a module's of hv-hwspec, and those of the registers that T6's wrappers
/// write, the debug ones under both names that the assembler takes. While CR4.DE is clear, DR4 and
/// DR5 are other names of DR6 and DR7 (SDM Vol. 3B §20.2.2): hv needs neither.
const IN_ASSEMBLY: [(&str, &str); 16] = [
    ("cr2", "T6"),
    ("db0", "T6"),
    ("db1", "T6"),
    ("db2", "T6"),
    ("db3", "T6"),
    ("db4", "T6"),
    ("db5", "T6"),
    ("db6", "T6"),
    ("dr0", "T6"),
    ("dr1", "T6"),
    ("dr2", "T6"),
    ("dr3", "T6"),
    ("dr4", "T6"),
    ("dr5", "T6"),
    ("dr6", "T6"),
    ("vmrun", "T8"),
];

/// The privileged instructions, by mnemonic, which only the files that docs/TRUSTED.md's
/// "Privileged instructions" table lists may execute, so that hv's model of the hardware
/// (`hv_intrinsics::hardware`) describes each step that hv takes on it:
/// - the instructions that only CPL 0 may execute (SDM Vol. 3A §6.9 and each instruction's page;
///   APM Vol. 3), the VMX and SVM instructions among them, and SEV-SNP's and TDX's;
/// - the I/O-sensitive ones, which hv, at CPL 0, always may (SDM Vol. 1 §20.5.1): IN, INS, OUT,
///   OUTS, CLI, and STI;
/// - POPF, which isn't privileged but sets RFLAGS.IF at CPL 0, as STI does;
/// - the control and debug registers, which only the privileged forms of MOV reach, by name, and
///   the debug registers by the assembler's other names for them, `db0` to `db15`.
///
/// It leaves out RDTSC, RDTSCP, and RDPMC, which CR4 restricts only above CPL 0 and which only
/// read counters, and IRET, which loads RFLAGS too but returns to what an event interrupted.
const PRIVILEGED: &[&str] = &[
    // System instructions.
    "clac",
    "cli",
    "clrssbsy",
    "clts",
    "encls",
    "enclv",
    "enqcmds",
    "erets",
    "eretu",
    "getsec",
    "hlt",
    "hreset",
    "invd",
    "invlpg",
    "invpcid",
    "lgdt",
    "lidt",
    "lkgs",
    "lldt",
    "lmsw",
    "loadiwkey",
    "ltr",
    "monitor",
    "mwait",
    "pbndkb",
    "pconfig",
    "popf",
    "popfd",
    "popfq",
    "rdmsr",
    "rdmsrlist",
    "setssbsy",
    "stac",
    "sti",
    "swapgs",
    "sysexit",
    "sysret",
    "wbinvd",
    "wbnoinvd",
    "wrmsr",
    "wrmsrlist",
    "wrmsrns",
    "wruss",
    "wrussd",
    "xrstors",
    "xrstors64",
    "xsaves",
    "xsaves64",
    "xsetbv",
    // Port I/O.
    "in",
    "ins",
    "insb",
    "insd",
    "insw",
    "out",
    "outs",
    "outsb",
    "outsd",
    "outsw",
    // VMX.
    "invept",
    "invvpid",
    "vmcall",
    "vmclear",
    "vmlaunch",
    "vmptrld",
    "vmptrst",
    "vmread",
    "vmresume",
    "vmwrite",
    "vmxoff",
    "vmxon",
    // SVM, and AMD's broadcast TLB invalidation.
    "clgi",
    "invlpga",
    "invlpgb",
    "skinit",
    "stgi",
    "tlbsync",
    "vmload",
    "vmrun",
    "vmsave",
    // SEV-SNP and TDX.
    "psmash",
    "pvalidate",
    "rmpadjust",
    "rmpquery",
    "rmpread",
    "rmpupdate",
    "seamcall",
    "seamops",
    "seamret",
    "tdcall",
    // The control and debug registers.
    "cr0",
    "cr1",
    "cr2",
    "cr3",
    "cr4",
    "cr5",
    "cr6",
    "cr7",
    "cr8",
    "cr9",
    "cr10",
    "cr11",
    "cr12",
    "cr13",
    "cr14",
    "cr15",
    "dr0",
    "dr1",
    "dr2",
    "dr3",
    "dr4",
    "dr5",
    "dr6",
    "dr7",
    "dr8",
    "dr9",
    "dr10",
    "dr11",
    "dr12",
    "dr13",
    "dr14",
    "dr15",
    "db0",
    "db1",
    "db2",
    "db3",
    "db4",
    "db5",
    "db6",
    "db7",
    "db8",
    "db9",
    "db10",
    "db11",
    "db12",
    "db13",
    "db14",
    "db15",
];

/// The `core::arch` intrinsics that execute a privileged instruction, each with the instruction:
/// a use of one, as an identifier, executes the instruction.
const INTRINSICS: [(&str, &str); 7] = [
    ("_xsetbv", "xsetbv"),
    ("_xsaves", "xsaves"),
    ("_xsaves64", "xsaves64"),
    ("_xrstors", "xrstors"),
    ("_xrstors64", "xrstors64"),
    ("_mm_loadiwkey", "loadiwkey"),
    ("__writeeflags", "popf"),
];

/// The macros whose string literals are assembly.
const ASSEMBLY: [&str; 3] = ["asm", "global_asm", "naked_asm"];

/// The keywords that start an assembly macro's operands and options, as opposed to its templates.
const OPERANDS: [&str; 10] = [
    "clobber_abi",
    "const",
    "in",
    "inlateout",
    "inout",
    "label",
    "lateout",
    "options",
    "out",
    "sym",
];

/// The names of the directives that bring in a file, in any case: the assembler's `.include` and
/// `.incbin`, and the C preprocessor's `#include`, `#include_next`, `#import`, and `#embed`.
const INCLUDES: [&str; 5] = ["include", "incbin", "include_next", "import", "embed"];

/// The attributes that rustc defines, whose names no macro can take: the item under one reaches
/// rustc as written. An `unsafe(...)` holds one of them. The prelude's `derive`, `test`, and
/// `global_allocator` aren't among them: they're macros, which an import can shadow.
const BUILT_IN: &[&str] = &[
    "allow",
    "automatically_derived",
    "cfg",
    "cfg_attr",
    "cold",
    "collapse_debuginfo",
    "crate_name",
    "crate_type",
    "debugger_visualizer",
    "deny",
    "deprecated",
    "doc",
    "expect",
    "export_name",
    "feature",
    "forbid",
    "ignore",
    "inline",
    "instruction_set",
    "link",
    "link_name",
    "link_ordinal",
    "link_section",
    "macro_export",
    "macro_use",
    "must_use",
    "naked",
    "no_builtins",
    "no_implicit_prelude",
    "no_link",
    "no_main",
    "no_mangle",
    "no_std",
    "non_exhaustive",
    "panic_handler",
    "path",
    "proc_macro",
    "proc_macro_attribute",
    "proc_macro_derive",
    "recursion_limit",
    "repr",
    "should_panic",
    "target_feature",
    "track_caller",
    "type_length_limit",
    "used",
    "warn",
    "windows_subsystem",
];

/// A use of a restricted name.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Reference {
    pub line: usize,
    pub name: &'static str,
    /// Whether it's a word of assembly rather than an identifier.
    pub assembly: bool,
}

/// What [`references`] or [`assembly`] finds in a file.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Found {
    /// The uses of restricted names.
    pub uses: Vec<Reference>,
    /// The privileged instructions that the file executes ([`PRIVILEGED`]), each with its line.
    pub privileged: Vec<(usize, &'static str)>,
    /// Where the file brings in code that the scan doesn't read, each with what does it.
    pub unread: Vec<(usize, String)>,
}

/// The theorem whose review fact confines `name`, a restricted name.
pub fn theorem(name: &str) -> &'static str {
    (RESTRICTED.iter().chain(&IN_ASSEMBLY))
        .find(|(restricted, _)| *restricted == name)
        .map_or("", |(_, theorem)| theorem)
}

/// What `source`, a Rust file, holds outside tests:
/// - the uses of restricted names: each identifier that is one, raw or not, each word of the
///   string literals that `asm!`, `global_asm!`, and `naked_asm!` are given that is one, or one of
///   [`IN_ASSEMBLY`], in any case ([`words`]), and each name of a symbol that rustc doesn't mangle
///   that is one, which a
///   `sym` operand pastes into assembly ([`symbol`]): a `no_mangle` item's ([`attributed`]), an
///   extern block's item's ([`declared`]), and what an `export_name` or a `link_name` gives,
///   wherever it's written, as in a macro's arguments ([`unmangled`]). Comments, doc comments among
///   them, and other literals hold none;
/// - the privileged instructions that it executes: each word of those string literals that is one,
///   in any case ([`instructions`]), each identifier that names an intrinsic that executes one
///   ([`INTRINSICS`]), raw or not, and each such name of a symbol that is one;
/// - where it brings in code that the scan doesn't read: the identifier `include`, raw or not,
///   through which `include!` reads a file; the keyword `mod` anywhere but among a module's items,
///   such as in a function or a macro, where the trust report's walk doesn't follow a declaration
///   to its file; an assembly macro renamed with `as`; in an assembly macro's arguments, a
///   template that isn't a string literal ([`templates`]), a directive that includes a file, or its
///   name ([`includes`]), and what pastes a word together ([`pastes`]), which count in an unmangled
///   symbol's name too ([`symbol`]); a symbol's name that a metavariable gives, or that
///   `export_name` or `link_name` gives other than as a string literal ([`declared`],
///   [`unmangled`]); `no_mangle` in a macro's arguments, where the macro decides what it unmangles
///   ([`Place::arguments`]), outside an attribute, on what the scan can't read as a function or a
///   static ([`attributed`]), or in an inner attribute; an `extern` in a macro's arguments, or
///   whose items the scan can't read as an extern block's ([`read_extern`]); and a macro's
///   invocation, a metavariable, or a repetition among an extern block's items. A module's items
///   are a file's, an inline module's among them, and an outermost Verus `verus!`'s among them, as
///   in `blind_spots`.
///
/// Tests are the modules and blocks whose inner attributes hold `#![cfg(test)]`, and the items
/// under `#[cfg(test)]` ([`marked_item`]), outside another macro's input ([`Place::opaque`]).
///
/// `verified` says whether the file is a verified crate's, where the report's other checks keep a
/// bare `verus!` Verus's: no macro or import there takes the name (`blind_spots`), and the crate
/// builds only on the workspace and Verus, with no procedural macro but Verus's. Elsewhere, as in
/// hv's own code, a macro of the crate's could take the name, and drop a `#[cfg(test)]` or move a
/// module, so `verus!` is another macro; and an attribute macro could do the same to its item,
/// which it gets with the `cfg`s inside it unevaluated, so that item is the macro's input too
/// ([`Mark::Input`]).
pub fn references(source: &str, verified: bool) -> Result<Found> {
    let tokens = TokenStream::from_str(source)
        .map_err(|error| anyhow!("{error} at line {}", error.span().start().line))?;
    let mut found = Found::default();
    let place = Place {
        verified,
        items: true,
        verus: false,
        assembly: false,
        foreign: false,
        attribute: false,
        arguments: false,
        opaque: false,
    };
    walk(tokens, place, &mut found);
    Ok(found)
}

/// What `source`, an assembly file, holds, comments included: each word that is a restricted
/// name, and each that is a privileged instruction, in any case, and each line with a directive
/// that includes a file, or its name ([`includes`]), with what pastes a word together
/// ([`pastes`]), or that ends with a backslash, which the C preprocessor splices to the next line,
/// joining what ends one to what starts the other.
pub fn assembly(source: &str) -> Found {
    let mut found = Found::default();
    for (index, line) in source.lines().enumerate() {
        found.uses.extend(words(line).map(|name| Reference {
            line: index + 1,
            name,
            assembly: true,
        }));
        (found.privileged).extend(instructions(line).map(|name| (index + 1, name)));
        (found.unread)
            .extend((includes(line).chain(pastes(line, false))).map(|what| (index + 1, what)));
        if line.trim_end().ends_with('\\') {
            found
                .unread
                .push((index + 1, "\\ at the end of a line".to_owned()));
        }
    }
    found
}

/// Where [`walk`] scans.
#[derive(Clone, Copy)]
struct Place {
    /// Whether the file is a verified crate's, where a bare `verus!` is Verus's ([`references`]).
    verified: bool,
    /// Whether the tokens are a module's items ([`references`]).
    items: bool,
    /// Whether they're in Verus's `verus!`.
    verus: bool,
    /// Whether they're an assembly macro's arguments.
    assembly: bool,
    /// Whether they're an extern block's items, whose names are their symbols' ([`symbol`]).
    foreign: bool,
    /// Whether they're an attribute's tokens, outer or inner.
    attribute: bool,
    /// Whether they're a macro's arguments, but for Verus's `verus!`'s, whose items the scan reads
    /// as a module's: the macro decides where an attribute among them goes.
    arguments: bool,
    /// Whether they're input to a macro other than Verus's `verus!`: its arguments, an attribute's
    /// tokens, the item that an attribute macro gets ([`Mark::Input`]), or a `macro_rules!`
    /// definition, where `cfg` means nothing until the macro puts the tokens somewhere: so no test
    /// is skipped there.
    opaque: bool,
}

/// What an item's outer attributes make of it ([`marked_item`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mark {
    /// One holds `cfg(test)`, which rustc evaluates before any attribute macro gets the item: the
    /// item is a test's, which the scan skips.
    Test,
    /// Outside the verified crates, one may be an attribute macro's ([`attribute_macro`]), which
    /// gets the item with the `cfg`s inside it unevaluated, and may put its tokens anywhere, a
    /// module's in a file among them: the item is that macro's input, and not a module's items.
    Input,
}

/// Scans `tokens`, at `place`.
fn walk(tokens: TokenStream, place: Place, found: &mut Found) {
    let tokens: Vec<_> = tokens.into_iter().collect();
    let text = |j: usize| tokens.get(j).map(ToString::to_string).unwrap_or_default();
    // A `#![cfg(test)]` among the leading inner attributes makes the module or block a test's.
    // The attributes themselves are scanned like the rest.
    let mut j = 0;
    while !place.opaque && is_punct(&tokens, j, '#') && is_punct(&tokens, j + 1, '!') {
        if matches!(tokens.get(j + 2), Some(TokenTree::Group(attribute)) if cfg_test(attribute)) {
            return;
        }
        j += 3;
    }
    let mut i = 0;
    while i < tokens.len() {
        if !place.opaque
            && let Some((mark, end)) = marked_item(&tokens, i, place.verified)
        {
            if mark == Mark::Input {
                let item = tokens[i..end].iter().cloned().collect();
                let input = Place {
                    items: false,
                    opaque: true,
                    ..place
                };
                walk(item, input, found);
            }
            i = end;
            continue;
        }
        let line = tokens[i].span().start().line;
        match &tokens[i] {
            TokenTree::Group(group) => {
                // A macro's arguments, after its name and `!`, rather than an attribute's.
                let bang = i >= 2
                    && is_punct(&tokens, i - 1, '!')
                    && matches!(tokens[i - 2], TokenTree::Ident(_));
                // The arguments of `asm!`, or of `core::arch::asm!`.
                let invoked = bang && assembly_macro(&tokens[i - 2]);
                // An inline module's body, and that of a `verus!` that no path qualifies in a
                // verified crate.
                let module =
                    i >= 2 && text(i - 2) == "mod" && group.delimiter() == Delimiter::Brace;
                let verus = place.verified
                    && bang
                    && unraw(&text(i - 2)) == "verus"
                    && (i < 3 || !is_punct(&tokens, i - 3, ':'));
                // Another macro's arguments, or a `macro_rules!` definition's rules.
                let input = (bang && !verus)
                    || (i >= 3 && is_punct(&tokens, i - 2, '!') && text(i - 3) == "macro_rules");
                // An attribute's tokens, outer or inner, which a macro's would get as input.
                let attribute = group.delimiter() == Delimiter::Bracket
                    && i >= 1
                    && (is_punct(&tokens, i - 1, '#')
                        || (i >= 2
                            && is_punct(&tokens, i - 1, '!')
                            && is_punct(&tokens, i - 2, '#')));
                // An extern block's items, after `extern` and any ABI ([`read_extern`]).
                let foreign = group.delimiter() == Delimiter::Brace
                    && i >= 1
                    && (text(i - 1) == "extern"
                        || (i >= 2
                            && text(i - 2) == "extern"
                            && matches!(tokens[i - 1], TokenTree::Literal(_))));
                if invoked {
                    found.unread.extend(templates(group.stream()));
                }
                // In a macro's arguments, where the macro decides what an attribute unmangles,
                // `no_mangle` is unread wherever it is.
                if attribute && !place.arguments && is_punct(&tokens, i - 1, '#') {
                    attributed(&tokens, i, found);
                } else if attribute
                    && !place.arguments
                    && unmangles(&group.stream().into_iter().collect::<Vec<_>>())
                {
                    // An inner attribute, whose item is what holds it.
                    found.unread.push((line, "#![no_mangle]".to_owned()));
                }
                let inner = Place {
                    items: place.items && (module || (verus && !place.verus)),
                    verus: place.verus || verus,
                    assembly: place.assembly || invoked,
                    foreign,
                    attribute: place.attribute || attribute,
                    arguments: place.arguments || (bang && !verus),
                    opaque: place.opaque || input || attribute,
                    ..place
                };
                walk(group.stream(), inner, found);
            }
            TokenTree::Ident(ident) => {
                let name = unraw(&ident.to_string());
                if name == "include" {
                    found.unread.push((line, format!("{ident}!")));
                } else if name == "no_mangle" && (!place.attribute || place.arguments) {
                    // In a macro's arguments, or anywhere a macro could put it in an attribute.
                    found.unread.push((line, name));
                } else if name == "export_name" || name == "link_name" {
                    unmangled(&tokens, i, found);
                } else if ident == "extern" && (place.arguments || !read_extern(&tokens, i)) {
                    // In a macro's arguments, the macro decides what block `extern` goes before.
                    let rest = (tokens[i + 1..].iter())
                        .take_while(|token| !matches!(token, TokenTree::Group(_)))
                        .take(2)
                        .map(ToString::to_string);
                    let what = format!("extern {}", rest.collect::<Vec<_>>().join(" "));
                    found.unread.push((line, what.trim_end().to_owned()));
                } else if place.foreign && is_punct(&tokens, i + 1, '!') {
                    // A macro's invocation among an extern block's items, which could declare one.
                    found
                        .unread
                        .push((line, format!("{name}! in an extern block")));
                } else if ident == "mod" && !place.items {
                    found.unread.push((line, "mod".to_owned()));
                } else if ident == "as"
                    && i > 0
                    && assembly_macro(&tokens[i - 1])
                    && text(i + 1) != "_"
                {
                    // An assembly macro under another name, whose literals the scan wouldn't read.
                    found
                        .unread
                        .push((line, format!("{} as {}", text(i - 1), text(i + 1))));
                } else if let Some(name) = named(&name, &RESTRICTED) {
                    found.uses.push(Reference {
                        line,
                        name,
                        assembly: false,
                    });
                } else if let Some(&(_, instruction)) =
                    (INTRINSICS.iter()).find(|(intrinsic, _)| *intrinsic == name)
                {
                    found.privileged.push((line, instruction));
                } else if place.foreign {
                    declared(&tokens, i, found);
                }
            }
            TokenTree::Literal(literal) if place.assembly => {
                let text = string(&literal.to_string()).unwrap_or_default();
                found.uses.extend(words(&text).map(|name| Reference {
                    line,
                    name,
                    assembly: true,
                }));
                (found.privileged).extend(instructions(&text).map(|name| (line, name)));
                (found.unread)
                    .extend((includes(&text).chain(pastes(&text, true))).map(|what| (line, what)));
            }
            TokenTree::Punct(punct)
                if place.foreign
                    && punct.as_char() == '$'
                    && !matches!(text(i.wrapping_sub(1)).as_str(), "fn" | "static" | "mut") =>
            {
                // A metavariable or a repetition among an extern block's items, which could
                // declare one; a declared name that one gives is unread already ([`declared`]).
                found.unread.push((line, "$ in an extern block".to_owned()));
            }
            _ => {}
        }
        i += 1;
    }
}

/// What the outer attributes of the item that starts at `i` in `tokens` make of it ([`Mark`]), and
/// where it ends, if they make it something and, past its qualifiers, it declares something, such
/// as a function, a module, an impl, or an import, which ends where the trust report's reading of
/// items says, past a signature's macros ([`item_end`]). A statement, a field, an arm, or a macro
/// invocation under such attributes counts as code, so that a misread end never hides what follows
/// it. `verified` says whether the file is a verified crate's ([`references`]).
fn marked_item(tokens: &[TokenTree], i: usize, verified: bool) -> Option<(Mark, usize)> {
    let text = |j: usize| tokens.get(j).map(ToString::to_string).unwrap_or_default();
    let (mut k, mut test, mut input) = (i, false, false);
    while is_punct(tokens, k, '#') {
        let Some(TokenTree::Group(attribute)) = tokens.get(k + 1) else {
            return None;
        };
        test |= cfg_test(attribute);
        input |= !verified && attribute_macro(&attribute.stream().into_iter().collect::<Vec<_>>());
        k += 2;
    }
    let mark = match (test, input) {
        (true, _) => Mark::Test,
        (false, true) => Mark::Input,
        (false, false) => return None,
    };
    // Past `pub` and its scope, `unsafe`, `async`, `default`, and `extern` and its ABI.
    let start = k;
    while matches!(
        text(k).as_str(),
        "pub" | "unsafe" | "async" | "default" | "extern"
    ) || (k > start && text(k - 1) == "pub" && is_group(tokens, k, Delimiter::Parenthesis))
        || (k > start
            && text(k - 1) == "extern"
            && matches!(tokens.get(k), Some(TokenTree::Literal(_))))
    {
        k += 1;
    }
    let keyword = text(k);
    // `union` and `macro_rules` are keywords only in a declaration, so elsewhere, as in a match
    // arm's binding, they're names: a union's name, which a guard's `if` isn't, comes before its
    // fields, its generics, or its `where`.
    let name = match keyword.as_str() {
        "union" => {
            !(matches!(tokens.get(k + 1), Some(TokenTree::Ident(name)) if name != "if")
                && (is_group(tokens, k + 2, Delimiter::Brace)
                    || is_punct(tokens, k + 2, '<')
                    || text(k + 2) == "where"))
        }
        "macro_rules" => !is_punct(tokens, k + 1, '!'),
        _ => false,
    };
    let const_fn =
        keyword == "const" && matches!(text(k + 1).as_str(), "fn" | "unsafe" | "async" | "extern");
    let inline_const = keyword == "const" && is_group(tokens, k + 1, Delimiter::Brace);
    let declares = const_fn
        || (!inline_const && !name && ITEMS.contains(&keyword.as_str()))
        || (start..k).any(|q| text(q) == "extern");
    declares.then(|| {
        let at_semicolon = !const_fn && matches!(keyword.as_str(), "const" | "static" | "type");
        let generics = const_fn
            || matches!(
                keyword.as_str(),
                "fn" | "impl" | "trait" | "struct" | "enum" | "union"
            );
        (mark, item_end(tokens, k, at_semicolon, generics))
    })
}

/// Where the item that starts at `start` in `tokens` ends, as [`end`] reads it with `at_semicolon`
/// and `generics`, but past the braces of a macro in its signature, as in `-> unit!{}`, which
/// `end` would take for the item's body.
fn item_end(tokens: &[TokenTree], start: usize, at_semicolon: bool, generics: bool) -> usize {
    let mut last = end(tokens, start, at_semicolon, generics);
    loop {
        // The braces that `end` stopped after, before any `;`, if a macro takes them: `name!{}`.
        let semicolon = last > 0 && is_punct(tokens, last - 1, ';');
        let braces = last.saturating_sub(1 + usize::from(semicolon));
        let invoked = braces >= 2
            && is_group(tokens, braces, Delimiter::Brace)
            && is_punct(tokens, braces - 1, '!')
            && matches!(tokens[braces - 2], TokenTree::Ident(_));
        let next = end(tokens, braces + 1, at_semicolon, generics);
        if !invoked || next <= last {
            return last;
        }
        last = next;
    }
}

/// Whether `attribute`, the tokens in an attribute's brackets, may be an attribute macro's: it isn't
/// one of rustc's inert attributes ([`BUILT_IN`]), or it's a `cfg_attr` or an `unsafe(...)` that
/// holds one that may be.
fn attribute_macro(attribute: &[TokenTree]) -> bool {
    let Some(first) = attribute.first() else {
        return false;
    };
    // A path from the crate root, `::name`, isn't one of rustc's.
    let TokenTree::Ident(first) = first else {
        return true;
    };
    // Nor is any other path, a tool's such as `rustfmt::skip` among them: under
    // `#![no_implicit_prelude]`, which a module inherits from its parents' files, `rustfmt` is
    // whatever the module names so.
    if is_punct(attribute, 1, ':') {
        return true;
    }
    let name = unraw(&first.to_string());
    match (name.as_str(), attribute.get(1)) {
        // The attributes after the predicate.
        ("cfg_attr", Some(TokenTree::Group(arguments))) => {
            let arguments: Vec<_> = arguments.stream().into_iter().collect();
            (arguments
                .split(|token| matches!(token, TokenTree::Punct(punct) if punct.as_char() == ',')))
            .skip(1)
            .any(attribute_macro)
        }
        ("unsafe", Some(TokenTree::Group(inner))) => {
            attribute_macro(&inner.stream().into_iter().collect::<Vec<_>>())
        }
        (other, _) => !BUILT_IN.contains(&other),
    }
}

/// Whether `token` names a macro whose string literals are assembly ([`ASSEMBLY`]).
fn assembly_macro(token: &TokenTree) -> bool {
    let TokenTree::Ident(name) = token else {
        return false;
    };
    ASSEMBLY.contains(&unraw(&name.to_string()).as_str())
}

/// The templates among `arguments`, an assembly macro's, that aren't a string literal, each with
/// its line and the tokens that it starts with: assembly from elsewhere, such as what `concat!`,
/// `include_str!`, or a metavariable gives. The templates are the arguments before the first
/// operand or option, which starts, past its attributes, with one of [`OPERANDS`], or with a
/// name and `=`.
fn templates(arguments: TokenStream) -> Vec<(usize, String)> {
    let tokens: Vec<_> = arguments.into_iter().collect();
    let mut found = Vec::new();
    for argument in
        tokens.split(|token| matches!(token, TokenTree::Punct(punct) if punct.as_char() == ','))
    {
        let mut k = 0;
        while is_punct(argument, k, '#') && is_group(argument, k + 1, Delimiter::Bracket) {
            k += 2;
        }
        let argument = &argument[k..];
        let Some(first) = argument.first() else {
            continue;
        };
        let literal = argument.len() == 1 && matches!(first, TokenTree::Literal(_));
        let operand = matches!(first, TokenTree::Ident(name)
            if OPERANDS.contains(&name.to_string().as_str()) || is_punct(argument, 1, '='));
        // The templates come first. An operand's expression may hold commas in its generics,
        // which aren't a group, so nothing after the first operand is split further.
        if operand {
            break;
        }
        if !literal {
            let start = (argument.iter())
                .take_while(|token| !matches!(token, TokenTree::Group(_)))
                .map(ToString::to_string)
                .collect();
            found.push((first.span().start().line, start));
        }
    }
    found
}

/// Whether the token at `j` in `tokens` is a group with `delimiter`.
fn is_group(tokens: &[TokenTree], j: usize, delimiter: Delimiter) -> bool {
    matches!(tokens.get(j), Some(TokenTree::Group(group)) if group.delimiter() == delimiter)
}

/// The restricted names among the words of `text`, its runs of letters, digits, and underscores,
/// in any case, and with or without an AT&T size suffix, `l` or `q`, as in `vmwriteq`, and those
/// that are restricted in assembly alone ([`IN_ASSEMBLY`]).
fn words(text: &str) -> impl Iterator<Item = &'static str> + '_ {
    (text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))).filter_map(|word| {
        let word = word.to_ascii_lowercase();
        named(&word, &RESTRICTED)
            .or_else(|| named(word.strip_suffix(['l', 'q'])?, &RESTRICTED))
            .or_else(|| named(&word, &IN_ASSEMBLY))
    })
}

/// The privileged instructions among the words of `text`, as [`words`] reads them, with or without
/// any AT&T size suffix, `b`, `w`, `l`, or `q`, as in `outb` or `lgdtq`. A register's name is a
/// word too, as in `mov cr3, rax`, and so is an operand's, as in `{cr3}`.
fn instructions(text: &str) -> impl Iterator<Item = &'static str> + '_ {
    (text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))).filter_map(|word| {
        let word = word.to_ascii_lowercase();
        let privileged = |word: &str| PRIVILEGED.iter().copied().find(|&name| name == word);
        privileged(&word).or_else(|| privileged(word.strip_suffix(['b', 'w', 'l', 'q'])?))
    })
}

/// The name in `names` that `name` is, if any.
fn named(name: &str, names: &[(&'static str, &str)]) -> Option<&'static str> {
    (names.iter())
        .map(|&(restricted, _)| restricted)
        .find(|&restricted| restricted == name)
}

/// The directives in `text`, assembly, that include a file: each word that names one
/// ([`INCLUDES`]), in any case, with the `.` or `#` before it, if any, as in `.include`, and alone
/// otherwise, as in `# include` or `.irp d, include`, which makes `.\d` one. One put together from
/// parts is what [`pastes`] reports, as in `.inc\()lude`.
fn includes(text: &str) -> impl Iterator<Item = String> {
    let letter = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut found = Vec::new();
    let mut before = None;
    for piece in text.split_inclusive(|c: char| !letter(c)) {
        let word = (piece.trim_end_matches(|c: char| !letter(c))).to_ascii_lowercase();
        if INCLUDES.contains(&word.as_str()) {
            let sign = before.filter(|&c| matches!(c, '.' | '#'));
            found.push(sign.map_or(String::new(), String::from) + &word);
        }
        before = piece.chars().next_back();
    }
    found.into_iter()
}

/// What in `text`, assembly, pastes a word together, each as written:
/// - the word `altmacro` or `mri`, in any case, as `.altmacro` or `.mri`, which name directives
///   under which a macro's body names its arguments without a backslash, whether written out or
///   put together, as in `.irp d, altmacro`;
/// - if not `operands`, as in an assembly file, `##`, with which the C preprocessor pastes;
/// - each word that's partly what the scan can't read: a macro's argument (`\name`, whose name may
///   hold `.` and `$`, and in an assembly file, `&name` or `&name&`), a counter (`\@`, `\+`), a
///   separator (`\()`, or any `\(text)`), quotes inside a word, which LLVM drops from a macro's
///   arguments, as in `h"lt"`, or if `operands`, as in an assembly macro's templates, an operand
///   (`{}`), as in `dr\n`, `\a\()\b`, `cr{n}`, or `inc\()lude`, unless what's written of it rules
///   out every restricted name, privileged instruction, and directive that this or [`includes`]
///   reports: no two of those parts are next to each other, and no run of what's written between
///   them is part of a name ([`could_paste`]), as in `exception_stub_\vector`.
///
/// A part on its own, as in `push \register`, is a word that the macro's arguments or the operand
/// spell out, which the scan reads where they're written, a word that it reports here among them,
/// or as a symbol ([`symbol`]).
fn pastes(text: &str, operands: bool) -> Vec<String> {
    let mut found = Vec::new();
    for word in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        let word = word.to_ascii_lowercase();
        if matches!(word.as_str(), "altmacro" | "mri") {
            found.push(format!(".{word}"));
        }
    }
    if !operands && text.contains("##") {
        found.push("##".to_owned());
    }
    let chars: Vec<char> = text.chars().collect();
    let letter = |j: usize| (chars.get(j)).is_some_and(|&c| c.is_ascii_alphanumeric() || c == '_');
    // How long the name of a macro's argument that starts at `j` is.
    let name =
        |j: usize| (j..).take_while(|&k| letter(k) || matches!(chars.get(k), Some('.' | '$')));
    // The length of the operand that starts at `j`, from `{` to `}`, if one does.
    let operand = |j: usize| {
        let opens = operands && chars.get(j) == Some(&'{') && chars.get(j + 1) != Some(&'{');
        let end = opens.then(|| chars[j..].iter().position(|&c| c == '}'));
        end.flatten().map(|end| end + 1)
    };
    // The length of the part that the scan can't read that starts at `j`, if one does.
    let unreadable = |j: usize| match chars.get(j) {
        Some('\\') => match chars.get(j + 1) {
            Some('(') => Some(
                (chars[j..].iter().position(|&c| c == ')')).map_or(chars.len() - j, |end| end + 1),
            ),
            Some('@' | '+') => Some(2),
            Some('{') => operand(j + 1).map(|length| length + 1),
            _ => {
                let length = name(j + 1).count();
                (length > 0).then_some(length + 1)
            }
        },
        Some('&') if !operands => {
            let named = (chars.get(j + 1))
                .is_some_and(|&c| c.is_ascii_alphabetic() || matches!(c, '_' | '.' | '$'));
            let length = name(j + 1).count();
            named.then(|| length + 1 + usize::from(chars.get(j + 1 + length) == Some(&'&')))
        }
        _ => operand(j),
    };
    // The word that starts at `start`: its runs of what's written, the last one so far, how many
    // parts of it the scan can't read, and whether two of those are next to each other.
    let (mut start, mut runs, mut parts, mut adjacent) = (0, vec![String::new()], 0, false);
    let mut i = 0;
    while i <= chars.len() {
        let quotes = (i..).take_while(|&j| chars.get(j) == Some(&'"')).count();
        let joint =
            quotes > 0 && i > start && (letter(i + quotes) || unreadable(i + quotes).is_some());
        let part = if joint { Some(quotes) } else { unreadable(i) };
        if let Some(length) = part {
            adjacent |= parts > 0 && runs.last().is_some_and(String::is_empty);
            parts += 1;
            runs.push(String::new());
            i += length;
        } else if letter(i) {
            runs.last_mut().expect("a word has a run").push(chars[i]);
            i += 1;
        } else {
            let pasting = |run: &String| !run.is_empty() && could_paste(run);
            if parts > 0 && (adjacent || runs.iter().any(pasting)) {
                found.push(chars[start..i].iter().collect());
            }
            // `{{` and `}}` are a brace each, which starts or ends no operand.
            let brace = operands
                && matches!(chars.get(i), Some('{' | '}'))
                && chars.get(i + 1) == chars.get(i);
            i += 1 + usize::from(brace);
            (start, runs, parts, adjacent) = (i, vec![String::new()], 0, false);
        }
    }
    found
}

/// Whether `run`, letters, digits, and underscores written in a word that's partly pasted
/// ([`pastes`]), could be part of a restricted name, a privileged instruction, or a directive that
/// [`pastes`] or [`includes`] reports, in any case and with any AT&T size suffix.
fn could_paste(run: &str) -> bool {
    let run = run.to_ascii_lowercase();
    let names = (RESTRICTED.iter().chain(&IN_ASSEMBLY).map(|&(name, _)| name))
        .chain(PRIVILEGED.iter().copied())
        .chain(INCLUDES)
        .chain(["altmacro", "mri"]);
    (names.flat_map(|name| ["", "b", "w", "l", "q"].map(|suffix| format!("{name}{suffix}"))))
        .any(|name| name.contains(&run))
}

/// Records the symbol that the outer attribute at `i` in `tokens` names, which a `sym` operand
/// pastes into assembly as it's written ([`symbol`]), if it's `no_mangle` ([`unmangles`]): past
/// the item's other attributes and its qualifiers, the name of the function or static that it
/// declares ([`declared`]). Under it, another item, such as a struct or an impl, has no symbol,
/// and what the scan can't read is unread, such as a macro's invocation, a metavariable, which
/// could be the item, or nothing, as at the end of a repetition.
fn attributed(tokens: &[TokenTree], i: usize, found: &mut Found) {
    let Some(TokenTree::Group(attribute)) = tokens.get(i) else {
        return;
    };
    if !unmangles(&attribute.stream().into_iter().collect::<Vec<_>>()) {
        return;
    }
    let text = |j: usize| tokens.get(j).map(ToString::to_string).unwrap_or_default();
    let mut k = i + 1;
    while (is_punct(tokens, k, '#') && is_group(tokens, k + 1, Delimiter::Bracket))
        || matches!(
            text(k).as_str(),
            "pub" | "unsafe" | "safe" | "extern" | "const" | "async" | "default"
        )
        || (text(k - 1) == "pub" && is_group(tokens, k, Delimiter::Parenthesis))
        || (text(k - 1) == "extern" && matches!(tokens.get(k), Some(TokenTree::Literal(_))))
    {
        k += if is_punct(tokens, k, '#') { 2 } else { 1 };
    }
    match text(k).as_str() {
        "fn" | "static" => declared(tokens, k, found),
        "struct" | "enum" | "union" | "type" | "trait" | "impl" | "mod" | "use" => {}
        what => {
            let line = attribute.span().start().line;
            let what = format!("#[no_mangle] {what}");
            found.unread.push((line, what.trim_end().to_owned()));
        }
    }
}

/// Whether `attribute`, the tokens in an attribute's brackets, is `no_mangle`, or a `cfg_attr` or
/// an `unsafe(...)` that holds it.
fn unmangles(attribute: &[TokenTree]) -> bool {
    let Some(TokenTree::Ident(first)) = attribute.first() else {
        return false;
    };
    match (unraw(&first.to_string()).as_str(), attribute.get(1)) {
        // The attributes after the predicate.
        ("cfg_attr", Some(TokenTree::Group(arguments))) => {
            let arguments: Vec<_> = arguments.stream().into_iter().collect();
            (arguments
                .split(|token| matches!(token, TokenTree::Punct(punct) if punct.as_char() == ',')))
            .skip(1)
            .any(unmangles)
        }
        ("unsafe", Some(TokenTree::Group(inner))) => {
            unmangles(&inner.stream().into_iter().collect::<Vec<_>>())
        }
        ("no_mangle", _) => true,
        _ => false,
    }
}

/// Records the name that the `export_name` or `link_name` at `i` in `tokens` gives, anywhere, as in
/// an attribute or a macro's arguments, which could put it in one ([`symbol`]), and where it's no
/// string literal, as in `export_name = $symbol`, or it's no name, that the scan can't read it.
fn unmangled(tokens: &[TokenTree], i: usize, found: &mut Found) {
    let line = tokens[i].span().start().line;
    let value = match &tokens[i + 1..] {
        [TokenTree::Punct(equals), TokenTree::Literal(literal), ..] if equals.as_char() == '=' => {
            string(&literal.to_string())
        }
        _ => None,
    };
    match value {
        Some(value) => symbol(&value, line, false, found),
        None => {
            // What gives the name, up to any group or comma.
            let rest = (tokens[i + 1..].iter())
                .skip_while(|token| is_punct(std::slice::from_ref(token), 0, '='))
                .take_while(|token| {
                    !matches!(token, TokenTree::Group(_))
                        && !is_punct(std::slice::from_ref(token), 0, ',')
                })
                .map(ToString::to_string)
                .collect::<String>();
            found.unread.push((line, format!("{} = {rest}", tokens[i])));
        }
    }
}

/// Whether the `extern` at `i` in `tokens`, outside a macro's arguments ([`Place::arguments`]), is
/// one whose items the scan reads as an extern block's ([`Place::foreign`]): one before `crate`, or
/// before a function or a block of items after any ABI that a literal gives. A metavariable after
/// it could give the block, or after the ABI, its items.
fn read_extern(tokens: &[TokenTree], i: usize) -> bool {
    let item = |j: usize| {
        is_group(tokens, j, Delimiter::Brace)
            || matches!(tokens.get(j), Some(TokenTree::Ident(ident)) if ident == "fn")
    };
    matches!(tokens.get(i + 1), Some(TokenTree::Ident(ident)) if ident == "crate")
        || item(i + 1)
        || (matches!(tokens.get(i + 1), Some(TokenTree::Literal(_))) && item(i + 2))
}

/// Records the name of the function or static that `tokens` declare at `k`, if they do, whose
/// symbol it is: an extern block's item, or one under `no_mangle` ([`symbol`]). A name that a
/// metavariable gives, which the scan can't read, is unread.
fn declared(tokens: &[TokenTree], k: usize, found: &mut Found) {
    let text = |j: usize| tokens.get(j).map(ToString::to_string).unwrap_or_default();
    let keyword = text(k);
    if !matches!(keyword.as_str(), "fn" | "static") {
        return;
    }
    let j = if keyword == "static" && text(k + 1) == "mut" {
        k + 2
    } else {
        k + 1
    };
    match tokens.get(j) {
        Some(TokenTree::Ident(name)) => {
            symbol(
                &unraw(&name.to_string()),
                name.span().start().line,
                true,
                found,
            );
        }
        Some(dollar @ TokenTree::Punct(punct)) if punct.as_char() == '$' => {
            let line = dollar.span().start().line;
            found
                .unread
                .push((line, format!("{keyword} ${}", text(j + 1))));
        }
        _ => {}
    }
}

/// Records `name`, the name at `line` of a symbol that rustc doesn't mangle, which a `sym` operand
/// pastes into assembly as it's written: as each privileged instruction that it is, and each
/// restricted name, in any case and with any AT&T size suffix ([`instructions`], [`words`]), but
/// for the restricted name that an `identifier` is, which is a use already; and as unread, as in a
/// template, each directive in it that includes a file ([`includes`]), such as `.include`, and what
/// in it pastes a word together ([`pastes`]), such as `h\()lt` or `mri`.
fn symbol(name: &str, line: usize, identifier: bool, found: &mut Found) {
    (found.privileged).extend(instructions(name).map(|instruction| (line, instruction)));
    if !(identifier && named(name, &RESTRICTED).is_some()) {
        found.uses.extend(words(name).map(|name| Reference {
            line,
            name,
            assembly: true,
        }));
    }
    (found.unread).extend((includes(name).chain(pastes(name, true))).map(|what| (line, what)));
}

/// The text of `literal`, a literal as written, if it's a string: plain, raw, byte, or C, with its
/// escapes resolved, so that `"vmresume\nvmlaunch"` holds two words.
fn string(literal: &str) -> Option<String> {
    let literal = literal.strip_prefix(['b', 'c']).unwrap_or(literal);
    if let Some(raw) = literal.strip_prefix('r') {
        let hashes = &raw[..raw.len() - raw.trim_start_matches('#').len()];
        let quoted = raw.strip_prefix(hashes)?.strip_suffix(hashes)?;
        return (quoted.strip_prefix('"')?.strip_suffix('"')).map(str::to_owned);
    }
    let quoted = literal.strip_prefix('"')?.strip_suffix('"')?;
    let mut text = String::new();
    let mut chars = quoted.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            text.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => text.push('\n'),
            Some('r') => text.push('\r'),
            Some('t') => text.push('\t'),
            Some('0') => text.push('\0'),
            Some('x') => {
                let code: String = chars.by_ref().take(2).collect();
                text.extend(u8::from_str_radix(&code, 16).ok().map(char::from));
            }
            Some('u') => {
                // Underscores may follow the digits, as in `\u{0_076}`.
                let code: String = (chars.by_ref().skip(1).take_while(|&c| c != '}'))
                    .filter(|&c| c != '_')
                    .collect();
                text.extend(u32::from_str_radix(&code, 16).ok().and_then(char::from_u32));
            }
            // A line continuation: the line break and the next line's indentation drop out.
            Some(c) if c.is_whitespace() => chars = chars.as_str().trim_start().chars(),
            Some(c) => text.push(c),
            None => {}
        }
    }
    Some(text)
}

#[cfg(test)]
mod tests;
