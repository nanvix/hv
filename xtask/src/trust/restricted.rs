// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Finds the uses of restricted names: the names of instructions that a review fact confines to a
//! few files, of the wrappers that execute them, of a load, and of a ghost value's maker. Only the
//! files that docs/TRUSTED.md's "Restricted names" table lists may use one.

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
/// those. T1's is that TranslateGva's walk loads a word of RAM only where the child's address space
/// maps it: `load_ram` is hv-paging's load for that walk, and hv-partition's port to it. T4's is
/// that each CPU has one slot for its checks before an entry (hv-virt's `CheckSlot`), so that a
/// check's token is of the CPU's latest one: `check_slot` is the one function that makes a slot, and
/// only hv-svm's run takes a check back from a loan of one (`callers_check`), for its first VMRUN.
const RESTRICTED: [(&str, &str); 15] = [
    ("callers_check", "T4"),
    ("check_slot", "T4"),
    ("enter_checked", "T8"),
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

/// The assembler directives that bring in a file, in any case.
const INCLUDES: [&str; 3] = [".include", "#include", ".incbin"];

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
/// - the uses of restricted names: each identifier that is one, raw or not, and each word of the
///   string literals that `asm!`, `global_asm!`, and `naked_asm!` are given that is one, or one of
///   [`IN_ASSEMBLY`], in any case ([`words`]). Comments, doc comments among them, and other
///   literals hold none;
/// - where it brings in code that the scan doesn't read: the identifier `include`, raw or not,
///   through which `include!` reads a file; the keyword `mod` anywhere but among a module's items,
///   such as in a function or a macro, where the trust report's walk doesn't follow a declaration
///   to its file; an assembly macro renamed with `as`; and in an assembly macro's arguments, a
///   template that isn't a string literal ([`templates`]), a control or debug register whose number
///   the template is given ([`numbered`]), and a directive that includes a file ([`INCLUDES`]). A
///   module's items are a file's, an inline module's among them, and an outermost Verus `verus!`'s
///   among them, as in `blind_spots`.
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
        opaque: false,
    };
    walk(tokens, place, &mut found);
    Ok(found)
}

/// What `source`, an assembly file, holds, comments included: each word that is a restricted
/// name, in any case, and each line with a directive that includes a file ([`INCLUDES`]).
pub fn assembly(source: &str) -> Found {
    let mut found = Found::default();
    for (index, line) in source.lines().enumerate() {
        found.uses.extend(words(line).map(|name| Reference {
            line: index + 1,
            name,
            assembly: true,
        }));
        found.unread.extend(
            includes(line)
                .chain(numbered(line))
                .map(|what| (index + 1, what)),
        );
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
                if invoked {
                    found.unread.extend(templates(group.stream()));
                }
                let inner = Place {
                    items: place.items && (module || (verus && !place.verus)),
                    verus: place.verus || verus,
                    assembly: place.assembly || invoked,
                    opaque: place.opaque || input || attribute,
                    ..place
                };
                walk(group.stream(), inner, found);
            }
            TokenTree::Ident(ident) => {
                let name = unraw(&ident.to_string());
                if name == "include" {
                    found.unread.push((line, format!("{ident}!")));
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
                }
            }
            TokenTree::Literal(literal) if place.assembly => {
                let text = string(&literal.to_string()).unwrap_or_default();
                found.uses.extend(words(&text).map(|name| Reference {
                    line,
                    name,
                    assembly: true,
                }));
                found.unread.extend(
                    includes(&text)
                        .chain(numbered(&text))
                        .map(|what| (line, what)),
                );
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

/// The name in `names` that `name` is, if any.
fn named(name: &str, names: &[(&'static str, &str)]) -> Option<&'static str> {
    (names.iter())
        .map(|&(restricted, _)| restricted)
        .find(|&restricted| restricted == name)
}

/// The directives in `text`, assembly, that include a file ([`INCLUDES`]), in any case.
fn includes(text: &str) -> impl Iterator<Item = String> + '_ {
    let text = text.to_ascii_lowercase();
    (INCLUDES.into_iter())
        .filter(move |directive| text.contains(directive))
        .map(str::to_owned)
}

/// The control and debug registers in `text`, assembly, whose number comes from elsewhere, so that
/// [`words`] can't tell which they are: `cr`, `dr`, or `db`, in any case, right before a placeholder,
/// as in `dr{n}`, or before an assembler macro's argument, as in `dr\n`.
fn numbered(text: &str) -> impl Iterator<Item = String> + '_ {
    (text.match_indices(['{', '\\'])).filter_map(|(at, mark)| {
        let word =
            (text[..at].rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))).next()?;
        let register = ["cr", "db", "dr"].contains(&word.to_ascii_lowercase().as_str());
        register.then(|| format!("{word}{mark}"))
    })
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
