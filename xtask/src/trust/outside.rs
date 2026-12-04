// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Finds the code in a verified crate that Verus never sees: items outside `verus!`.

use std::str::FromStr;

use anyhow::{Result, anyhow, ensure};
use proc_macro2::{Delimiter, Group, Spacing, TokenStream, TokenTree};

use super::scan::{impl_type, item};

/// What [`outside`] finds in a file.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Outside {
    /// The items with code that sit outside `verus!`, each with its line: functions, impls, traits,
    /// statics, and macro invocations other than `verus!` and VerusSync's state machines, also in
    /// the blocks of a constant's value or a type definition.
    pub unverified: Vec<(String, usize)>,
    /// The file's declarations of modules with files of their own, `mod name;`, that the crate
    /// compiles outside tests: those without `#[cfg(test)]`, inside `verus!` or not.
    pub modules: Vec<Module>,
}

/// A declaration of a module with a file of its own.
#[derive(Debug, PartialEq, Eq)]
pub struct Module {
    /// The inline modules around the declaration in its file, outermost first.
    pub inline: Vec<String>,
    /// The directories in which those inline modules keep their submodules' files: their names,
    /// or what their `#[path]` attributes say.
    pub dirs: Vec<String>,
    pub name: String,
    /// The file that a `#[path]` attribute names, if any.
    pub path: Option<String>,
    /// Whether a `#[cfg_attr]` may give it a `#[path]`, which the report can't follow.
    pub conditional: bool,
    /// Whether the directories of the inline modules around it start, in a file that isn't a mod-rs
    /// file, from a directory named after the file: unless the outermost one has a `#[path]`,
    /// which starts from the file's own directory, as rustc reads it.
    pub stem: bool,
    /// Whether `verus!` marks the module, so that Verus checks every item in its file, including
    /// the ones that macros make there: it's declared inside `verus!`, or in a module that `verus!`
    /// marks.
    pub marked: bool,
}

/// Where [`items`] scans.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    /// A module's items outside `verus!`, whose code Verus doesn't see.
    Module,
    /// The items inside `verus!`, where only module declarations matter.
    Verus,
    /// A block in a declaration outside `verus!`, such as a constant's value: its items, macro
    /// invocations, and closures are code.
    Block,
}

/// The macros whose bodies Verus verifies, by the bare names that verified crates invoke them by:
/// `verus!`, VerusSync's state machines, and vstd's `struct_with_invariants!`, which wraps what it
/// makes in `verus!`. A path such as `other::verus!` could name any macro, so it counts as code
/// outside `verus!`.
const VERIFIED_MACROS: [&str; 4] = [
    "verus",
    "tokenized_state_machine",
    "state_machine",
    "struct_with_invariants",
];

/// The standard macros that a declaration may invoke, such as `assert!` in
/// `const _: () = { assert!(...); };`: each expands to an expression, and holds no item of its own.
/// Their arguments are code, which the report scans.
const EXPRESSIONS: [&str; 10] = [
    "assert",
    "assert_eq",
    "assert_ne",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "matches",
    "offset_of",
    "panic",
    "unreachable",
];

/// The standard macros that a declaration may invoke whose arguments never run: they expand to a
/// literal or a `bool`.
const OPAQUE: [&str; 11] = [
    "cfg",
    "column",
    "concat",
    "env",
    "file",
    "include_bytes",
    "include_str",
    "line",
    "module_path",
    "option_env",
    "stringify",
];

/// The keywords after which an expression starts: a `!` there negates rather than invokes, as in
/// `if !(...)`, and a `|` opens a closure, as in `&mut || ()`. A postfix `.await` ends one instead,
/// and so does `continue`, which takes no expression. In a condition, braces after `break` are the
/// body rather than its value ([`body_after`]).
const KEYWORDS: [&str; 16] = [
    "as", "async", "break", "dyn", "else", "for", "if", "in", "let", "loop", "match", "move",
    "mut", "return", "unsafe", "while",
];

/// The keywords that start an item, which ends as [`end`] says, rather than a statement, in a
/// block.
pub(super) const ITEMS: [&str; 12] = [
    "const",
    "enum",
    "fn",
    "impl",
    "macro_rules",
    "mod",
    "static",
    "struct",
    "trait",
    "type",
    "union",
    "use",
];

/// Whether `name` is one of the standard macros that a declaration may invoke.
fn standard(name: &str) -> bool {
    EXPRESSIONS.contains(&name) || OPAQUE.contains(&name)
}

/// `name` without the `r#` of a raw identifier: `mod r#type;` is in the file `type.rs`.
pub(super) fn unraw(name: &str) -> String {
    name.strip_prefix("r#").unwrap_or(name).to_owned()
}

/// Whether the report trusts what the macro `name` does by its bare name: so the crate mustn't
/// give that name to a macro of its own. A raw identifier, `r#verus`, is the same name.
fn trusted_name(name: &str) -> bool {
    let name = name.strip_prefix("r#").unwrap_or(name);
    VERIFIED_MACROS.contains(&name) || standard(name)
}

/// Finds the items outside `verus!` in `source`, the file of the module `module`, apart from tests
/// (items under `#[cfg(test)]`) and declarations: `use`, `mod`, `extern crate`, foreign blocks,
/// constants and type definitions (but not the code in them), and `macro_rules!`. It also finds the
/// file's module declarations. `marked` says whether `verus!` marks the module
/// ([`Module::marked`]). It fails on a file that starts with a `#![path]`, which the walk can't
/// follow.
pub fn outside(source: &str, module: &[String], marked: bool) -> Result<Outside> {
    let tokens = TokenStream::from_str(source)
        .map_err(|error| anyhow!("{error} at line {}", error.span().start().line))?;
    let tokens: Vec<_> = tokens.into_iter().collect();
    // A file that `#![cfg(test)]` makes tests holds nothing that the report reads, wherever the
    // attribute sits among its inner ones, as `items` reads it, so its `#![path]` doesn't matter.
    let mut j = 0;
    while is_punct(&tokens, j, '#') && is_punct(&tokens, j + 1, '!') {
        if let Some(TokenTree::Group(attribute)) = tokens.get(j + 2)
            && cfg_test(attribute)
        {
            return Ok(Outside::default());
        }
        j += 3;
    }
    // rustc reads a file's `#![path]` as the module's own `#[path]` once it has loaded the file, so
    // the submodules' files no longer sit in a directory named after it.
    let (file, conditional) = inner_path(&tokens);
    ensure!(
        file.is_none() && !conditional,
        "a #![path] at the top of the file moves its submodules' files, which the trust report \
         doesn't follow: put a #[path] on the module's declaration instead"
    );
    let mut found = Outside::default();
    let mut place = Place {
        path: module.to_vec(),
        depth: module.len(),
        dirs: Vec::new(),
        conditional: false,
        stem: true,
        marked,
    };
    items(&tokens, &mut place, Scope::Module, &mut found);
    Ok(found)
}

/// Finds what in `source`, the file of the module `module`, the report can't see through, at any
/// depth, each with its line:
/// - a `macro_rules!` with a name that the report trusts, raw or not, or that a macro generates
///   (`$name`), which could be one; an `as` before a trusted name, anywhere, since no cast names a
///   type so; an `as` after `verus_verify`, raw or not, whose trusting arguments, such as
///   `external_body`, would hide behind the new name, as in `use ...::verus_verify as vv;`; and a
///   `use` whose tree holds a metavariable other than `$crate`, which could give it any binding;
/// - the identifier `include`, raw or not, through which `include!` reads a file that the report
///   doesn't, and `macro_rules` other than in a definition, or in a macro's arguments: a macro
///   can't make up an identifier, so a macro that would build an `include!` or a `macro_rules!`
///   from what it's given needs it written where this finds it, and a definition that a macro
///   gets can come out under any name. The arguments of an outermost `verus!` among a module's
///   items are items. A macro that passes on `macro_rules` as `$kw! name { ... }` is found by that
///   shape too: a name after the `!`, then rules, or what the macro passes on, which neither an
///   invocation, with its group right after its `!`, nor a negation, such as
///   `$($x &&)* !done`, has;
/// - the identifiers `assume` and `admit`, raw or not, anywhere: main has no call to either, and a
///   macro given one, or a whole call, could make one where the inventory doesn't see it;
/// - the keyword `mod` anywhere but among a module's items, such as in a function or a macro,
///   where the report can't follow a declaration to its file. The module's items are a file's, an
///   inline module's, and an outermost `verus!`'s among them, which the walk follows too.
///
/// It reads tokens and doesn't expand macros, so it can't see an import that a macro assembles
/// from keywords passed to it, `use` and `as` among them, which other code needs too often to
/// reject: such a macro is for review to reject.
///
/// It runs on the verified crates, and on the workspace packages that they build on, whose macros
/// expand in them.
pub fn blind_spots(source: &str, module: &[String]) -> Result<Vec<(String, usize)>> {
    // `items` says whether `tokens` are a module's items, `verus` whether they're in `verus!`, and
    // `args` whether they're in a macro's arguments.
    fn scan(
        tokens: &[TokenTree],
        module: &[String],
        (items, verus, args): (bool, bool, bool),
        found: &mut Vec<(String, usize)>,
    ) {
        let text = |j: usize| tokens.get(j).map(ToString::to_string).unwrap_or_default();
        let add = |found: &mut Vec<_>, name: String, line: usize| {
            found.push((item(module, Some(name)), line));
        };
        for (j, token) in tokens.iter().enumerate() {
            let line = token.span().start().line;
            match token {
                TokenTree::Ident(ident) if ident == "macro_rules" => {
                    let name = named(&text(j + 2), &text(j + 3));
                    if text(j + 1) != "!" || args {
                        add(found, "macro_rules!".to_owned(), line);
                    } else if trusted_name(&name) || name.starts_with('$') {
                        add(found, format!("{name}!"), line);
                    }
                }
                // `$kw! name { ... }` or `$($kw)*! name { ... }`: a definition whose
                // `macro_rules` a macro passes on.
                TokenTree::Punct(punct)
                    if punct.as_char() == '!' && passed_on(tokens, j) && defines(tokens, j + 1) =>
                {
                    add(
                        found,
                        format!("{}!", named(&text(j + 1), &text(j + 2))),
                        line,
                    );
                }
                TokenTree::Ident(ident) if unraw(&ident.to_string()) == "include" => {
                    add(found, format!("{ident}!"), line);
                }
                // `assume` or `admit`, raw or not, anywhere: main has no call to either, and a macro
                // given the name, or a whole call, could make one, as `$op(false)` does with
                // `assume`, where the inventory doesn't see it.
                TokenTree::Ident(ident)
                    if matches!(unraw(&ident.to_string()).as_str(), "assume" | "admit") =>
                {
                    add(found, ident.to_string(), line);
                }
                TokenTree::Ident(ident) if ident == "mod" && !items => {
                    add(found, named(&text(j + 1), &text(j + 2)), line);
                }
                TokenTree::Ident(ident) if ident == "as" && trusted_name(&text(j + 1)) => {
                    add(found, format!("{}!", text(j + 1)), line);
                }
                TokenTree::Ident(ident)
                    if ident == "as"
                        && j > 0
                        && unraw(&text(j - 1)) == "verus_verify"
                        && !matches!(unraw(&text(j + 1)).as_str(), "verus_verify" | "_") =>
                {
                    add(found, format!("verus_verify as {}", text(j + 1)), line);
                }
                // A `use` item, up to its `;`, but not the `use<...>` of precise capturing.
                TokenTree::Ident(ident) if ident == "use" && text(j + 1) != "<" => {
                    let end = (j..tokens.len())
                        .find(|&k| is_punct(tokens, k, ';'))
                        .unwrap_or(tokens.len());
                    if generated(&tokens[j + 1..end]) {
                        add(found, "use".to_owned(), line);
                    }
                }
                TokenTree::Group(group) => {
                    // An inline module's body, and a bare `verus!`'s outside any other.
                    let module_body =
                        j >= 2 && text(j - 2) == "mod" && group.delimiter() == Delimiter::Brace;
                    let verus_body = j >= 2
                        && unraw(&text(j - 2)) == "verus"
                        && text(j - 1) == "!"
                        && (j < 3 || text(j - 3) != ":");
                    let outermost_verus = items && verus_body && !verus;
                    let inner = (
                        items && (module_body || outermost_verus),
                        verus || verus_body,
                        args || (j >= 1 && text(j - 1) == "!" && !outermost_verus),
                    );
                    let tokens = group.stream().into_iter().collect::<Vec<_>>();
                    scan(&tokens, module, inner, found);
                }
                _ => {}
            }
        }
    }
    // Whether what comes right before `tokens[bang]` is a metavariable, `$kw`, or a repetition,
    // `$(...)*` with or without a separator, whose tokens a macro gets from its arguments, and
    // that ends with a metavariable, which may give it `macro_rules`, as `$($kw)*` does, directly
    // or through a repetition that ends it, as in `$($($kw)+)+`. One that ends otherwise, as
    // `$($x &&)*` does, ends with what it holds.
    fn passed_on(tokens: &[TokenTree], bang: usize) -> bool {
        fn names(held: &[TokenTree]) -> bool {
            let n = held.len();
            let operator = |o: usize| ['*', '+', '?'].iter().any(|&c| is_punct(held, o, c));
            if n >= 2 && matches!(held[n - 1], TokenTree::Ident(_)) && is_punct(held, n - 2, '$') {
                return true;
            }
            // A repetition at the end: `$(...)`, then a separator, if any, and its operator.
            n >= 3
                && operator(n - 1)
                && [n - 2, n - 3].into_iter().any(|g| {
                    g >= 1
                        && is_punct(held, g - 1, '$')
                        && matches!(&held[g], TokenTree::Group(inner) if inner.delimiter() == Delimiter::Parenthesis
                            && names(&inner.stream().into_iter().collect::<Vec<_>>()))
                })
        }
        let at = |back: usize| bang.checked_sub(back).and_then(|j| tokens.get(j));
        let punct = |back: usize, chars: &[char]| matches!(at(back), Some(TokenTree::Punct(p)) if chars.contains(&p.as_char()));
        let group = |back: usize| match at(back) {
            Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
                names(&g.stream().into_iter().collect::<Vec<_>>())
            }
            _ => false,
        };
        let metavariable = matches!(at(1), Some(TokenTree::Ident(_))) && punct(2, &['$']);
        let repetition = punct(1, &['*', '+', '?'])
            && ((group(2) && punct(3, &['$'])) || (group(3) && punct(4, &['$'])));
        metavariable || repetition
    }
    // Whether `tokens[k..]` are a definition's name, then its rules, either of which a macro may
    // pass on: a metavariable or a repetition. Rules start with a matcher's group and `=>`.
    fn defines(tokens: &[TokenTree], k: usize) -> bool {
        let operator = |o: usize| ['*', '+', '?'].iter().any(|&c| is_punct(tokens, o, c));
        let body = match (tokens.get(k), tokens.get(k + 1)) {
            (Some(TokenTree::Ident(_)), _) => k + 1,
            (Some(TokenTree::Punct(p)), Some(TokenTree::Ident(_))) if p.as_char() == '$' => k + 2,
            // A repetition, `$(...)`, then its separator, if any, and its operator.
            (Some(TokenTree::Punct(p)), Some(TokenTree::Group(_))) if p.as_char() == '$' => {
                match (k + 2..k + 4).find(|&o| operator(o)) {
                    Some(o) => o + 1,
                    None => return true,
                }
            }
            _ => return false,
        };
        match tokens.get(body) {
            Some(TokenTree::Punct(p)) => p.as_char() == '$',
            Some(TokenTree::Group(group)) => {
                let rules: Vec<_> = group.stream().into_iter().collect();
                is_punct(&rules, 0, '$')
                    || (matches!(rules.first(), Some(TokenTree::Group(_)))
                        && is_punct(&rules, 1, '=')
                        && is_punct(&rules, 2, '>'))
            }
            _ => false,
        }
    }
    // Whether `tokens` hold a metavariable, at any depth, other than `$crate`.
    fn generated(tokens: &[TokenTree]) -> bool {
        tokens.iter().enumerate().any(|(k, token)| match token {
            TokenTree::Punct(punct) => {
                punct.as_char() == '$'
                    && !matches!(tokens.get(k + 1), Some(TokenTree::Ident(name)) if name == "crate")
            }
            TokenTree::Group(group) => generated(&group.stream().into_iter().collect::<Vec<_>>()),
            _ => false,
        })
    }
    // A name, or a metavariable, `$` followed by its name.
    fn named(name: &str, next: &str) -> String {
        if name == "$" {
            format!("${next}")
        } else {
            name.to_owned()
        }
    }
    let tokens = TokenStream::from_str(source)
        .map_err(|error| anyhow!("{error} at line {}", error.span().start().line))?;
    let mut found = Vec::new();
    scan(
        &tokens.into_iter().collect::<Vec<_>>(),
        module,
        (true, false, false),
        &mut found,
    );
    Ok(found)
}

/// Where [`items`] is in a file.
struct Place {
    /// The module's path.
    path: Vec<String>,
    /// How many names of `path` make the file's module; the others are inline modules.
    depth: usize,
    /// The directories in which the inline modules around it, if any, keep their submodules'
    /// files: their names, or what their `#[path]` attributes say.
    dirs: Vec<String>,
    /// Whether a `#[cfg_attr]` may give one of those inline modules a `#[path]`, which moves the
    /// files of every module that it declares.
    conditional: bool,
    /// [`Module::stem`] for the modules that it declares.
    stem: bool,
    /// Whether `verus!` marks the module ([`Module::marked`]): an inline one inside `verus!`, or
    /// one in a module that `verus!` marks, such as the file's.
    marked: bool,
}

/// Scans the items in `tokens`, the contents of the module at `place`, in `scope`.
fn items(tokens: &[TokenTree], place: &mut Place, scope: Scope, found: &mut Outside) {
    let text = |j: usize| tokens.get(j).map(ToString::to_string).unwrap_or_default();
    let mut i = 0;
    while i < tokens.len() {
        // The item's attributes, and any inner ones of the module.
        let (mut test, mut file, mut conditional, mut derive) = (false, None, false, false);
        while text(i) == "#" {
            let inner = text(i + 1) == "!";
            let j = if inner { i + 2 } else { i + 1 };
            if let Some(TokenTree::Group(attribute)) = tokens.get(j) {
                // `#![cfg(test)]` makes the whole module tests. The module's other inner
                // attributes aren't the next item's: `outside` and the `mod` arm read a `#![path]`.
                if inner && cfg_test(attribute) {
                    return;
                }
                if !inner {
                    test |= cfg_test(attribute);
                    file = file.or_else(|| path_attribute(attribute));
                    conditional |= under_cfg_attr(attribute, "path");
                    derive |=
                        starts_with(attribute, "derive") || under_cfg_attr(attribute, "derive");
                }
            }
            i = j + 1;
        }
        if i >= tokens.len() {
            break;
        }
        // Past the qualifiers, such as `pub(crate)`, `unsafe`, and `extern "C"`: a group is one only
        // as `pub`'s scope, a literal only as an ABI after `extern`, and `default` only before an
        // item's keyword. So a call that starts a statement, such as `default(...)`, is code.
        let mut k = i;
        while matches!(
            text(k).as_str(),
            "pub" | "unsafe" | "async" | "extern" | "crate"
        ) || (text(k) == "default"
            && matches!(
                text(k + 1).as_str(),
                "fn" | "impl" | "type" | "const" | "unsafe" | "async" | "extern"
            ))
            || (k > i
                && text(k - 1) == "extern"
                && matches!(tokens.get(k), Some(TokenTree::Literal(_))))
            || (k > i
                && text(k - 1) == "pub"
                && matches!(tokens.get(k), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis))
        {
            k += 1;
        }
        let keyword = text(k);
        let line = tokens[i].span().start().line;
        let const_fn = keyword == "const"
            && matches!(text(k + 1).as_str(), "fn" | "unsafe" | "async" | "extern");
        // `const { ... }` in a block is an expression, not a constant that ends at its `;`.
        let inline_const = keyword == "const"
            && matches!(tokens.get(k + 1), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace);
        let declares = const_fn
            || (!inline_const && ITEMS.contains(&keyword.as_str()))
            || (i..k).any(|q| text(q) == "extern");
        let end = if scope == Scope::Block && !declares {
            statement_end(tokens, k)
        } else {
            end(
                tokens,
                k,
                !const_fn
                    && !inline_const
                    && matches!(keyword.as_str(), "const" | "static" | "type"),
                const_fn
                    || matches!(
                        keyword.as_str(),
                        "fn" | "impl" | "trait" | "struct" | "enum" | "union"
                    ),
            )
        };
        if test {
            // In a struct expression's braces, a test-only field ends at its comma: it can't
            // exempt the ones after it. An item or a statement ends where `end` says.
            let field = !declares && keyword != "let";
            let comma = (scope == Scope::Block && field)
                .then(|| list_comma(tokens, k))
                .flatten()
                .filter(|&comma| comma < end);
            i = comma.map_or(end, |comma| comma + 1);
            continue;
        }
        let path = &place.path;
        let mut unverified = |name: String| found.unverified.push((item(path, Some(name)), line));
        match keyword.as_str() {
            "mod" => match tokens.get(k + 2) {
                Some(TokenTree::Group(body)) => {
                    let body: Vec<_> = body.stream().into_iter().collect();
                    // `#[path]` on an inline module names the directory of its submodules' files,
                    // and so does a `#![path]` in it, which rustc reads as one of its attributes.
                    let (inner_file, inner_conditional) = inner_path(&body);
                    let file = file.or(inner_file);
                    let conditional = conditional || inner_conditional;
                    let outermost = place.path.len() == place.depth;
                    let stem = place.stem;
                    place.stem &= !(outermost && file.is_some());
                    place.dirs.push(file.unwrap_or_else(|| unraw(&text(k + 1))));
                    place.path.push(text(k + 1));
                    let outer = place.conditional;
                    place.conditional |= conditional;
                    let marked = place.marked;
                    place.marked |= scope == Scope::Verus;
                    // A module in a block holds items, as any other module does.
                    let scope = if scope == Scope::Block {
                        Scope::Module
                    } else {
                        scope
                    };
                    items(&body, place, scope, found);
                    place.marked = marked;
                    place.conditional = outer;
                    place.stem = stem;
                    place.path.pop();
                    place.dirs.pop();
                }
                _ => found.modules.push(Module {
                    inline: place.path[place.depth..].to_vec(),
                    dirs: place.dirs.clone(),
                    name: unraw(&text(k + 1)),
                    path: file,
                    conditional: conditional || place.conditional,
                    stem: place.stem,
                    marked: place.marked || scope == Scope::Verus,
                }),
            },
            // A macro or an import named like a macro that the report trusts by its name would
            // hide another one behind that name, inside `verus!` or not.
            "macro_rules" if trusted_name(&text(k + 2)) => unverified(format!("{}!", text(k + 2))),
            "use" => renames(&tokens[k..end])
                .into_iter()
                .filter(|name| trusted_name(name))
                .for_each(|name| unverified(format!("{name}!"))),
            // A `verus!` in `verus!` puts its items where it stands, so they're read too. Any other
            // macro's are unmarked: `verus!` marks the items that it reads, and Verus leaves an
            // unmarked item external, unless a module that `verus!` marked holds it. So the items
            // that another macro makes among a module's items in `verus!` escape verification,
            // wherever the macro comes from, and the invocation counts as code outside `verus!`.
            _ if scope == Scope::Verus => match invocation(&tokens[i..end]) {
                Some((name, body)) if name == "verus" => items(&body, place, Scope::Verus, found),
                Some((name, _)) if !place.marked && !VERIFIED_MACROS.contains(&name.as_str()) => {
                    unverified(format!("{name}!"));
                }
                _ => {}
            },
            "const" if const_fn => {
                let name = (k..end).find(|&j| text(j) == "fn").map(|j| text(j + 1));
                unverified(name.unwrap_or_default());
            }
            "fn" | "trait" => unverified(text(k + 1)),
            "static" if text(k + 1) == "mut" => unverified(text(k + 2)),
            "static" => unverified(text(k + 1)),
            "impl" => unverified(impl_type(&tokens[k + 1..end]).unwrap_or_default()),
            // A derive generates impls, whose code Verus doesn't see outside `verus!`.
            "struct" | "enum" | "union" if derive => unverified(text(k + 1)),
            "struct" | "enum" | "union" => definition(&tokens[k..end], place, found),
            "macro_rules" => {}
            // A foreign block, `extern "C" { ... }`, only declares functions and statics, in a
            // module or a block, but their types may hold code, as an array length's block may.
            _ if (i..k).any(|q| text(q) == "extern")
                && matches!(tokens.get(k), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace) =>
            {
                if let Some(TokenTree::Group(group)) = tokens.get(k) {
                    foreign(
                        &group.stream().into_iter().collect::<Vec<_>>(),
                        place,
                        found,
                    );
                }
            }
            _ => match invocation(&tokens[i..end]) {
                // Verus sees `verus!` and the state machines as items of a module.
                Some((name, body)) if scope == Scope::Module && name == "verus" => {
                    items(&body, place, Scope::Verus, found)
                }
                Some((name, _))
                    if scope == Scope::Module && VERIFIED_MACROS.contains(&name.as_str()) => {}
                // A standard macro in a block: the statement may hold more code after it.
                Some((name, _)) if scope == Scope::Block && standard(&name) => {
                    code(&tokens[k..end], place, found)
                }
                Some((name, _)) => unverified(format!("{name}!")),
                // A constant, a type definition, or a statement, which may hold code.
                None => code(&tokens[k..end], place, found),
            },
        }
        i = end;
    }
}

/// The names that the `use` item `tokens` imports something as (`as name`), at any depth.
fn renames(tokens: &[TokenTree]) -> Vec<String> {
    let mut names = Vec::new();
    for (j, token) in tokens.iter().enumerate() {
        match token {
            TokenTree::Ident(ident) if ident == "as" => {
                names.extend(tokens.get(j + 1).map(ToString::to_string));
            }
            TokenTree::Group(group) => {
                names.extend(renames(&group.stream().into_iter().collect::<Vec<_>>()));
            }
            _ => {}
        }
    }
    names
}

/// Scans `tokens`, the definition of a struct, a union, or an enum, for code, as [`code`] does,
/// apart from its test-only fields and variants: its generics, its where clause, and its fields
/// or variants, as [`fields`] and [`variants`] read them. They're in its braces outside generic
/// arguments, or in a tuple struct's parentheses before any `where`.
fn definition(tokens: &[TokenTree], place: &mut Place, found: &mut Outside) {
    let enumeration = is_ident(tokens, 0, "enum");
    let start = tokens.len().min(2);
    let clause = outside_type_generics(tokens, start, |w| is_ident(tokens, w, "where"))
        .unwrap_or(tokens.len());
    let body = outside_type_generics(tokens, start, |b| {
        matches!(&tokens[b], TokenTree::Group(group)
            if group.delimiter() == Delimiter::Brace
                || (group.delimiter() == Delimiter::Parenthesis && !enumeration && b < clause))
    });
    let Some((body, TokenTree::Group(group))) = body.map(|b| (b, &tokens[b])) else {
        code(tokens, place, found);
        return;
    };
    code(&tokens[..body], place, found);
    let inner: Vec<_> = group.stream().into_iter().collect();
    if enumeration {
        variants(&inner, place, found);
    } else {
        fields(&inner, place, found);
    }
    code(&tokens[body + 1..], place, found);
}

/// Scans `tokens`, an enum's variants, for code, apart from the test-only ones: each one's fields,
/// as [`fields`] reads them, and its discriminant, an expression, as [`code`] does. A variant
/// ends at its comma outside the discriminant's generic arguments.
fn variants(tokens: &[TokenTree], place: &mut Place, found: &mut Outside) {
    let mut start = 0;
    while start < tokens.len() {
        let comma =
            outside_generics(tokens, start, |c| is_punct(tokens, c, ',')).unwrap_or(tokens.len());
        let variant = &tokens[start..comma];
        if !test_only(variant) {
            // The fields are the group after the name, before any discriminant's `=`.
            let eq = (0..variant.len())
                .find(|&e| is_punct(variant, e, '='))
                .unwrap_or(variant.len());
            let fields_at = (0..eq).find(|&g| {
                matches!(&variant[g], TokenTree::Group(group) if group.delimiter() != Delimiter::Bracket)
            });
            match fields_at.map(|g| (g, &variant[g])) {
                Some((g, TokenTree::Group(group))) => {
                    code(&variant[..g], place, found);
                    fields(
                        &group.stream().into_iter().collect::<Vec<_>>(),
                        place,
                        found,
                    );
                    code(&variant[g + 1..], place, found);
                }
                _ => code(variant, place, found),
            }
        }
        start = comma + 1;
    }
}

/// Scans `tokens`, the fields of a struct, a union, or an enum's variant, named or not, or a
/// function's parameters, for the code in their attributes and types, as [`code`] does, apart from
/// the test-only ones. Each ends at its comma outside its type's generic arguments.
fn fields(tokens: &[TokenTree], place: &mut Place, found: &mut Outside) {
    let mut start = 0;
    while start < tokens.len() {
        let comma = outside_type_generics(tokens, start, |c| is_punct(tokens, c, ','))
            .unwrap_or(tokens.len());
        if !test_only(&tokens[start..comma]) {
            code(&tokens[start..comma], place, found);
        }
        start = comma + 1;
    }
}

/// Scans `tokens`, a foreign block's declarations, for the code in their types, as [`code`] does,
/// apart from the test-only ones. A declaration ends as an item does, at its `;` or at a macro
/// invocation's braces, and a function's parameters are read as [`fields`] reads them.
fn foreign(tokens: &[TokenTree], place: &mut Place, found: &mut Outside) {
    let mut start = 0;
    while start < tokens.len() {
        let end = end(tokens, start, false, true);
        let declaration = &tokens[start..end];
        if !test_only(declaration) {
            // A function's parameters are its first parentheses outside its generics.
            let parameters = (0..declaration.len())
                .find(|&f| is_ident(declaration, f, "fn"))
                .and_then(|f| {
                    outside_type_generics(declaration, f + 1, |p| {
                        matches!(&declaration[p], TokenTree::Group(group) if group.delimiter() == Delimiter::Parenthesis)
                    })
                });
            match parameters.map(|p| (p, &declaration[p])) {
                Some((p, TokenTree::Group(group))) => {
                    code(&declaration[..p], place, found);
                    fields(
                        &group.stream().into_iter().collect::<Vec<_>>(),
                        place,
                        found,
                    );
                    code(&declaration[p + 1..], place, found);
                }
                _ => code(declaration, place, found),
            }
        }
        start = end;
    }
}

/// Whether the outer attributes that `tokens` start with hold `#[cfg(test)]`.
fn test_only(tokens: &[TokenTree]) -> bool {
    let mut j = 0;
    while is_punct(tokens, j, '#') {
        match tokens.get(j + 1) {
            Some(TokenTree::Group(attribute)) if cfg_test(attribute) => return true,
            Some(TokenTree::Group(_)) => j += 2,
            _ => return false,
        }
    }
    false
}

/// Scans `tokens`, a declaration or a statement outside `verus!`, such as a constant, for the code
/// in it, at any depth: the items in its blocks, its closures, and its macro invocations other
/// than the [`standard`] ones.
fn code(tokens: &[TokenTree], place: &mut Place, found: &mut Outside) {
    scan_code(tokens, place, found, true);
}

/// Scans `tokens`, a pattern, as [`code`] does, apart from closures: a `|` there separates
/// alternatives, as in `| 0 | 1`.
fn pattern(tokens: &[TokenTree], place: &mut Place, found: &mut Outside) {
    scan_code(tokens, place, found, false);
}

/// Scans `tokens` as [`code`] says, counting a `|` as a closure only if `closures` holds.
fn scan_code(tokens: &[TokenTree], place: &mut Place, found: &mut Outside, closures: bool) {
    let text = |j: usize| tokens.get(j).map(ToString::to_string).unwrap_or_default();
    // Whether braces come before the next `;` from `from` on, as an item's body does, outside
    // generic arguments, as `end()` reads them.
    let body = |from: usize| {
        let end = end(tokens, from, false, true);
        matches!(tokens.get(end.saturating_sub(1)), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace)
            || (is_punct(tokens, end.saturating_sub(1), ';')
                && end >= 2
                && matches!(&tokens[end - 2], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace))
    };
    let mut j = 0;
    while j < tokens.len() {
        let line = tokens[j].span().start().line;
        let mut unverified = None;
        match &tokens[j] {
            TokenTree::Group(group) => {
                let inner: Vec<_> = group.stream().into_iter().collect();
                // In a pattern, braces right after a path, as in `S { x: | 0 | 1 }`, hold a struct
                // pattern's fields, which are patterns too. Other braces there are code, such as
                // an inline `const` block's.
                let struct_pattern = !closures
                    && j > 0
                    && (matches!(&tokens[j - 1], TokenTree::Ident(ident) if ident != "const")
                        || is_punct(tokens, j - 1, '>'));
                // A `match`'s arms are the braces with a `=>` of their own that aren't a macro's
                // arguments, wherever its scrutinee ends, as in `match match x { ... } { ... }`.
                let arms_group = has_arrow(group) && !(j > 0 && is_punct(tokens, j - 1, '!'));
                match group.delimiter() {
                    Delimiter::Brace if struct_pattern => scan_code(&inner, place, found, false),
                    Delimiter::Brace if arms_group => arms(&inner, place, found),
                    Delimiter::Brace => items(&inner, place, Scope::Block, found),
                    _ => scan_code(&inner, place, found, closures),
                }
            }
            // A test-only element of a list, such as a tuple's or an array's, up to its comma. In a
            // pattern, a `|` separates alternatives, as in a struct pattern's `t: | 0`, so only
            // generic arguments hide a comma there.
            TokenTree::Punct(hash)
                if hash.as_char() == '#'
                    && matches!(tokens.get(j + 1), Some(TokenTree::Group(attribute)) if attribute.delimiter() == Delimiter::Bracket && cfg_test(attribute)) =>
            {
                let comma = if closures {
                    list_comma(tokens, j + 2)
                } else {
                    outside_generics(tokens, j + 2, |c| is_punct(tokens, c, ','))
                };
                j = comma.unwrap_or(tokens.len());
            }
            // An item that a block's boundaries leave in a statement: a function with a body, an
            // impl, or a trait. A function without a body is a foreign block's declaration.
            TokenTree::Ident(ident)
                if ident == "fn"
                    && matches!(tokens.get(j + 1), Some(TokenTree::Ident(_)))
                    && body(j + 2) =>
            {
                unverified = Some(text(j + 1));
            }
            TokenTree::Ident(ident) if ident == "impl" && body(j + 1) => {
                unverified = Some(impl_type(&tokens[j + 1..]).unwrap_or_default());
            }
            TokenTree::Ident(ident) if ident == "trait" => unverified = Some(text(j + 1)),
            // A `let`'s pattern, in `if let` and `while let` too, up to its type's `:`, which isn't
            // half of a `::`, or else its `=`. The type is code, as an array length's block is.
            TokenTree::Ident(ident) if ident == "let" => {
                let eq =
                    outside_generics(tokens, j + 1, |e| binding(tokens, e)).unwrap_or(tokens.len());
                let colon = (j + 1..eq).find(|&c| {
                    is_punct(tokens, c, ':')
                        && !is_punct(tokens, c + 1, ':')
                        && !is_punct(tokens, c - 1, ':')
                });
                pattern(&tokens[j + 1..colon.unwrap_or(eq)], place, found);
                if let Some(colon) = colon {
                    code(&tokens[colon + 1..eq], place, found);
                }
                j = eq;
            }
            // A macro invocation in an expression or a type, such as a constant's `make!()`. The
            // loop scans its arguments next, as a group, unless they never run.
            TokenTree::Punct(punct) if punct.as_char() == '!' => {
                let invoked = macro_path(tokens, j).and_then(|start| invocation(&tokens[start..]));
                match invoked {
                    Some((name, _)) if OPAQUE.contains(&name.as_str()) => j += 1,
                    // `matches!(expression, pattern if guard)`: no closure in the pattern.
                    Some((name, arguments)) if name == "matches" => {
                        let comma =
                            outside_generics(&arguments, 0, |c| is_punct(&arguments, c, ','))
                                .unwrap_or(arguments.len());
                        code(&arguments[..comma], place, found);
                        let guard =
                            outside_generics(&arguments, comma, |g| is_ident(&arguments, g, "if"));
                        let after = (comma + 1).min(arguments.len());
                        pattern(
                            &arguments[after..guard.unwrap_or(arguments.len())],
                            place,
                            found,
                        );
                        if let Some(guard) = guard {
                            code(&arguments[guard + 1..], place, found);
                        }
                        j += 1;
                    }
                    Some((name, _)) if !EXPRESSIONS.contains(&name.as_str()) => {
                        unverified = Some(format!("{name}!"));
                    }
                    _ => {}
                }
            }
            TokenTree::Punct(punct) if punct.as_char() == '|' && closures && closure(tokens, j) => {
                unverified = Some("{closure}".to_owned());
            }
            _ => {}
        }
        if let Some(name) = unverified {
            found.unverified.push((item(&place.path, Some(name)), line));
        }
        j += 1;
    }
}

/// Whether the token at `e` in `tokens` is the `=` that ends a `let`'s pattern and type. No
/// comparison or compound assignment comes before it there, so a `>` before it closes generic
/// arguments, even glued to it, as in `let f: Option<fn()>=...`. The other `=`s are a range's
/// `..=`, and `==` and `=>`, whose characters are joint.
fn binding(tokens: &[TokenTree], e: usize) -> bool {
    let Some(TokenTree::Punct(eq)) = tokens.get(e) else {
        return false;
    };
    let range = e > 0
        && matches!(&tokens[e - 1], TokenTree::Punct(dot) if dot.as_char() == '.' && dot.spacing() == Spacing::Joint);
    let joined_after = eq.spacing() == Spacing::Joint
        && (is_punct(tokens, e + 1, '=') || is_punct(tokens, e + 1, '>'));
    eq.as_char() == '=' && !range && !joined_after
}

/// Scans the arms of a `match`, `tokens`, for code: each one's pattern, which holds no closure,
/// its guard, and its body, unless the arm is test-only.
fn arms(tokens: &[TokenTree], place: &mut Place, found: &mut Outside) {
    let mut start = 0;
    while start < tokens.len() {
        let arrow = outside_generics(tokens, start, |a| {
            is_punct(tokens, a, '=') && is_punct(tokens, a + 1, '>')
        });
        let Some(arrow) = arrow else {
            code(&tokens[start..], place, found);
            return;
        };
        let body = arrow + 2;
        let end = arm_end(tokens, body);
        // A test-only arm is gone outside tests, with its guard and its body.
        if !test_only(&tokens[start..arrow]) {
            let guard = outside_generics(tokens, start, |g| is_ident(tokens, g, "if"))
                .filter(|&guard| guard < arrow);
            pattern(&tokens[start..guard.unwrap_or(arrow)], place, found);
            if let Some(guard) = guard {
                code(&tokens[guard + 1..arrow], place, found);
            }
            code(&tokens[body..end], place, found);
        }
        start = end + usize::from(is_punct(tokens, end, ','));
    }
}

/// Where the body of a `match` arm that starts at `body` in `tokens`, the arms, ends: after the
/// last braces of an expression with a block, as [`block_end`] reads it, which needs no comma
/// after it, as in `0 => if c { ... } else { ... } _ => ...`, unless a method call or a `?` goes on
/// from them ([`postfix`]), as in `{ x }.wrapping_add(1)`; or else at the next comma between arms.
/// A range's `..` after them starts the next arm's pattern, as in `..=5`, and an `async` block or a
/// macro invocation in braces needs its comma.
fn arm_end(tokens: &[TokenTree], body: usize) -> usize {
    block_end(tokens, body)
        .filter(|&end| !postfix(tokens, end))
        .or_else(|| list_comma(tokens, body))
        .unwrap_or(tokens.len())
}

/// Whether the token at `j` in `tokens`, after an expression with a block or a macro invocation in
/// braces, goes on with it, as rustc reads a statement or an arm: a method call's or a field's `.`,
/// but not a range's `..`, or a `?`. Any other token starts the next statement or arm, as `- 1`
/// does after `{ 1 }`.
fn postfix(tokens: &[TokenTree], j: usize) -> bool {
    is_punct(tokens, j, '?')
        || matches!(tokens.get(j), Some(TokenTree::Punct(dot)) if dot.as_char() == '.' && dot.spacing() == Spacing::Alone)
}

/// Where the expression with a block that starts at `k` in `tokens` ends, if one does: after a
/// block, a labeled one, or an `unsafe`, `const`, or `try` one; after a loop's body; after an
/// `if`'s last body, past each `else`; or after a `match`'s arms. A condition, a scrutinee, or
/// an iterator ends as [`body_after`] says.
fn block_end(tokens: &[TokenTree], k: usize) -> Option<usize> {
    let braces = |j: usize| matches!(tokens.get(j), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace);
    // A label, as in `'outer: loop { ... }`.
    let k = if is_punct(tokens, k, '\'') && is_punct(tokens, k + 2, ':') {
        k + 3
    } else {
        k
    };
    if braces(k) {
        return Some(k + 1);
    }
    let Some(TokenTree::Ident(keyword)) = tokens.get(k) else {
        return None;
    };
    match keyword.to_string().as_str() {
        "unsafe" | "const" | "try" | "loop" if braces(k + 1) => Some(k + 2),
        "while" | "match" => body_after(tokens, k + 1).map(|body| body + 1),
        "for" => {
            let iterator = outside_generics(tokens, k + 1, |i| is_ident(tokens, i, "in"))?;
            body_after(tokens, iterator + 1).map(|body| body + 1)
        }
        "if" => {
            let end = body_after(tokens, k + 1)? + 1;
            if !is_ident(tokens, end, "else") {
                Some(end)
            } else if braces(end + 1) {
                Some(end + 2)
            } else {
                block_end(tokens, end + 1)
            }
        }
        _ => None,
    }
}

/// Where the braces of the body after the condition, the scrutinee, or the iterator that starts at
/// `from` in `tokens` are: the first ones after an operand's end, outside generic arguments, which
/// open as [`opens`] says, as no struct expression can be there. Braces where an expression
/// starts, such as a block's or an `async` block's, a macro's arguments, and those after `!` or
/// `-`, are an operand, and so is an expression with a block, as in `match match x { ... } { ... }`.
/// A `let`'s pattern goes up to its `=`, as in `if let S { x } = s { ... }`, and the type that an
/// `as` casts to ends where [`cast_end`] says, as in `f as fn() -> ! { ... }`. After a range's `..`,
/// the `>` that closes generic arguments, as in `S::<u8> { ... }`, a cast's type, or `break`, which
/// takes no braces as its value there, braces are the body. Generic arguments that never close
/// were a comparison's `<`, which the scan reads again as one.
fn body_after(tokens: &[TokenTree], from: usize) -> Option<usize> {
    // The depth of generic arguments, where they or a cast's type last ended an operand, and where
    // the outermost opened.
    let (mut depth, mut closed, mut opened) = (0usize, None, from);
    let mut j = from;
    while j < tokens.len() {
        let range = j >= 2 && is_punct(tokens, j - 1, '.') && is_punct(tokens, j - 2, '.');
        let broken = is_ident(tokens, j - 1, "break")
            && matches!(&tokens[j], TokenTree::Group(group) if group.delimiter() == Delimiter::Brace);
        let operand = expression_start(tokens, j) && closed != Some(j - 1) && !range && !broken;
        if depth == 0 && is_ident(tokens, j, "let") {
            j = outside_generics(tokens, j + 1, |e| binding(tokens, e))? + 1;
            continue;
        }
        if depth == 0 && is_ident(tokens, j, "as") {
            let end = cast_end(tokens, j);
            closed = Some(end - 1);
            j = end;
            continue;
        }
        if depth == 0
            && operand
            && let Some(end) = block_end(tokens, j)
        {
            j = end;
            continue;
        }
        match &tokens[j] {
            TokenTree::Punct(punct)
                if punct.as_char() == '<' && opens(tokens, j, depth, closed) =>
            {
                if depth == 0 {
                    opened = j;
                }
                depth += 1;
            }
            TokenTree::Punct(punct)
                if punct.as_char() == '>' && depth > 0 && !is_punct(tokens, j - 1, '-') =>
            {
                depth -= 1;
                closed = (depth == 0).then_some(j).or(closed);
            }
            TokenTree::Group(group)
                if group.delimiter() == Delimiter::Brace && depth == 0 && !operand =>
            {
                return Some(j);
            }
            _ => {}
        }
        j += 1;
    }
    if depth > 0 {
        body_after(tokens, opened + 1)
    } else {
        None
    }
}

/// The first position from `start` on in `tokens` where `wanted` holds, outside the generic
/// arguments of a path, whose commas and `>`s belong to the path. They open with a `<` as
/// [`opens`] says, and take any `<` and `>` until they close, apart from the `>` of a `->`. A
/// comparison's `<` follows an operand, so it opens nothing, and so does a shift's second `<`,
/// joint with its first. An operand ends with a postfix `?`, as in `probe()? < 0`, too. Generic
/// arguments that never close were a comparison's `<`, which the scan reads again as one.
fn outside_generics(
    tokens: &[TokenTree],
    start: usize,
    wanted: impl Fn(usize) -> bool,
) -> Option<usize> {
    // The depth of generic arguments, where they last closed, and where the outermost opened.
    let (mut depth, mut closed, mut opened) = (0usize, None, start);
    for j in start..tokens.len() {
        if is_punct(tokens, j, '<') && opens(tokens, j, depth, closed) {
            if depth == 0 {
                opened = j;
            }
            depth += 1;
        } else if is_punct(tokens, j, '>') && depth > 0 {
            if !(j >= 1 && is_punct(tokens, j - 1, '-')) {
                depth -= 1;
                closed = (depth == 0).then_some(j).or(closed);
            }
        } else if depth == 0 && wanted(j) {
            return Some(j);
        }
    }
    if depth > 0 {
        outside_generics(tokens, opened + 1, wanted)
    } else {
        None
    }
}

/// Whether the `<` at `j` in `tokens` opens generic arguments, with `depth` of them open, and the
/// last ones at depth 0 closed at `closed`: inside others; where an expression starts, as in
/// `Result::<(), fn()>` and the qualified path `<Result<u8, u8>>::Ok`, unless generic arguments
/// close right before it, as in `None::<u8> < x`, where it compares; or after the type that an
/// `as` casts to ([`cast`]), as in `0 as Word<0>`, where rustc never reads it as a comparison.
fn opens(tokens: &[TokenTree], j: usize, depth: usize, closed: Option<usize>) -> bool {
    depth > 0
        || (expression_start(tokens, j) && (j == 0 || closed != Some(j - 1)))
        || cast(tokens, j)
}

/// Whether the token at `j` in `tokens` follows the path of the type that an `as` casts to, as the
/// `<` does in `0 as Word<0>` and `p as *const Wrapping<u8>`: identifiers separated by `::`, after
/// a reference's or a pointer's prefix.
fn cast(tokens: &[TokenTree], j: usize) -> bool {
    let mut p = j;
    while p > 0 && matches!(&tokens[p - 1], TokenTree::Ident(ident) if ident != "as") {
        p -= 1;
        if p >= 2 && is_punct(tokens, p - 1, ':') && is_punct(tokens, p - 2, ':') {
            p -= 2;
        } else {
            break;
        }
    }
    let prefix = |p: usize| {
        is_punct(tokens, p, '&')
            || is_punct(tokens, p, '*')
            || ["mut", "const", "dyn"]
                .iter()
                .any(|word| is_ident(tokens, p, word))
    };
    while p < j && p > 0 && prefix(p - 1) {
        p -= 1;
    }
    p < j && p > 0 && is_ident(tokens, p - 1, "as")
}

/// Where the type that the `as` at `k` in `tokens` casts to ends: past references' and pointers'
/// prefixes, lifetimes, path segments with their generic arguments, where every `<` opens them,
/// tuples, arrays, and slices, and a function pointer's return type, the never type `!` among
/// them, as in `f as fn() -> !`.
fn cast_end(tokens: &[TokenTree], k: usize) -> usize {
    let mut j = k + 1;
    while let Some(token) = tokens.get(j) {
        j = match token {
            TokenTree::Ident(_) => j + 1,
            TokenTree::Literal(_) if is_ident(tokens, j - 1, "extern") => j + 1,
            TokenTree::Group(group) if group.delimiter() != Delimiter::Brace => j + 1,
            TokenTree::Punct(punct) => match punct.as_char() {
                '&' | '*' => j + 1,
                '\'' => j + 2,
                ':' if is_punct(tokens, j + 1, ':') => j + 2,
                '-' if is_punct(tokens, j + 1, '>') => {
                    j + 2 + usize::from(is_punct(tokens, j + 2, '!'))
                }
                '<' => outside_type_generics(tokens, j, |_| true).unwrap_or(tokens.len()),
                _ => break,
            },
            _ => break,
        };
    }
    j
}

/// Whether an expression may start at `j` in `tokens`: at their start, or after an operator, a
/// separator, or a keyword, but not after a postfix `?`, which ends an operand, or after a
/// shift's first `<`, which the one at `j` joins.
fn expression_start(tokens: &[TokenTree], j: usize) -> bool {
    j == 0
        || match &tokens[j - 1] {
            TokenTree::Punct(shift) if shift.as_char() == '<' => shift.spacing() == Spacing::Alone,
            TokenTree::Punct(question) if question.as_char() == '?' => false,
            TokenTree::Punct(_) => true,
            TokenTree::Ident(ident) => KEYWORDS.contains(&ident.to_string().as_str()),
            _ => false,
        }
}

/// The first position from `start` on in `tokens`, types or declarations with types, where
/// `wanted` holds, outside generic arguments: in a type, unlike in an expression, every `<` opens
/// them, as in `Result<(), u8>`, and every `>` closes them, apart from the `>` of a `->`.
fn outside_type_generics(
    tokens: &[TokenTree],
    start: usize,
    wanted: impl Fn(usize) -> bool,
) -> Option<usize> {
    let mut depth = 0usize;
    for j in start..tokens.len() {
        if is_punct(tokens, j, '<') {
            depth += 1;
        } else if is_punct(tokens, j, '>') && !(j > 0 && is_punct(tokens, j - 1, '-')) {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && wanted(j) {
            return Some(j);
        }
    }
    None
}

/// The first comma from `start` on in `tokens`, a list's elements, a struct expression's fields,
/// or a `match`'s arms, outside generic arguments, as [`outside_generics`] reads them, and outside
/// a closure's parameters and return type, as in `|_, _| ()` and `|| -> Result<(), u8> { ... }`.
fn list_comma(tokens: &[TokenTree], start: usize) -> Option<usize> {
    let mut from = start;
    loop {
        let at = outside_generics(tokens, from, |c| {
            is_punct(tokens, c, ',') || (is_punct(tokens, c, '|') && closure(tokens, c))
        })?;
        if is_punct(tokens, at, ',') {
            return Some(at);
        }
        // A closure's parameters end at the next `|`, and its return type, a type, where every `<`
        // opens generic arguments, at the braces of the body that follows it. A `|` that no other
        // closes was an or.
        let Some(bar) = (at + 1..tokens.len()).find(|&bar| is_punct(tokens, bar, '|')) else {
            from = at + 1;
            continue;
        };
        from = if is_punct(tokens, bar + 1, '-') && is_punct(tokens, bar + 2, '>') {
            outside_type_generics(tokens, bar + 3, |b| {
                matches!(&tokens[b], TokenTree::Group(group) if group.delimiter() == Delimiter::Brace)
            })
            .map_or(bar + 1, |body| body + 1)
        } else {
            bar + 1
        };
    }
}

/// Where the statement that starts at `start` in a block ends, as rustc reads it, so that a
/// test-only one never exempts the next, and the next is read from its own start, as a closure in
/// `{} || 7` is: after the braces of a macro invocation in braces, as in `m! { ... }`, or after the
/// last braces of an expression with a block, as [`block_end`] reads it, past those of its
/// condition, scrutinee, or iterator, as in `if let S { x } = s { ... }` and
/// `match match x { ... } { ... }`, and past each `else`. A method call or a `?` that goes on from
/// them ([`postfix`]) takes the statement on to its `;`, where any other statement ends, as
/// `x = { 1 } | 2;` does. Braces that [`block_end`] can't place end it at the first ones, the
/// earliest end, since what follows is scanned as code all the same.
fn statement_end(tokens: &[TokenTree], start: usize) -> usize {
    let braces = |j: usize| matches!(tokens.get(j), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace);
    let past = |closing: usize| {
        if postfix(tokens, closing) {
            end(tokens, closing, true, false)
        } else {
            closing + usize::from(is_punct(tokens, closing, ';'))
        }
    };
    if invocation(&tokens[start..]).is_some()
        && let Some(bang) = (start..tokens.len()).find(|&bang| is_punct(tokens, bang, '!'))
        && braces(bang + 1)
    {
        return past(bang + 2);
    }
    let with_block = braces(start)
        || is_punct(tokens, start, '\'')
        || matches!(tokens.get(start), Some(TokenTree::Ident(ident)) if matches!(ident.to_string().as_str(), "if" | "match" | "while" | "for" | "loop" | "const" | "try"));
    match block_end(tokens, start) {
        Some(closing) => past(closing),
        None if with_block => end(tokens, start, false, false),
        None => end(tokens, start, true, false),
    }
}

/// Whether the token at `j` in `tokens` is the punctuation `c`.
pub(super) fn is_punct(tokens: &[TokenTree], j: usize, c: char) -> bool {
    matches!(tokens.get(j), Some(TokenTree::Punct(punct)) if punct.as_char() == c)
}

/// Whether `group` holds a `=>` among its own tokens, as a `match`'s arms do.
fn has_arrow(group: &Group) -> bool {
    let tokens: Vec<_> = group.stream().into_iter().collect();
    (0..tokens.len()).any(|a| is_punct(&tokens, a, '=') && is_punct(&tokens, a + 1, '>'))
}

/// Whether the token at `j` in `tokens` is the identifier `name`.
fn is_ident(tokens: &[TokenTree], j: usize, name: &str) -> bool {
    matches!(tokens.get(j), Some(TokenTree::Ident(ident)) if ident == name)
}

/// Whether the `|` at `bar` in `tokens` starts a closure: it sits where an expression starts,
/// rather than after an operand, as the `|` of a bitwise or a logical or does. An expression starts
/// after an operator or a separator, as in `= ||` and the range `..||`, but not after a `?`, which
/// ends one, after a `|` that this one joins into `||`, or after a `>` that closes generic
/// arguments or a cast's type, as in `0 as Word<0> | 1`, rather than a `=>`'s. It also starts
/// after a keyword, and after a label, as in `break 'done || ()`.
fn closure(tokens: &[TokenTree], bar: usize) -> bool {
    match bar.checked_sub(1).map(|before| &tokens[before]) {
        None => true,
        Some(TokenTree::Punct(punct)) => match punct.as_char() {
            '?' => false,
            '|' => punct.spacing() != Spacing::Joint,
            '>' => bar >= 2 && is_punct(tokens, bar - 2, '='),
            _ => true,
        },
        Some(TokenTree::Ident(ident)) => {
            KEYWORDS.contains(&ident.to_string().as_str())
                || (bar >= 2 && is_punct(tokens, bar - 2, '\''))
        }
        // After an attribute, `#[...]`, which precedes an expression.
        Some(TokenTree::Group(group)) => {
            group.delimiter() == Delimiter::Bracket && bar >= 2 && is_punct(tokens, bar - 2, '#')
        }
        Some(_) => false,
    }
}

/// Where the path of the macro whose `!` is at `bang` in `tokens` starts, if a path precedes it:
/// `name` or `path::name`, with or without a leading `::`.
fn macro_path(tokens: &[TokenTree], bang: usize) -> Option<usize> {
    let colon = |j: usize| matches!(tokens.get(j), Some(TokenTree::Punct(p)) if p.as_char() == ':');
    let mut start = bang;
    while start > 0 && matches!(tokens[start - 1], TokenTree::Ident(_)) {
        start -= 1;
        if start >= 2 && colon(start - 1) && colon(start - 2) {
            start -= 2;
        } else {
            break;
        }
    }
    (start < bang).then_some(start)
}

/// The macro that `tokens`, an item or a statement, invokes, if it's an invocation, `name!(...)` or
/// `path::name! { ... }`: its path as written, without a leading `::` or any `r#`, and its body.
/// Any identifier that the tokenizer accepts names a segment, as `q́` does, whatever its
/// characters.
fn invocation(tokens: &[TokenTree]) -> Option<(String, Vec<TokenTree>)> {
    let bang = (tokens.iter())
        .position(|token| matches!(token, TokenTree::Punct(p) if p.as_char() == '!'))?;
    let Some(TokenTree::Group(body)) = tokens.get(bang + 1) else {
        return None;
    };
    // Identifiers separated by `::`, after an optional leading `::`.
    let colons = |j: usize| is_punct(tokens, j, ':') && is_punct(tokens, j + 1, ':');
    let mut names = Vec::new();
    let mut j = if colons(0) { 2 } else { 0 };
    while j < bang {
        let TokenTree::Ident(name) = &tokens[j] else {
            return None;
        };
        names.push(name.to_string());
        j += 1;
        if j < bang {
            if !colons(j) {
                return None;
            }
            j += 2;
        }
    }
    let first = names.first()?;
    // A raw name is its name, `r#verus!` is `verus!`, once it's clear that it isn't a keyword.
    (j == bang && !KEYWORDS.contains(&first.as_str())).then(|| {
        let names: Vec<_> = names.iter().map(|name| unraw(name)).collect();
        (names.join("::"), body.stream().into_iter().collect())
    })
}

/// Whether `token` is the identifier `name`, raw or not: `r#path` is `path`.
fn is_named(token: &TokenTree, name: &str) -> bool {
    matches!(token, TokenTree::Ident(ident) if unraw(&ident.to_string()) == name)
}

/// Whether `attribute`, the bracketed part of an attribute, is `cfg(test)`.
pub(super) fn cfg_test(attribute: &Group) -> bool {
    let tokens: Vec<_> = attribute.stream().into_iter().collect();
    let [cfg, TokenTree::Group(predicate)] = tokens.as_slice() else {
        return false;
    };
    let delimiter = predicate.delimiter();
    let predicate: Vec<_> = predicate.stream().into_iter().collect();
    is_named(cfg, "cfg")
        && delimiter == Delimiter::Parenthesis
        && matches!(predicate.as_slice(), [test] if is_named(test, "test"))
}

/// The file that `attribute`, the bracketed part of an attribute, names if it's `path = "..."`. A
/// literal other than a plain string comes back as written, which names no file.
fn path_attribute(attribute: &Group) -> Option<String> {
    let tokens: Vec<_> = attribute.stream().into_iter().collect();
    let [name, TokenTree::Punct(eq), TokenTree::Literal(file)] = tokens.as_slice() else {
        return None;
    };
    let file = file.to_string();
    let plain = (file
        .strip_prefix('"')
        .and_then(|file| file.strip_suffix('"')))
    .filter(|file| !file.contains('\\'));
    (is_named(name, "path") && eq.as_char() == '=')
        .then(|| plain.map_or(file.clone(), str::to_owned))
}

/// Whether `attribute`, the bracketed part of an attribute, is `name(...)` or `name = ...`.
fn starts_with(attribute: &Group, name: &str) -> bool {
    (attribute.stream().into_iter().next()).is_some_and(|first| is_named(&first, name))
}

/// The file that the first `#![path]` among the inner attributes that `tokens`, a module's
/// contents, start with names, if any, and whether a `#![cfg_attr]` there may apply one.
fn inner_path(tokens: &[TokenTree]) -> (Option<String>, bool) {
    let (mut file, mut conditional) = (None, false);
    let mut j = 0;
    while is_punct(tokens, j, '#') && is_punct(tokens, j + 1, '!') {
        if let Some(TokenTree::Group(attribute)) = tokens.get(j + 2) {
            file = file.or_else(|| path_attribute(attribute));
            conditional |= under_cfg_attr(attribute, "path");
        }
        j += 3;
    }
    (file, conditional)
}

/// Whether `attribute`, the bracketed part of an attribute, is a `cfg_attr` that may apply the
/// attribute `name` outside tests, directly or through nested `cfg_attr`s, as
/// `cfg_attr(feature = "debug", derive(Debug))` may apply `derive` (but
/// `cfg_attr(test, derive(Debug))` may not).
fn under_cfg_attr(attribute: &Group, name: &str) -> bool {
    let tokens: Vec<_> = attribute.stream().into_iter().collect();
    applies(&tokens, name)
}

/// Whether the attribute `tokens` is a `cfg_attr` that may apply the attribute `name` outside
/// tests, at any depth of nesting.
fn applies(tokens: &[TokenTree], name: &str) -> bool {
    let [cfg_attr, TokenTree::Group(arguments)] = tokens else {
        return false;
    };
    let arguments: Vec<_> = arguments.stream().into_iter().collect();
    // The predicate, then the attributes that it applies, separated by commas.
    let mut parts =
        arguments.split(|token| matches!(token, TokenTree::Punct(p) if p.as_char() == ','));
    let predicate = parts.next().unwrap_or_default();
    let tests_only = matches!(predicate, [test] if is_named(test, "test"));
    is_named(cfg_attr, "cfg_attr")
        && !tests_only
        && parts.any(|attribute| {
            attribute.first().is_some_and(|first| is_named(first, name)) || applies(attribute, name)
        })
}

/// Where the item that starts at `start` ends: after its `;`, or else after its first braces and
/// any `;` that follows them. A constant, static, or type alias ends only at its `;`, because its
/// value may hold braces. In an item with `generics`, braces inside `<...>`, as in
/// `Bound<{ 1 }>`, are a constant argument rather than the body.
pub(super) fn end(tokens: &[TokenTree], start: usize, at_semicolon: bool, generics: bool) -> usize {
    let mut depth = 0usize;
    for (j, token) in tokens.iter().enumerate().skip(start) {
        let arrow = j > 0 && (is_punct(tokens, j - 1, '-') || is_punct(tokens, j - 1, '='));
        match token {
            TokenTree::Punct(punct) if punct.as_char() == ';' => return j + 1,
            TokenTree::Punct(punct) if generics && punct.as_char() == '<' => depth += 1,
            TokenTree::Punct(punct) if generics && punct.as_char() == '>' && !arrow => {
                depth = depth.saturating_sub(1);
            }
            TokenTree::Group(group)
                if group.delimiter() == Delimiter::Brace && !at_semicolon && depth == 0 =>
            {
                let semicolon =
                    matches!(tokens.get(j + 1), Some(TokenTree::Punct(p)) if p.as_char() == ';');
                return j + 1 + usize::from(semicolon);
            }
            _ => {}
        }
    }
    tokens.len()
}

#[cfg(test)]
mod tests;
