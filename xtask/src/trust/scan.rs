//! Finds trust annotations in Rust source: Verus's `external_*` attributes, axioms,
//! `assume_specification`, and calls to `assume` and `admit`.

use std::mem;
use std::str::FromStr;

use anyhow::{Result, anyhow};
use proc_macro2::{Delimiter, TokenStream, TokenTree};

use super::outside::unraw;

/// A trust annotation.
#[derive(Debug, PartialEq, Eq)]
pub struct Finding {
    /// The attribute or keyword, such as `external_body` or `axiom`, or [`GENERATED`].
    pub kind: &'static str,
    /// The annotated item's path; for `assume_specification`, the specified function; for
    /// `assume` and `admit`, the function that calls them. In a macro's body, it's the macro
    /// (`crate::module::name!`), whatever the annotation.
    pub item: String,
    pub line: usize,
}

/// The `verifier` attributes that trust the item they annotate.
const ATTRIBUTES: [&str; 5] = [
    "external",
    "external_body",
    "external_fn_specification",
    "external_type_specification",
    "external_trait_specification",
];

/// The kind of an attribute in a macro's body that the macro builds from what it's given
/// ([`generated`]), which may be any of them.
pub(super) const GENERATED: &str = "generated attribute";

/// Finds the trust annotations in `source`, the file of the module `module` (a path from the crate).
pub fn scan(source: &str, module: &[String]) -> Result<Vec<Finding>> {
    let tokens = TokenStream::from_str(source)
        .map_err(|error| anyhow!("{error} at line {}", error.span().start().line))?;
    let mut findings = Vec::new();
    walk(tokens, &mut module.to_vec(), &mut findings, false);
    Ok(findings)
}

/// Scans `tokens`, which sit in `path`: modules, then impl types, functions, and macros. `rules`
/// says whether they're a `macro_rules!`'s rules, whose matchers, the groups before each `=>`, emit
/// nothing, so their attributes, as in `(#[$attr:meta]) => { ... }`, annotate nothing.
fn walk(tokens: TokenStream, path: &mut Vec<String>, findings: &mut Vec<Finding>, rules: bool) {
    let tokens: Vec<_> = tokens.into_iter().collect();
    let text = |i: usize| tokens.get(i).map(ToString::to_string).unwrap_or_default();
    // The name of the scope that the next braces open.
    let mut scope: Option<String> = None;
    for (i, token) in tokens.iter().enumerate() {
        let previous = |n: usize| i.checked_sub(n).map(text).unwrap_or_default();
        let line = token.span().start().line;
        let mut found = |kind, item| findings.push(Finding { kind, item, line });
        match token {
            TokenTree::Group(_) if rules && text(i + 1) == "=" && text(i + 2) == ">" => {}
            TokenTree::Group(group) => {
                let in_macro = path.iter().any(|scope| scope.ends_with('!'));
                let introduced = group.delimiter() == Delimiter::Bracket
                    && (previous(1) == "#" || (previous(1) == "!" && previous(2) == "#"));
                // In a macro's body, the brackets of a `verifier`, `verus_verify`, or `cfg_attr`
                // attribute count whatever comes before them: the macro may be given the `#` that
                // introduces them, as in `$hash[verifier::external_body]`.
                let forwarded = !introduced
                    && in_macro
                    && group.delimiter() == Delimiter::Bracket
                    && verus_attribute(&attribute_path(&group.stream()));
                if introduced || forwarded {
                    if let Some(kind) = trusting(group.stream()) {
                        // An outer attribute annotates the item after it, and an inner one,
                        // `#![...]`, the module or function around it.
                        let target = (previous(1) == "#")
                            .then(|| annotated(&tokens[i + 1..]))
                            .flatten();
                        found(kind, item(path, target));
                    } else if in_macro && generated(group.stream()) {
                        // In a macro's body, it's the macro's, like any annotation there.
                        found(GENERATED, item(path, None));
                    }
                }
                // A macro's body opens its scope, whatever its delimiter.
                let opens_scope = group.delimiter() == Delimiter::Brace
                    || scope.as_ref().is_some_and(|name| name.ends_with('!'));
                let name = if opens_scope { scope.take() } else { None };
                // Only `macro_rules! name` names a scope with a `!`, so these are a definition's rules.
                let body = name.as_ref().is_some_and(|name| name.ends_with('!'));
                let depth = path.len();
                path.extend(name);
                walk(group.stream(), path, findings, body);
                path.truncate(depth);
            }
            TokenTree::Punct(punct) if punct.as_char() == ';' => scope = None,
            // In a macro's body, an attribute that a metavariable or a repetition gives whole, as
            // in `# $attr` with `$attr:tt`, may be any of them, like `#[$attr]`.
            TokenTree::Punct(punct)
                if punct.as_char() == '#'
                    && path.iter().any(|scope| scope.ends_with('!'))
                    && (text(i + 1) == "$" || (text(i + 1) == "!" && text(i + 2) == "$")) =>
            {
                found(GENERATED, item(path, None));
            }
            TokenTree::Ident(ident) => match ident.to_string().as_str() {
                "mod" | "fn" | "trait"
                    if matches!(tokens.get(i + 1), Some(TokenTree::Ident(_))) =>
                {
                    scope = Some(text(i + 1));
                }
                "macro_rules" if text(i + 1) == "!" => scope = Some(format!("{}!", text(i + 2))),
                // An impl block, rather than an `impl Trait` type: it follows an item or an
                // attribute.
                "impl" if matches!(previous(1).chars().next(), None | Some(';' | '{' | '[')) => {
                    scope = impl_type(&tokens[i + 1..]);
                }
                // `axiom fn` and `broadcast axiom fn` have no body, and Verus trusts them as it
                // trusts `external_body`, with no attribute in the source.
                "axiom" if text(i + 1) == "fn" => found("axiom", item(path, Some(text(i + 2)))),
                // A specification, `assume_specification<...>[ path ](...)`, rather than a field:
                // its brackets come right after it, or after its generic arguments. `after` is
                // `None` when those don't close in these tokens, or, in a macro's body, when a
                // metavariable or a repetition in them may close them, as in
                // `assume_specification< $($tail)*`, whatever `>` follows.
                "assume_specification" if previous(1) != "." => {
                    let in_macro = path.iter().any(|scope| scope.ends_with('!'));
                    let after = if text(i + 1) == "<" {
                        let mut depth = 0usize;
                        let mut after = None;
                        for (k, token) in tokens.iter().enumerate().skip(i + 1) {
                            match token {
                                TokenTree::Punct(p) if p.as_char() == '$' && in_macro => break,
                                TokenTree::Punct(p) if p.as_char() == '<' => depth += 1,
                                TokenTree::Punct(p) if p.as_char() == '>' && text(k - 1) != "-" => {
                                    depth = depth.saturating_sub(1);
                                }
                                _ => {}
                            }
                            if depth == 0 {
                                after = Some(k + 1);
                                break;
                            }
                        }
                        after
                    } else {
                        Some(i + 1)
                    };
                    // In a macro's body, like any annotation there, it's the macro's, and there a
                    // metavariable or a repetition may give it its generics and its brackets.
                    match after.map(|after| tokens.get(after)) {
                        Some(Some(TokenTree::Group(group)))
                            if group.delimiter() == Delimiter::Bracket && !in_macro =>
                        {
                            found("assume_specification", render(group.stream()));
                        }
                        Some(Some(TokenTree::Group(group)))
                            if group.delimiter() == Delimiter::Bracket =>
                        {
                            found("assume_specification", item(path, None));
                        }
                        Some(Some(TokenTree::Punct(punct)))
                            if punct.as_char() == '$' && in_macro =>
                        {
                            found("assume_specification", item(path, None));
                        }
                        None if in_macro => found("assume_specification", item(path, None)),
                        _ => {}
                    }
                }
                call @ ("assume" | "admit")
                    if text(i + 1).starts_with('(')
                        && !matches!(previous(1).as_str(), "." | "fn") =>
                {
                    let kind = if call == "assume" { "assume" } else { "admit" };
                    found(kind, item(path, None));
                }
                _ => {}
            },
            _ => {}
        }
    }
}

/// A finding's item: `name` in the scope `path`, or, in a macro's body, the macro itself
/// (`crate::module::name!`), which trusts the same way wherever it's used. A trait impl's scope,
/// `<Type as Trait>`, qualifies the path before it: `<crate::module::Type as Trait>::method`.
pub(super) fn item(path: &[String], name: Option<String>) -> String {
    let (path, name) = match path.iter().position(|scope| scope.ends_with('!')) {
        Some(macro_scope) => (&path[..=macro_scope], None),
        None => (path, name),
    };
    let mut item = String::new();
    for scope in path.iter().chain(&name) {
        let qualified = (scope.strip_prefix('<'))
            .and_then(|scope| scope.strip_suffix('>'))
            .and_then(|scope| scope.split_once(" as "));
        match qualified {
            Some((ty, tr)) if !item.is_empty() => item = format!("<{item}::{ty} as {tr}>"),
            _ => {
                if !item.is_empty() {
                    item.push_str("::");
                }
                item.push_str(scope);
            }
        }
    }
    item
}

/// The name of the item that `tokens` start, past its other attributes and its qualifiers: a
/// function, type, trait, module, constant, static, or macro, or an impl block's type.
fn annotated(tokens: &[TokenTree]) -> Option<String> {
    let text = |j: usize| tokens.get(j).map(ToString::to_string);
    let mut j = 0;
    while let Some(token) = tokens.get(j) {
        match token {
            // Another outer attribute: `#` and its brackets.
            TokenTree::Punct(punct) if punct.as_char() == '#' => j += 2,
            // `pub(crate)`, or an ABI, as in `extern "C"`.
            TokenTree::Group(group) if group.delimiter() == Delimiter::Parenthesis => j += 1,
            TokenTree::Literal(_) => j += 1,
            TokenTree::Ident(ident) => match ident.to_string().as_str() {
                // `const fn` is a function, and any other `const` a constant.
                "const"
                    if matches!(
                        text(j + 1).as_deref(),
                        Some("fn" | "unsafe" | "extern" | "async")
                    ) =>
                {
                    j += 1;
                }
                "fn" | "struct" | "enum" | "union" | "trait" | "type" | "mod" | "const" => {
                    return text(j + 1);
                }
                "static" if text(j + 1).as_deref() == Some("mut") => return text(j + 2),
                "static" => return text(j + 1),
                "impl" => return impl_type(&tokens[j + 1..]),
                "macro_rules" => return text(j + 2).map(|name| format!("{name}!")),
                // A qualifier, such as `pub`, `unsafe`, `open`, `proof`, or `broadcast`.
                _ => j += 1,
            },
            _ => return None,
        }
    }
    None
}

/// `tokens` as one line of source, with a space only where two words meet: `<u64 as Clone>::clone`,
/// and `<[T]>::len`.
fn render(tokens: TokenStream) -> String {
    let mut text = String::new();
    // Whether `text` ends with a word.
    let mut word = false;
    for token in tokens {
        let is_word = matches!(token, TokenTree::Ident(_) | TokenTree::Literal(_));
        if word && is_word {
            text.push(' ');
        }
        match &token {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("", ""),
                };
                text.push_str(open);
                text.push_str(&render(group.stream()));
                text.push_str(close);
            }
            token => text.push_str(&token.to_string()),
        }
        word = is_word;
    }
    text
}

/// The trusting `verifier` attribute in `attribute`, the tokens in `#[...]`'s brackets, if any:
/// `verifier::<name>` or `verifier(<name>)`, at the top or nested, as in `cfg_attr`, or one of the
/// names in `verus_verify(...)`, the attribute form for code outside `verus!`. Only paths count, so
/// literals, such as the text of a doc comment, never match. A raw name is its name:
/// `r#verifier::r#external_body` is `verifier::external_body`.
fn trusting(attribute: TokenStream) -> Option<&'static str> {
    let tokens: Vec<_> = attribute.into_iter().collect();
    let punct =
        |i: usize, c| matches!(tokens.get(i), Some(TokenTree::Punct(p)) if p.as_char() == c);
    let trusted = |name: &TokenTree| match name {
        TokenTree::Ident(name) => {
            let name = unraw(&name.to_string());
            ATTRIBUTES.into_iter().find(|&attribute| name == attribute)
        }
        _ => None,
    };
    tokens
        .iter()
        .enumerate()
        .find_map(|(i, token)| match token {
            TokenTree::Ident(ident) if unraw(&ident.to_string()) == "verifier" => {
                let name = match tokens.get(i + 1) {
                    Some(TokenTree::Group(group))
                        if group.delimiter() == Delimiter::Parenthesis =>
                    {
                        group.stream().into_iter().next()
                    }
                    _ if punct(i + 1, ':') && punct(i + 2, ':') => tokens.get(i + 3).cloned(),
                    _ => None,
                };
                trusted(&name?)
            }
            TokenTree::Ident(ident) if unraw(&ident.to_string()) == "verus_verify" => {
                match tokens.get(i + 1) {
                    Some(TokenTree::Group(group))
                        if group.delimiter() == Delimiter::Parenthesis =>
                    {
                        group.stream().into_iter().find_map(|name| trusted(&name))
                    }
                    _ => None,
                }
            }
            TokenTree::Group(group) => trusting(group.stream()),
            _ => None,
        })
}

/// Whether `attribute`, the tokens in `#[...]`'s brackets, may be a trusting attribute that a
/// macro builds from what it's given, which [`trusting`] can't name: its path holds a metavariable
/// or a repetition (`#[$attr]`), or a segment of its path, bare or qualified, raw or not, is
/// `verifier`, `verus_verify`, or `cfg_attr`, and the attribute holds one, as `#[verifier::$kind]`
/// and `#[verus_builtin_macros::r#verus_verify($kind)]` do.
fn generated(attribute: TokenStream) -> bool {
    fn metavariable(tokens: TokenStream) -> bool {
        tokens.into_iter().any(|token| match token {
            TokenTree::Punct(punct) => punct.as_char() == '$',
            TokenTree::Group(group) => metavariable(group.stream()),
            _ => false,
        })
    }
    // The path: identifiers, `::`s, and `$`s, up to the arguments or the `=`.
    let path = attribute_path(&attribute);
    let built = (path.iter())
        .any(|token| matches!(token, TokenTree::Punct(punct) if punct.as_char() == '$'));
    built || (verus_attribute(&path) && metavariable(attribute))
}

/// The path that `attribute`, the tokens in `#[...]`'s brackets, starts with: identifiers, `::`s,
/// and `$`s, up to its arguments or its `=`.
fn attribute_path(attribute: &TokenStream) -> Vec<TokenTree> {
    (attribute.clone().into_iter())
        .take_while(|token| match token {
            TokenTree::Ident(_) => true,
            TokenTree::Punct(punct) => matches!(punct.as_char(), ':' | '$'),
            _ => false,
        })
        .collect()
}

/// Whether a segment of `path`, an attribute's, bare or qualified, raw or not, is `verifier`,
/// `verus_verify`, or `cfg_attr`, which may hold a trusting attribute.
fn verus_attribute(path: &[TokenTree]) -> bool {
    path.iter().any(|token| {
        matches!(token, TokenTree::Ident(name) if matches!(unraw(&name.to_string()).as_str(), "verifier" | "verus_verify" | "cfg_attr"))
    })
}

/// The scope that an `impl` block opens, from the tokens after `impl`: its type, or for a trait
/// impl, `<Type as Trait>`, so that a trait's method and an inherent one of the same name differ.
/// Both keep their paths as written, without generic arguments: `<Dev as device::Reset>`.
pub(super) fn impl_type(tokens: &[TokenTree]) -> Option<String> {
    let mut angles = 0;
    // The path being read, and whether `::` follows its last segment.
    let (mut path, mut continued) = (Vec::new(), false);
    let mut implemented = None;
    let mut previous_colon = false;
    for token in tokens {
        let colon = matches!(token, TokenTree::Punct(punct) if punct.as_char() == ':');
        match token {
            TokenTree::Punct(punct) if punct.as_char() == '<' => angles += 1,
            TokenTree::Punct(punct) if punct.as_char() == '>' => angles -= 1,
            TokenTree::Punct(_) if colon && previous_colon && angles == 0 => continued = true,
            TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => break,
            TokenTree::Ident(ident) if angles == 0 => match ident.to_string().as_str() {
                "where" => break,
                "for" => implemented = Some(mem::take(&mut path).join("::")),
                segment => {
                    if !continued {
                        path.clear();
                    }
                    path.push(segment.to_owned());
                    continued = false;
                }
            },
            _ => {}
        }
        previous_colon = colon;
    }
    let name = (!path.is_empty()).then(|| path.join("::"));
    match implemented.filter(|implemented| !implemented.is_empty()) {
        Some(implemented) => name.map(|name| format!("<{name} as {implemented}>")),
        None => name,
    }
}

#[cfg(test)]
mod tests;
