//! Finds trust annotations in Rust source: Verus's `external_*` attributes, axioms,
//! `assume_specification`, and calls to `assume` and `admit`.

use std::str::FromStr;

use anyhow::{Result, anyhow};
use proc_macro2::{Delimiter, TokenStream, TokenTree};

/// A trust annotation.
#[derive(Debug, PartialEq, Eq)]
pub struct Finding {
    /// The attribute or keyword, such as `external_body` or `axiom`.
    pub kind: &'static str,
    /// The annotated item's path; for `assume_specification`, the specified function; for
    /// `assume` and `admit`, the function that calls them.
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
/// The keywords that start the items such an attribute annotates.
const ITEMS: [&str; 6] = ["fn", "struct", "enum", "union", "trait", "type"];

/// Finds the trust annotations in `source`, the file of the module `module` (a path from the crate).
pub fn scan(source: &str, module: &[String]) -> Result<Vec<Finding>> {
    let tokens = TokenStream::from_str(source)
        .map_err(|error| anyhow!("{error} at line {}", error.span().start().line))?;
    let mut findings = Vec::new();
    walk(tokens, &mut module.to_vec(), &mut findings);
    Ok(findings)
}

/// Scans `tokens`, which sit in `path`: modules, then impl types and functions.
fn walk(tokens: TokenStream, path: &mut Vec<String>, findings: &mut Vec<Finding>) {
    let tokens: Vec<_> = tokens.into_iter().collect();
    let text = |i: usize| tokens.get(i).map(ToString::to_string).unwrap_or_default();
    // The name of the scope that the next braces open.
    let mut scope = None;
    for (i, token) in tokens.iter().enumerate() {
        let previous = || i.checked_sub(1).map(text).unwrap_or_default();
        let line = token.span().start().line;
        let mut found = |kind, item| findings.push(Finding { kind, item, line });
        match token {
            TokenTree::Group(group) => {
                if group.delimiter() == Delimiter::Bracket
                    && previous() == "#"
                    && let Some(kind) = trusting(group.stream())
                {
                    let keyword = (i..tokens.len()).find(|&j| ITEMS.contains(&text(j).as_str()));
                    let mut item = path.clone();
                    item.extend(keyword.map(|j| text(j + 1)));
                    found(kind, item.join("::"));
                }
                let opens_scope = group.delimiter() == Delimiter::Brace;
                let name = if opens_scope { scope.take() } else { None };
                let depth = path.len();
                path.extend(name);
                walk(group.stream(), path, findings);
                path.truncate(depth);
            }
            TokenTree::Punct(punct) if punct.as_char() == ';' => scope = None,
            TokenTree::Ident(ident) => match ident.to_string().as_str() {
                "mod" | "fn" | "trait"
                    if matches!(tokens.get(i + 1), Some(TokenTree::Ident(_))) =>
                {
                    scope = Some(text(i + 1));
                }
                // An impl block, rather than an `impl Trait` type: it follows an item or an
                // attribute.
                "impl" if matches!(previous().chars().next(), None | Some(';' | '{' | '[')) => {
                    scope = impl_type(&tokens[i + 1..]);
                }
                // `axiom fn` and `broadcast axiom fn` have no body, and Verus trusts them as it
                // trusts `external_body`, with no attribute in the source.
                "axiom" if text(i + 1) == "fn" => {
                    let mut item = path.clone();
                    item.push(text(i + 2));
                    found("axiom", item.join("::"));
                }
                "assume_specification" => {
                    if let Some(j) = (i..tokens.len()).find(|&j| text(j).starts_with('[')) {
                        let brackets = text(j).replace(' ', "");
                        found(
                            "assume_specification",
                            brackets[1..brackets.len() - 1].to_owned(),
                        );
                    }
                }
                call @ ("assume" | "admit")
                    if text(i + 1).starts_with('(')
                        && !matches!(previous().as_str(), "." | "fn") =>
                {
                    let kind = if call == "assume" { "assume" } else { "admit" };
                    found(kind, path.join("::"));
                }
                _ => {}
            },
            _ => {}
        }
    }
}

/// The trusting `verifier` attribute in `attribute`, the tokens in `#[...]`'s brackets, if any:
/// `verifier::<name>` or `verifier(<name>)`, at the top or nested, as in `cfg_attr`. Only paths
/// count, so literals, such as the text of a doc comment, never match.
fn trusting(attribute: TokenStream) -> Option<&'static str> {
    let tokens: Vec<_> = attribute.into_iter().collect();
    let punct =
        |i: usize, c| matches!(tokens.get(i), Some(TokenTree::Punct(p)) if p.as_char() == c);
    tokens
        .iter()
        .enumerate()
        .find_map(|(i, token)| match token {
            TokenTree::Ident(ident) if ident == "verifier" => {
                let name = match tokens.get(i + 1) {
                    Some(TokenTree::Group(group))
                        if group.delimiter() == Delimiter::Parenthesis =>
                    {
                        group.stream().into_iter().next()
                    }
                    _ if punct(i + 1, ':') && punct(i + 2, ':') => tokens.get(i + 3).cloned(),
                    _ => None,
                };
                let name = name.and_then(|name| match name {
                    TokenTree::Ident(name) => Some(name.to_string()),
                    _ => None,
                })?;
                ATTRIBUTES.into_iter().find(|&attribute| attribute == name)
            }
            TokenTree::Group(group) => trusting(group.stream()),
            _ => None,
        })
}

/// The type that an `impl` block implements, from the tokens after `impl`.
fn impl_type(tokens: &[TokenTree]) -> Option<String> {
    let mut angles = 0;
    let mut name = None;
    for token in tokens {
        match token {
            TokenTree::Punct(punct) if punct.as_char() == '<' => angles += 1,
            TokenTree::Punct(punct) if punct.as_char() == '>' => angles -= 1,
            TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => break,
            TokenTree::Ident(ident) if angles == 0 => match ident.to_string().as_str() {
                "where" => break,
                "for" => name = None,
                ident => name = Some(ident.to_owned()),
            },
            _ => {}
        }
    }
    name
}

#[cfg(test)]
mod tests;
