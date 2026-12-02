//! Finds trust annotations in Rust source: Verus's `external_*` attributes, `assume_specification`,
//! and calls to `assume` and `admit`.

use std::str::FromStr;

use anyhow::{Result, anyhow};
use proc_macro2::{Delimiter, TokenStream, TokenTree};

/// A trust annotation.
#[derive(Debug, PartialEq, Eq)]
pub struct Finding {
    /// The attribute or keyword, such as `external_body`.
    pub kind: &'static str,
    /// The annotated item's path; for `assume_specification`, the specified function; for
    /// `assume` and `admit`, the function that calls them.
    pub item: String,
    pub line: usize,
}

/// The `verifier` attributes that trust the item they annotate.
const ATTRIBUTES: [&str; 4] = [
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
                    && let Some(kind) = trusting(&text(i))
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
                "mod" | "fn" if matches!(tokens.get(i + 1), Some(TokenTree::Ident(_))) => {
                    scope = Some(text(i + 1));
                }
                // An impl block, rather than an `impl Trait` type: it follows an item or an
                // attribute.
                "impl" if matches!(previous().chars().next(), None | Some(';' | '{' | '[')) => {
                    scope = impl_type(&tokens[i + 1..]);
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

/// The trusting `verifier` attribute in `attribute`, the text of `#[...]`'s brackets, if any.
fn trusting(attribute: &str) -> Option<&'static str> {
    let attribute = attribute.replace(' ', "");
    ATTRIBUTES.into_iter().find(|name| {
        attribute.contains(&format!("verifier::{name}"))
            || attribute.contains(&format!("verifier({name})"))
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
