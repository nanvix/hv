// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Scrubbing (docs/bare-metal.md, "Reports"): every line that a report quotes from a bundle loses
//! what identifies the machine, such as serial numbers, asset tags, UUIDs, and MAC addresses.
//! Model-level identifiers stay, since debugging needs them.

/// The labels whose values go, each with what replaces the value: the rest of the line after the
/// label and its separators. Matched without regard to case, and only where a separator follows, so
/// that a name such as a step's `serialnumber` isn't taken for a label.
const LABELS: [(&str, &str); 11] = [
    ("serial number", "<serial>"),
    ("serialnumber", "<serial>"),
    ("serial_number", "<serial>"),
    ("serial_short", "<serial>"),
    ("serial no", "<serial>"),
    ("serial:", "<serial>"),
    ("serial=", "<serial>"),
    ("iserial", "<serial>"),
    ("{serial}", "<serial>"),
    ("asset tag", "<asset tag>"),
    ("asset_tag", "<asset tag>"),
];

/// What may separate a label from its value.
const SEPARATORS: [char; 6] = [' ', '\t', ':', '=', '"', '\''];

/// `line`, scrubbed.
pub fn line(line: &str) -> String {
    patterns(&labels(line))
}

/// `line` without the values of [`LABELS`].
fn labels(line: &str) -> String {
    let lower = line.to_ascii_lowercase();
    let cut = LABELS
        .iter()
        .filter_map(|(label, with)| {
            let ends = lower.match_indices(label).map(|(at, _)| at + label.len());
            let mut ends = ends
                .filter(|&end| label.ends_with([':', '=']) || lower[end..].starts_with(SEPARATORS));
            Some((ends.next()?, *with))
        })
        .min();
    let Some((mut end, with)) = cut else {
        return line.to_owned();
    };
    end += line[end..].len() - line[end..].trim_start_matches(SEPARATORS).len();
    if end == line.len() {
        return line.to_owned();
    }
    format!("{}{with}", &line[..end])
}

/// `line` with each UUID and MAC address replaced.
fn patterns(line: &str) -> String {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let (mut at, mut copied) = (0, 0);
    while at < bytes.len() {
        let found = if continues(bytes, at) {
            None
        } else if shape(bytes, at, &[8, 4, 4, 4, 12], b'-') {
            Some((36, "<uuid>"))
        } else if shape(bytes, at, &[2; 6], b':') || shape(bytes, at, &[2; 6], b'-') {
            Some((17, "<mac>"))
        } else {
            None
        };
        match found {
            Some((length, with)) => {
                out.push_str(&line[copied..at]);
                out.push_str(with);
                at += length;
                copied = at;
            }
            None => at += 1,
        }
    }
    out.push_str(&line[copied..]);
    out
}

/// Whether the hex digits at `at` continue those before them, as a longer value's later groups
/// do: the byte before is a hex digit, or a separator after a word of hex digits, or the `::` of an
/// IPv6 address. A separator after another word, such as a label's `MAC:`, starts a new value.
fn continues(bytes: &[u8], at: usize) -> bool {
    let Some(&before) = at.checked_sub(1).and_then(|before| bytes.get(before)) else {
        return false;
    };
    if before.is_ascii_hexdigit() {
        return true;
    }
    if before != b':' && before != b'-' {
        return false;
    }
    if before == b':' && at >= 2 && bytes[at - 2] == b':' {
        return true;
    }
    let word: Vec<u8> = (bytes[..at - 1].iter().rev())
        .take_while(|b| b.is_ascii_alphanumeric())
        .copied()
        .collect();
    !word.is_empty() && word.iter().all(u8::is_ascii_hexdigit)
}

/// Whether `bytes` hold, from `at` on, groups of hex digits of these lengths separated by
/// `separator`, and no more of them: no hex digit right after, nor the separator and a hex digit.
fn shape(bytes: &[u8], mut at: usize, groups: &[usize], separator: u8) -> bool {
    for (index, &length) in groups.iter().enumerate() {
        if index > 0 {
            if bytes.get(at) != Some(&separator) {
                return false;
            }
            at += 1;
        }
        let Some(group) = bytes.get(at..at + length) else {
            return false;
        };
        if !group.iter().all(u8::is_ascii_hexdigit) {
            return false;
        }
        at += length;
    }
    let hex = |at: usize| bytes.get(at).is_some_and(u8::is_ascii_hexdigit);
    !hex(at) && !(bytes.get(at) == Some(&separator) && hex(at + 1))
}

#[cfg(test)]
mod tests;
