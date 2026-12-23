// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::super::margins::{Share, lines};
use super::{Variants, parse, table, variant};

/// hv-c's shares under each variant, read back from what `--save` writes. A variant's functions
/// come as words, each with its share after it.
fn shares(variants: &[(&str, &str)]) -> Variants {
    let share = |words: &[&str]| Share {
        krate: "hv-c".to_owned(),
        function: words[0].to_owned(),
        budget: 10,
        percent: words[1].parse().unwrap(),
        issue: None,
    };
    let read = variants.iter().map(|(name, functions)| {
        let words: Vec<_> = functions.split_whitespace().collect();
        let shares: Vec<_> = words.chunks(2).map(share).collect();
        (variant(name), parse(&lines(&shares)).unwrap())
    });
    read.collect()
}

fn rows(table: &str) -> Vec<&str> {
    table.lines().filter(|line| line.starts_with('|')).collect()
}

#[test]
fn the_table_lists_functions_above_70_percent_and_those_that_moved() {
    let branch = shares(&[
        ("seed-10", "falls 10 high 84 rises 40"),
        ("seed-2", "falls 10 high 75 rises 42.5 stays 42"),
        ("default", "falls 10 high 84 new 2.5 rises 40"),
    ]);
    let base = shares(&[
        ("seed-10", ""), // The base's run failed.
        ("seed-2", "falls 12.5 high 75 rises 40 stays 40"),
        ("default", "falls 10 high 84 rises 40"),
    ]);
    let compared = table(&branch, &base);
    assert_eq!(
        rows(&compared),
        [
            "| Function | Crate | largest | default | seed-2 | seed-10 |",
            "|---|---|---:|---:|---:|---:|",
            "| `high` | hv-c | **84.0!** → **84.0!** | **84.0!** → **84.0!** | **75.0** → **75.0** \
             | **84.0!** |",
            "| `rises` | hv-c | 40.0 → 42.5 | 40.0 → 40.0 | 40.0 → 42.5 | 40.0 |",
            "| `falls` | hv-c | 12.5 → 10.0 | 10.0 → 10.0 | 12.5 → 10.0 | 10.0 |",
            "| `new` | hv-c | – → 2.5 | – → 2.5 | – → – | – |",
        ]
    );
    assert!(compared.starts_with("5 functions in hv-c: 4 take more than 70%"));
    let missing = "\n**Not compared,** since the base has no shares there: hv-c (seed-10).\n";
    assert!(compared.contains(missing), "{compared}");
}

#[test]
fn a_table_without_a_base_compares_nothing() {
    let branch = shares(&[("spinoff-all", "high 70.001"), ("seed-3", "high 70")]);
    let alone = table(&branch, &Variants::new());
    let expected = [
        "| Function | Crate | largest | seed-3 | spinoff-all |",
        "|---|---|---:|---:|---:|",
        "| `high` | hv-c | **70.0** | 70.0 | **70.0** |",
    ];
    assert_eq!(rows(&alone), expected);
    assert!(!alone.contains("base"), "{alone}");
}

#[test]
fn a_table_without_rows_says_what_was_measured() {
    let same = shares(&[("default", "f 12")]);
    let compared = table(&same, &same);
    assert!(compared.starts_with("1 functions in hv-c: 0 take more than 70%"));
    assert!(!compared.contains('|') && !compared.contains("Not compared"));
    let none = table(&Variants::new(), &same);
    assert_eq!(none, "No function was measured.\n");
}
