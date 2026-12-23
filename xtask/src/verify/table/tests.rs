// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::super::margins::{Share, lines};
use super::{Variants, parse, table, variant};

/// The shares of hv-c's functions under each variant, as `--save` writes them.
fn shares(variants: &[(&str, &[(&str, f64)])]) -> Variants {
    let share = |&(function, percent): &(&str, f64)| Share {
        krate: "hv-c".to_owned(),
        function: function.to_owned(),
        budget: 10,
        percent,
        issue: None,
    };
    let read = variants.iter().map(|(name, functions)| {
        let shares: Vec<_> = functions.iter().map(share).collect();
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
        ("spinoff-all", &[("c::same", 40.0), ("c::moved", 10.0)]),
        ("seed-10", &[("c::same", 40.0), ("c::moved", 10.0)]),
        ("seed-2", &[("c::same", 42.0), ("c::moved", 12.5)]),
        ("default", &[("c::same", 40.0), ("c::new", 2.5)]),
    ]);
    let base = shares(&[
        ("default", &[("c::same", 40.0), ("c::moved", 10.0)]),
        ("seed-2", &[("c::same", 40.0), ("c::moved", 10.0)]),
        // The base's run failed.
        ("seed-10", &[]),
    ]);
    let compared = table(&branch, &base);
    assert_eq!(
        rows(&compared),
        [
            "| Function | Crate | default | seed-2 | seed-10 | spinoff-all |",
            "|---|---|---:|---:|---:|---:|",
            "| `c::moved` | hv-c | 10.0 → – | 10.0 → 12.5 | 10.0 | 10.0 |",
            "| `c::new` | hv-c | – → 2.5 | – → – | – | – |",
        ]
    );
    assert!(compared.starts_with("3 functions in hv-c: 2 take more than 70%"));
    let above = shares(&[("seed-3", &[("c::high", 70.4), ("c::low", 70.0)])]);
    let expected = [
        "| Function | Crate | seed-3 |",
        "|---|---|---:|",
        "| `c::high` | hv-c | **70.4** |",
    ];
    assert_eq!(rows(&table(&above, &Variants::new())), expected);
}

#[test]
fn a_table_without_rows_says_what_was_measured() {
    let same = shares(&[("default", &[("c::f", 12.0)])]);
    let compared = table(&same, &same);
    assert!(compared.starts_with("1 functions in hv-c: 0 take more than 70%"));
    assert!(rows(&compared).is_empty());
    let none = table(&Variants::new(), &same);
    assert_eq!(none, "No function was measured.\n");
}
