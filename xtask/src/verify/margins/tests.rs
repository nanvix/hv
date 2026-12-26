// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Share, owner, queries, report, statistics, totals};

/// A Verus report whose two modules hold `f`, `g`, and a second `g`, as two impls' methods may.
const REPORT: &str = r#"{
  "verification-results": { "success": true },
  "times-ms": { "smt": { "smt-run-module-times": [
    { "module": "a", "function-breakdown": [
      { "function": "c::a::f", "rlimit": 24000000 },
      { "function": "c::a::g", "rlimit": 1000 }
    ] },
    { "module": "b", "function-breakdown": [ { "function": "c::a::g", "rlimit": 3000 } ] }
  ] } }
}"#;

/// A Verus SMT log in which `f` makes two queries, the second through a bit-vector assertion, and
/// `g` one, which checks that its recursion terminates.
const LOG: &str = "\
(get-info :all-statistics)
;; Function-Def c::f
(push)
 (get-info :all-statistics)
 (set-option :rlimit 30000000)
 (check-sat)
 (set-option :rlimit 0)
 (get-info :all-statistics)
(pop)
;; Function-Def c::f
(get-info :all-statistics)
(check-sat)
(get-info :all-statistics)
;; Function-Axioms c::h
;; Spec-Termination c::g
(get-info :all-statistics)
(check-sat)
(get-info :all-statistics)
";

/// Z3's answers in the transcript beside [`LOG`], in order: a statistics report for each `(get-info
/// :all-statistics)`, the first without a resource count because Z3 has counted nothing yet, other
/// answers, and an error.
const ANSWERS: [&str; 13] = [
    "(:version \"4.16.0\")",
    "(:added-eqs 0\n :time      0.00)",
    "(:reason-unknown \"(canceled)\")",
    "(error \"line 7: unsupported (option)\")",
    "(:rlimit-count 300\n :time         0.01)",
    "unsat",
    "(:max-memory   17.14\n :rlimit-count 24392820)",
    "(:rlimit-count 24400000)",
    "unsat",
    "(:rlimit-count 25400000)",
    "(:rlimit-count 25400000)",
    "unsat",
    "(:rlimit-count 25500000)",
];

fn share(function: &str, percent: f64, issue: Option<u64>) -> Share {
    let (krate, function, budget) = ("hv-c".to_owned(), function.to_owned(), 10);
    Share {
        krate,
        function,
        budget,
        percent,
        issue,
    }
}

#[test]
fn totals_come_from_each_modules_breakdown() {
    let counts = totals(REPORT.as_bytes()).unwrap();
    let counts: Vec<_> = counts.iter().map(|(f, &c)| (f.as_str(), c)).collect();
    assert_eq!(counts, [("c::a::f", 24_000_000), ("c::a::g", 3000)]);
    assert!(totals(b"").is_err());
    let error = totals(br#"{"verification-results": {}}"#).unwrap_err();
    assert!(error.to_string().contains("no SMT times"), "{error}");
}

#[test]
fn a_transcript_measures_each_query_from_the_statistics_around_its_check() {
    let exchange = |answer: &&str| {
        let query = ";;;>>> QUERY\n(assert\n true\n)\n(get-info :all-statistics)\n;;;<<<\n";
        format!("{query};;;>>> RESPONSE\n{answer}\n;;;<<<\n")
    };
    let statistics = statistics(&ANSWERS.iter().map(exchange).collect::<String>());
    let measured = queries(LOG, &statistics).unwrap();
    let expected = [("c::f", 24_392_520), ("c::f", 1_000_000), ("c::g", 100_000)];
    assert_eq!(measured, expected);
    let error = queries(LOG, &statistics[1..]).unwrap_err();
    assert!(error.to_string().contains("fewer statistics"), "{error}");
    assert!(queries(LOG, &[statistics, vec![1]].concat()).is_err());
    assert_eq!(
        owner(";; Function-Recommends-Profile-Rerun c::f"),
        Some("c::f")
    );
    assert_eq!(owner(";; Function-Specs c::f"), None);
}

#[test]
fn the_report_lists_functions_above_70_percent_and_fails_those_above_80() {
    let shares = [
        share("c::low", 70.0, None),
        share("c::listed", 75.31, None),
        share("c::known", 84.6, Some(2355)),
        share("c::over", 87.3, None),
    ];
    let (report, over) = report(&shares, "--smt-option smt.random_seed=2");
    assert_eq!(
        over,
        [
            "hv-c's `c::over` takes 87.3% of rlimit 10 under `--smt-option smt.random_seed=2`, \
          above 80%"
        ]
    );
    let rows: Vec<_> = report
        .lines()
        .filter(|line| line.starts_with("| "))
        .collect();
    assert_eq!(
        rows,
        [
            "| Share | Function | Crate | Above 80% |",
            "| 87.3% | `c::over` | hv-c, rlimit 10 | **fails** |",
            "| 84.6% | `c::known` | hv-c, rlimit 10 | #2355 |",
            "| 75.3% | `c::listed` | hv-c, rlimit 10 |  |",
        ]
    );
    let line = "`cargo xtask verify --margins -- --smt-option smt.random_seed=2`: 4 functions in 1 \
                crates, 3 whose largest query is above 70%";
    assert!(report.contains(line), "{report}");
}

#[test]
fn a_report_without_functions_above_70_percent_has_no_table() {
    let (report, over) = report(&[share("c::f", 12.0, None)], "");
    assert!(over.is_empty());
    assert!(report.starts_with("### Proof margins under the default seed\n"));
    assert!(!report.contains('|'), "{report}");
}
