// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::ffi::OsString;
use std::iter;

use clap::Parser;

use super::{Args, threads, verus_args};

fn var(value: &str) -> Option<OsString> {
    Some(OsString::from(value))
}

#[derive(Parser)]
struct Cli {
    #[command(flatten)]
    args: Args,
}

fn parse(line: &str) -> Result<Args, clap::Error> {
    let line = iter::once("verify").chain(line.split_whitespace());
    Cli::try_parse_from(line).map(|cli| cli.args)
}

/// The Verus options of a crate's run for the command line `line`, joined with spaces.
fn verus(line: &str, rlimit: Option<u64>, threads: Option<u32>, no_cheating: bool) -> String {
    verus_args(&parse(line).unwrap(), rlimit, threads, no_cheating).join(" ")
}

#[test]
fn each_crate_runs_under_its_budget_unless_rlimit_replaces_it() {
    let all = "--expand-errors --rlimit 10 --num-threads 5 --no-cheating";
    assert_eq!(verus("", Some(10), Some(5), true), all);
    assert_eq!(verus("", None, None, false), "--expand-errors");
    let replaced = "--expand-errors --rlimit 30 -V spinoff-all";
    assert_eq!(
        verus("--rlimit 30 -- -V spinoff-all", Some(10), None, false),
        replaced
    );
}

#[test]
fn partial_verification_drops_no_cheating() {
    let module = "--expand-errors --verify-module m";
    assert_eq!(
        verus("--crate c --verify-module m", None, None, true),
        module
    );
    let function = "--crate c --verify-module m --verify-function f";
    let only = "--expand-errors --verify-only-module m --verify-function f";
    assert_eq!(verus(function, None, None, true), only);
}

#[test]
fn a_function_needs_its_module_and_a_module_its_crate() {
    assert!(parse("--crate c --verify-function f").is_err());
    assert!(parse("--verify-module m").is_err());
}

#[test]
fn threads_come_from_the_flag_then_the_variable() {
    assert_eq!(threads(Some(2), var("5")).unwrap(), Some(2));
    assert_eq!(threads(Some(2), var("not a number")).unwrap(), Some(2));
    assert_eq!(threads(None, var("5")).unwrap(), Some(5));
}

#[test]
fn threads_default_to_verus_without_flag_or_variable() {
    assert_eq!(threads(None, None).unwrap(), None);
    assert_eq!(threads(None, var("")).unwrap(), None);
}

#[test]
fn threads_reject_a_variable_that_isnt_a_positive_integer() {
    for value in ["0", "-1", "four", "4.5", " 5"] {
        let error = threads(None, var(value)).unwrap_err().to_string();
        assert!(error.contains("HV_VERUS_THREADS"), "{value:?}: {error}");
    }
}
