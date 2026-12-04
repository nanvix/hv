// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use anyhow::{Result, anyhow};
use serde_json::json;

use super::{Ctx, run};
use crate::testing::{ctx, json, scratch};

fn fine(_: &Ctx) -> Result<()> {
    Ok(())
}

fn broken(_: &Ctx) -> Result<()> {
    Err(anyhow!("no sysfs"))
}

#[test]
fn runs_every_collector_and_sums_them_up() {
    let dir = scratch("summary");
    let ctx = ctx(&dir);
    assert!(run(&ctx, &[("fine", fine)]).unwrap());
    assert!(!run(&ctx, &[("broken", broken), ("fine", fine)]).unwrap());
    let expected = json!({
        "format": 1,
        "collectors": [
            {"collector": "broken", "result": "no sysfs"},
            {"collector": "fine", "result": "ok"},
        ],
    });
    assert_eq!(json(&dir, "summary.json"), expected);
    fs::remove_dir_all(dir).unwrap();
}
