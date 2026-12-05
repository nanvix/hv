// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `hv-bm-replay <bootinfo.bin>`: replays hv's boot checks over hvloader's record of a boot on the
//! test machine, and prints what the replay found (`hv_bm_replay::replay`).

use std::path::PathBuf;
use std::process::ExitCode;
use std::{env, fs};

use hv_bm_format::bootinfo::Record;

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let (Some(path), None) = (args.next().map(PathBuf::from), args.next()) else {
        eprintln!("usage: hv-bm-replay <bootinfo.bin>");
        return ExitCode::from(2);
    };
    let bytes = match fs::read(&path) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("hv-bm-replay: {}: {error}", path.display());
            return ExitCode::FAILURE;
        }
    };
    match Record::parse(&bytes) {
        Ok(record) => {
            print!("{}", hv_bm_replay::replay(&record));
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("hv-bm-replay: {}: not a record: {error:?}", path.display());
            ExitCode::FAILURE
        }
    }
}
