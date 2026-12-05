// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{LAST, format, parse};

#[test]
fn times_format_as_rfc_3339_in_utc() {
    assert_eq!(format(0), "1970-01-01T00:00:00Z");
    assert_eq!(format(951_782_400), "2000-02-29T00:00:00Z");
    assert_eq!(format(1_798_761_599), "2026-12-31T23:59:59Z");
    assert_eq!(format(4_107_542_400), "2100-03-01T00:00:00Z");
    // The form ends with year 9999, and so does a clock that runs past it.
    for secs in [LAST, LAST + 1, u64::MAX] {
        assert_eq!(format(secs), "9999-12-31T23:59:59Z");
    }
    assert_eq!(parse(&format(u64::MAX)), Some(LAST));
}

#[test]
fn times_parse_back_to_their_seconds() {
    // Every day of four years around a leap day of each kind, at a time of day that varies too.
    for secs in (946_684_800..1_072_915_200).step_by(86_400 + 3_607) {
        assert_eq!(parse(&format(secs)), Some(secs), "{}", format(secs));
    }
    for secs in (4_070_908_800..4_133_980_800).step_by(86_400 * 7 + 59) {
        assert_eq!(parse(&format(secs)), Some(secs), "{}", format(secs));
    }
}

#[test]
fn only_valid_utc_times_in_that_form_parse() {
    for text in [
        "",
        "2026-12-05T09:00:12",
        "2026-12-05T09:00:12+00:00",
        "2026-12-05 09:00:12Z",
        "2026-12-05T09:00:12.5Z",
        "+026-12-05T09:00:12Z",
        "2026-13-05T09:00:12Z",
        "2026-00-05T09:00:12Z",
        "2026-02-29T09:00:12Z",
        "2100-02-29T09:00:12Z",
        "2026-04-31T09:00:12Z",
        "2026-12-00T09:00:12Z",
        "2026-12-05T24:00:00Z",
        "2026-12-05T09:60:00Z",
        "2026-12-05T09:00:60Z",
        "1969-12-31T23:59:59Z",
    ] {
        assert_eq!(parse(text), None, "{text:?}");
    }
    assert_eq!(parse("2000-02-29T12:00:00Z"), Some(951_825_600));
}
