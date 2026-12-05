// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The times that the formats hold: RFC 3339 times in UTC, to the second, such as
//! `2026-12-05T09:00:12Z`, from the OS's clock. The runner writes them in that one form only, and
//! reads them back to measure a run's and a step's time across boots.

/// The last second that the form holds, 9999-12-31T23:59:59Z.
pub const LAST: u64 = 253_402_300_799;

/// The RFC 3339 time `secs` seconds after the Unix epoch. A clock past [`LAST`] reads as `LAST`, so
/// that every time the runner writes parses back: the times only measure durations, which such a
/// clock makes meaningless anyway, and the run goes on.
pub fn format(secs: u64) -> String {
    let secs = secs.min(LAST);
    let (year, month, day) = civil(secs / 86_400);
    let rest = secs % 86_400;
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z",
        rest / 3600,
        rest / 60 % 60,
        rest % 60
    )
}

/// The seconds after the Unix epoch of `text`, a time in [`format`]'s form, or `None` if it isn't
/// one: a valid date and time, in UTC, without fractions of a second.
pub fn parse(text: &str) -> Option<u64> {
    let bytes = text.as_bytes();
    let shape = b"0000-00-00T00:00:00Z";
    if bytes.len() != shape.len()
        || !(bytes.iter().zip(shape)).all(|(&byte, &want)| match want {
            b'0' => byte.is_ascii_digit(),
            _ => byte == want,
        })
    {
        return None;
    }
    let field = |at: usize, len: usize| text[at..at + len].parse::<u64>().ok();
    let (year, month, day) = (field(0, 4)?, field(5, 2)?, field(8, 2)?);
    let (hour, minute, second) = (field(11, 2)?, field(14, 2)?, field(17, 2)?);
    let days = days_since_epoch(year, month, day)?;
    (hour < 24 && minute < 60 && second < 60)
        .then(|| days * 86_400 + hour * 3600 + minute * 60 + second)
}

/// The date `days` days after 1970-01-01, in the proleptic Gregorian calendar (Howard Hinnant's
/// `civil_from_days`, for dates from the epoch on).
fn civil(days: u64) -> (u64, u64, u64) {
    // Days since 0000-03-01, so that each 400-year era starts on a March 1st.
    let days = days + 719_468;
    let era = days / 146_097;
    let day_of_era = days % 146_097;
    let year_of_era =
        (day_of_era - day_of_era / 1460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let shifted_month = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * shifted_month + 2) / 5 + 1;
    let month = if shifted_month < 10 {
        shifted_month + 3
    } else {
        shifted_month - 9
    };
    let year = era * 400 + year_of_era + u64::from(month <= 2);
    (year, month, day)
}

/// The days from 1970-01-01 to a date, or `None` if it isn't a valid date from then on.
fn days_since_epoch(year: u64, month: u64, day: u64) -> Option<u64> {
    let leap = year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400));
    let length = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return None,
    };
    if year < 1970 || !(1..=length).contains(&day) {
        return None;
    }
    // Hinnant's `days_from_civil`: years start on March 1st, so a leap day ends its year.
    let year = if month <= 2 { year - 1 } else { year };
    let (era, year_of_era) = (year / 400, year % 400);
    let shifted_month = if month > 2 { month - 3 } else { month + 9 };
    let day_of_year = (153 * shifted_month + 2) / 5 + day - 1;
    let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
    Some(era * 146_097 + day_of_era - 719_468)
}

#[cfg(test)]
mod tests;
