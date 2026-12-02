//! hvloader's errors: what failed, with what it was doing.

use alloc::format;
use alloc::string::{String, ToString};
use core::fmt;

pub type Result<T> = core::result::Result<T, Error>;

pub struct Error(String);

impl Error {
    pub fn new(message: impl fmt::Display) -> Self {
        Self(message.to_string())
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Describes a failed UEFI call by what hvloader was doing.
pub trait Context<T> {
    fn context(self, doing: impl fmt::Display) -> Result<T>;
}

impl<T, D: fmt::Debug> Context<T> for uefi::Result<T, D> {
    fn context(self, doing: impl fmt::Display) -> Result<T> {
        self.map_err(|error| Error(format!("{doing}: {}", error.status())))
    }
}
