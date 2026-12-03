// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Failed requests: hvdrv's errno, and hv's status when one of the request's hypercalls failed
//! (docs/hvdrv.md, "Errors").

use std::fmt;
use std::io;

use hv_abi::hypercall::Status;

/// The result of a libhv request.
pub type Result<T> = std::result::Result<T, Error>;

/// A failed request.
#[derive(Debug)]
pub struct Error {
    request: &'static str,
    error: io::Error,
    status: Option<Status>,
}

impl Error {
    /// A request that failed without a hypercall failing.
    pub(crate) fn io(request: &'static str, error: io::Error) -> Self {
        Self {
            request,
            error,
            status: None,
        }
    }

    /// The outcome of an ioctl: its result, and the status that hvdrv wrote to its argument.
    pub(crate) fn check(request: &'static str, result: io::Result<()>, status: u16) -> Result<()> {
        result.map_err(|error| Self {
            request,
            error,
            status: (status != Status::SUCCESS.0).then_some(Status(status)),
        })
    }

    /// The request: hvdrv's ioctl, or hv's call that `HVCALL` made, as `hv-abi` names them.
    pub fn request(&self) -> &'static str {
        self.request
    }

    /// hv's status, if one of the request's hypercalls failed.
    pub fn status(&self) -> Option<Status> {
        self.status
    }

    /// hvdrv's errno, which summarizes the status if there's one.
    pub fn io_error(&self) -> &io::Error {
        &self.error
    }

    pub fn kind(&self) -> io::ErrorKind {
        self.error.kind()
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let request = self.request;
        let Some(status) = self.status else {
            return write!(f, "{request} failed: {}", self.error);
        };
        let code = status.0;
        // hv refuses a partition beyond its limit with NO_RESOURCES, which never asks for a deposit.
        if request == "CREATE_PARTITION" && status == Status::NO_RESOURCES {
            return write!(
                f,
                "{request} failed: partition limit reached (hv returned NO_RESOURCES, {code:#06x})"
            );
        }
        match status_name(status) {
            Some(name) => write!(f, "{request} failed: hv returned {name} ({code:#06x})"),
            None => write!(f, "{request} failed: hv returned status {code:#06x}"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

impl From<Error> for io::Error {
    fn from(error: Error) -> Self {
        Self::new(error.kind(), error)
    }
}

/// The name of a status that hv-abi v0 defines, such as `"INVALID_PARAMETER"`.
pub fn status_name(status: Status) -> Option<&'static str> {
    Some(match status {
        Status::SUCCESS => "SUCCESS",
        Status::INVALID_HYPERCALL_CODE => "INVALID_HYPERCALL_CODE",
        Status::INVALID_HYPERCALL_INPUT => "INVALID_HYPERCALL_INPUT",
        Status::INVALID_ALIGNMENT => "INVALID_ALIGNMENT",
        Status::INVALID_PARAMETER => "INVALID_PARAMETER",
        Status::ACCESS_DENIED => "ACCESS_DENIED",
        Status::INVALID_PARTITION_STATE => "INVALID_PARTITION_STATE",
        Status::UNKNOWN_PROPERTY => "UNKNOWN_PROPERTY",
        Status::PROPERTY_VALUE_OUT_OF_RANGE => "PROPERTY_VALUE_OUT_OF_RANGE",
        Status::INSUFFICIENT_MEMORY => "INSUFFICIENT_MEMORY",
        Status::INVALID_PARTITION_ID => "INVALID_PARTITION_ID",
        Status::INVALID_VP_INDEX => "INVALID_VP_INDEX",
        Status::INVALID_VP_STATE => "INVALID_VP_STATE",
        Status::OBJECT_IN_USE => "OBJECT_IN_USE",
        Status::NO_RESOURCES => "NO_RESOURCES",
        Status::FEATURE_UNAVAILABLE => "FEATURE_UNAVAILABLE",
        Status::INSUFFICIENT_BUFFER => "INSUFFICIENT_BUFFER",
        Status::CPUID_FEATURE_VALIDATION_ERROR => "CPUID_FEATURE_VALIDATION_ERROR",
        Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR => "CPUID_XSAVE_FEATURE_VALIDATION_ERROR",
        Status::INVALID_REGISTER_VALUE => "INVALID_REGISTER_VALUE",
        Status::UNKNOWN_REGISTER_NAME => "UNKNOWN_REGISTER_NAME",
        _ => return None,
    })
}
