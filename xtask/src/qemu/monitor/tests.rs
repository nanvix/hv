use std::io::{BufRead, BufReader};
use std::net::TcpStream;
use std::time::Duration;

use super::Monitor;

/// The connection that a QEMU makes to the `-monitor` value `value`.
fn connect(value: &str) -> TcpStream {
    let address = value.strip_prefix("tcp:").unwrap().split(',').next();
    TcpStream::connect(address.unwrap()).unwrap()
}

#[test]
fn a_command_goes_to_the_last_boots_monitor() {
    let (mut monitor, value) = Monitor::listen().unwrap();
    assert!(monitor.send("nmi").is_err(), "no QEMU has connected");
    // The first boot hung in the firmware, so xtask killed its QEMU and started another.
    drop(connect(&value));
    let last = connect(&value);
    last.set_read_timeout(Some(Duration::from_millis(100)))
        .unwrap();
    let mut last = BufReader::new(last);
    let mut line = String::new();
    // The listener may see a connection a moment after this side does, so try again.
    let came = (0..50).any(|_| monitor.send("nmi").is_ok() && last.read_line(&mut line).is_ok());
    assert!(came);
    assert_eq!(line, "nmi\n");
}
