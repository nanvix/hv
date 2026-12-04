use super::{ppm, share};

/// A P6 image of `width` by `height` pixels, with `header`'s text between the magic number and the
/// size.
fn image(header: &str, width: usize, height: usize, pixels: &[[u8; 3]]) -> Vec<u8> {
    let mut data = format!("P6{header}\n{width} {height}\n255\n").into_bytes();
    data.extend(pixels.iter().flatten());
    data
}

#[test]
fn counts_the_pixels_of_exactly_one_color() {
    let red = [0xa0, 0, 0];
    let data = image("", 2, 2, &[red, red, [0xff; 3], red]);
    let (width, height, pixels) = ppm(&data).unwrap();
    assert_eq!((width, height), (2, 2));
    assert_eq!(share(pixels, 0xa0_0000), 0.75);
    assert_eq!(share(pixels, 0xa1_0000), 0.0);
    assert_eq!(share(pixels, 0xff_ffff), 0.25);
}

#[test]
fn reads_a_header_with_comments() {
    let data = image("\n# QEMU screendump\n", 1, 1, &[[1, 2, 3]]);
    assert_eq!(ppm(&data), Some((1, 1, &[1, 2, 3][..])));
}

#[test]
fn waits_for_the_last_pixel() {
    let data = image("", 2, 1, &[[0; 3], [0; 3]]);
    assert!(ppm(&data[..data.len() - 1]).is_none());
    assert!(ppm(&data).is_some());
    assert!(ppm(b"").is_none());
    assert!(ppm(b"P6\n2 1\n").is_none());
}

#[test]
fn rejects_other_formats() {
    assert!(ppm(b"P3\n1 1\n255\n0 0 0\n").is_none());
    assert!(ppm(b"P6\n1 1\n65535\n\0\0\0\0\0\0").is_none());
}
