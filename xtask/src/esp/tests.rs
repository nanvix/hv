use std::io::{Cursor, Read};

use fatfs::{FatType, FileSystem, FsOptions};

use super::build;

#[test]
fn paths_that_differ_only_in_case_are_rejected() {
    let files = [
        ("EFI/hv/hv.elf".to_owned(), b"0123456789".to_vec()),
        ("efi/HV/HV.ELF".to_owned(), b"abc".to_vec()),
    ];
    let error = build(&files).unwrap_err().to_string();
    assert!(error.contains("EFI/hv/hv.elf and efi/HV/HV.ELF"), "{error}");
}

#[test]
fn files_read_back_from_the_image() {
    // Larger than what fits next to the FAT structures in the smallest image.
    let big = vec![0xa5; 60 << 20];
    let files = [
        ("EFI/BOOT/BOOTX64.EFI".to_owned(), b"loader".to_vec()),
        ("EFI/BOOT/extra.txt".to_owned(), Vec::new()),
        ("EFI/hv/big.bin".to_owned(), big),
    ];
    let fs = FileSystem::new(Cursor::new(build(&files).unwrap()), FsOptions::new()).unwrap();
    assert_eq!(fs.fat_type(), FatType::Fat32);
    for (path, data) in &files {
        let mut contents = Vec::new();
        let mut file = fs.root_dir().open_file(path).unwrap();
        file.read_to_end(&mut contents).unwrap();
        assert!(contents == *data, "{path} differs");
    }
}
