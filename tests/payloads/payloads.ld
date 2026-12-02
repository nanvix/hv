/* Copyright(c) The Maintainers of Nanvix. */
/* Licensed under the MIT License. */

/*
 * The payload is a static PIE linked at PAYLOAD_BASE, where QEMU's PVH loader puts it. Its entry
 * code applies the relative relocations, so a loader may also put it elsewhere.
 */
PAYLOAD_BASE = 0x200000;
ENTRY(pvh_start)

SECTIONS
{
    . = PAYLOAD_BASE;
    __image_start = .;
    .text : { *(.text.boot) *(.text .text.*) }
    .rodata : { *(.rodata .rodata.*) }
    .note.Xen : { KEEP(*(.note.Xen)) }
    .dynsym : { *(.dynsym) }
    .gnu.hash : { *(.gnu.hash) }
    .hash : { *(.hash) }
    .dynstr : { *(.dynstr) }
    .rela.dyn : {
        __rela_start = .;
        *(.rela.dyn)
        __rela_end = .;
    }
    . = ALIGN(4K);
    .data.rel.ro : { *(.data.rel.ro .data.rel.ro.*) }
    .dynamic : { *(.dynamic) }
    .got : { *(.got .got.*) }
    .data : { *(.data .data.*) }
    .bss : {
        __bss_start = .;
        *(.bss .bss.*)
        __bss_end = .;
    }
    __image_end = .;
}

/* The 32-bit PVH code runs before relocation, at its link address, where these hold. */
PVH_ENTRY = ABSOLUTE(pvh_start);
BOOT_DATA = ABSOLUTE(boot_data);
