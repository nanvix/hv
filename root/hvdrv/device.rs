// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `/dev/hv`: the misc device that hvdrv registers under hv, and the files that open it
//! (docs/hvdrv.md, "The /dev/hv interface").

use core::{
    mem::offset_of,
    sync::atomic::{AtomicU64, AtomicUsize, Ordering},
};

use kernel::{
    bindings, c_str, container_of,
    error::to_result,
    fs::File,
    ioctl::_IOC_SIZE,
    miscdevice::{MiscDevice, MiscDeviceOptions, MiscDeviceRegistration},
    mm::virt::VmaNew,
    new_mutex,
    page::PAGE_SIZE,
    prelude::*,
    sync::{Arc, Mutex},
    transmute::AsBytes,
    types::Opaque,
    uaccess::{UserSlice, UserSliceReader, UserSliceWriter},
};

use crate::{
    deposits::Deposits,
    discovery::Hv,
    hv_abi::{
        hypercall::{CallCode, Status},
        memory::Access,
        partition::{CreatePartitionInput, CreatePartitionOutput, PartitionId},
        vp::{StateType, VpIndex},
    },
    hypercall::{self, Pages},
    memory::GuestMemory,
    partition::Partition,
    passthrough::{self, Names},
    run::Marks,
    state::STATE_MAX,
    uapi,
    vp::Vp,
};

/// `/dev/hv`, and what its files share.
#[pin_data(PinnedDrop)]
pub(crate) struct Device {
    hv: Hv,
    deposits: Arc<Deposits>,
    marks: Marks,
    /// The kernel crate's file operations for [`HvFile`], with this module as their owner, so that
    /// each open file holds a reference to the module. The kernel crate's own registration leaves
    /// the owner unset, and the module could then be unloaded while a file is open.
    #[pin]
    fops: Opaque<bindings::file_operations>,
    /// The misc device, which uses `fops`: registered last, and deregistered first.
    #[pin]
    misc: Opaque<bindings::miscdevice>,
}

// SAFETY: After registration, only the kernel's misc core, which serializes its accesses, uses the
// misc device and its file operations; files only read `hv`, and `deposits` is thread-safe.
unsafe impl Send for Device {}
// SAFETY: As for `Send`.
unsafe impl Sync for Device {}

impl Device {
    /// Registers `/dev/hv`, for the `hv` that discovery found.
    pub(crate) fn register(hv: Hv) -> impl PinInit<Self, Error> {
        let raw = MiscDeviceOptions { name: c_str!("hv") }.into_raw::<HvFile>();
        let fops = bindings::file_operations {
            owner: crate::THIS_MODULE.as_ptr(),
            // SAFETY: `into_raw` points `fops` at the kernel crate's static file operations.
            ..unsafe { *raw.fops }
        };
        try_pin_init!(&this in Self {
            hv,
            deposits: Deposits::new()?,
            marks: Marks::new()?,
            fops: Opaque::new(fops),
            misc <- Opaque::try_ffi_init(move |misc: *mut bindings::miscdevice| {
                // SAFETY: `fops` is initialized, and it's pinned until the device is dropped,
                // after `misc` is deregistered.
                let fops = unsafe { Opaque::cast_into(&raw const (*this.as_ptr()).fops) };
                // SAFETY: The initializer may write to `misc`, which stays pinned until it's
                // deregistered, when the device is dropped.
                to_result(unsafe {
                    misc.write(bindings::miscdevice { fops, ..raw });
                    bindings::misc_register(misc)
                })
            }),
        })
    }
}

#[pinned_drop]
impl PinnedDrop for Device {
    fn drop(self: Pin<&mut Self>) {
        // SAFETY: The initializer registered `misc`.
        unsafe { bindings::misc_deregister(self.misc.get()) };
    }
}

/// An open `/dev/hv`, and the partitions that it created.
#[pin_data]
pub(crate) struct HvFile {
    device: &'static Device,
    #[pin]
    partitions: Mutex<KVec<Arc<Partition>>>,
    /// The `mmap` offset, in pages, of the next VP's run page.
    next_offset: AtomicU64,
}

#[vtable]
impl MiscDevice for HvFile {
    type Ptr = Pin<KBox<Self>>;

    fn open(_file: &File, misc: &MiscDeviceRegistration<Self>) -> Result<Pin<KBox<Self>>> {
        // SAFETY: `capable` only reads the current task's credentials.
        if !unsafe { bindings::capable(bindings::CAP_SYS_ADMIN as c_int) } {
            return Err(EPERM);
        }
        let misc = Opaque::cast_from(misc.as_raw()).cast_mut();
        // SAFETY: Only a `Device` registers `HvFile`'s misc device, as its `misc` field, and the
        // kernel crate's registration is a transparent wrapper of it. The file holds a reference
        // to the module, which drops its `Device` only when it's unloaded, after every file closes.
        let device = unsafe { &*container_of!(misc, Device, misc) };
        KBox::try_pin_init(
            try_pin_init!(Self {
                device,
                partitions <- new_mutex!(KVec::new()),
                next_offset: AtomicU64::new(0),
            }),
            GFP_KERNEL,
        )
    }

    fn mmap(me: Pin<&Self>, _file: &File, vma: &VmaNew) -> Result {
        // SAFETY: The VMA is being set up, and nothing else accesses it meanwhile.
        let offset = unsafe { (*vma.as_ptr()).vm_pgoff } as u64;
        let partitions = me.partitions.lock();
        let vp = partitions
            .iter()
            .find_map(|partition| partition.vp_at(offset));
        drop(partitions);
        vp.ok_or(EINVAL)?.map(vma)
    }

    fn ioctl(me: Pin<&Self>, _file: &File, cmd: u32, arg: usize) -> Result<isize> {
        // An ioctl's status stays zero unless one of its hypercalls fails (`uapi`), even when
        // hvdrv fails before it writes the argument back.
        if let Some(offset) = status_offset(cmd) {
            let status = UserPtr::from_addr(arg.wrapping_add(offset));
            UserSlice::new(status, size_of::<u16>())
                .writer()
                .write(&0u16)?;
        }
        let user = UserSlice::new(UserPtr::from_addr(arg), _IOC_SIZE(cmd));
        match cmd {
            uapi::GET_INFO => me.info(user.writer()),
            uapi::CREATE_PARTITION => me.create_partition(user),
            uapi::DELETE_PARTITION => me.delete_partition(user.reader()),
            uapi::FINALIZE_PARTITION => me.finalize_partition(user),
            uapi::MAP_GPA => me.map_gpa(user),
            uapi::UNMAP_GPA => me.unmap_gpa(user),
            uapi::CREATE_VP => me.create_vp(user),
            uapi::DELETE_VP => me.delete_vp(user),
            uapi::RUN_VP => me.run_vp(user),
            uapi::GET_VP_STATE => me.vp_state(user, false),
            uapi::SET_VP_STATE => me.vp_state(user, true),
            uapi::HVCALL => me.hvcall(user),
            _ => Err(ENOTTY),
        }?;
        Ok(0)
    }
}

impl HvFile {
    fn info(&self, mut writer: UserSliceWriter) -> Result {
        let hv = &self.device.hv;
        writer.write(&uapi::Info {
            version: uapi::VERSION,
            abi_version: hv.version,
            features: hv.features.0,
            max_vps: hv.max_vps,
            gpa_width: hv.gpa_width,
            reserved: 0,
            tsc_frequency: hv.tsc_frequency,
        })
    }

    fn create_partition(&self, user: UserSlice) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::CreatePartition = reader.read()?;
        if arg.flags != 0 || arg.reserved != [0; 3] {
            return Err(EINVAL);
        }
        let pages = Pages::new()?;
        pages.write(0, &CreatePartitionInput { flags: 0 })?;
        // The partition's own allocations come first, so that once hv creates it, hvdrv tracks it.
        let memory = KBox::pin_init(new_mutex!(GuestMemory::new()?), GFP_KERNEL)?;
        let vps = KBox::pin_init(new_mutex!(KVec::new()), GFP_KERNEL)?;
        let deposits = &self.device.deposits;
        let deposited = AtomicUsize::new(0);
        let status = deposits.call(&deposited, || pages.simple(CallCode::CREATE_PARTITION));
        arg.partition = 0;
        arg.status = status.0;
        if status != Status::SUCCESS {
            deposits.reclaim(deposited.into_inner());
            return reply(writer, &arg, Ok(status));
        }
        let output: CreatePartitionOutput = pages.read(0)?;
        // From here on, dropping the partition deletes it again.
        let partition = Arc::new(
            Partition {
                id: output.partition,
                deposited,
                deposits: deposits.clone(),
                memory,
                vps,
            },
            GFP_KERNEL,
        )?;
        arg.partition = partition.id.0;
        // The file holds the partition before its caller learns the ID, and lets it go again if
        // the caller can't. This call holds it too until then, so that hv can't give its ID to a
        // new partition meanwhile, even if a DELETE_PARTITION drops the file's reference.
        self.partitions.lock().push(partition.clone(), GFP_KERNEL)?;
        let replied = reply(writer, &arg, Ok(status));
        if replied.is_err() {
            let mut partitions = self.partitions.lock();
            let index = partitions.iter().position(|p| p.id.0 == arg.partition);
            let removed = index.map(|index| partitions.remove(index));
            drop(partitions);
            drop(removed);
        }
        replied
    }

    fn delete_partition(&self, mut reader: UserSliceReader) -> Result {
        let id: u64 = reader.read()?;
        let mut partitions = self.partitions.lock();
        let index = partitions.iter().position(|p| p.id.0 == id).ok_or(ENOENT)?;
        let partition = partitions.remove(index)?;
        drop(partitions);
        // The partition is out of the file's reach, and its teardown runs once the last call that
        // uses it returns: maybe this one, when it drops its reference.
        drop(partition);
        Ok(())
    }

    fn finalize_partition(&self, user: UserSlice) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::Partition = reader.read()?;
        if arg.reserved != [0; 3] {
            return Err(EINVAL);
        }
        let partition = self.partition(arg.partition)?;
        let (status, _) = hypercall::fast(CallCode::FINALIZE_PARTITION, partition.id.0, 0);
        arg.status = status.0;
        reply_status(writer, &arg, Ok(status))
    }

    fn map_gpa(&self, user: UserSlice) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::MapGpa = reader.read()?;
        let (first, count) = pages(arg.guest_address, arg.size)?;
        let access = Access(arg.access.into());
        let address = usize::try_from(arg.user_address)?;
        let aligned =
            address.is_multiple_of(PAGE_SIZE) && address.checked_add(count * PAGE_SIZE).is_some();
        if arg.reserved != 0 || !access.is_valid() || !aligned {
            return Err(EINVAL);
        }
        let partition = self.partition(arg.partition)?;
        let result = partition.map(first, address, count, access);
        arg.status = result.as_ref().map_or(0, |status| status.0);
        reply_status(writer, &arg, result)
    }

    fn unmap_gpa(&self, user: UserSlice) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::UnmapGpa = reader.read()?;
        let (first, count) = pages(arg.guest_address, arg.size)?;
        if arg.reserved != [0; 3] {
            return Err(EINVAL);
        }
        let partition = self.partition(arg.partition)?;
        let result = partition.unmap(first, count as u64);
        arg.status = result.as_ref().map_or(0, |status| status.0);
        reply_status(writer, &arg, result)
    }

    fn create_vp(&self, user: UserSlice) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::CreateVp = reader.read()?;
        if arg.reserved != 0 {
            return Err(EINVAL);
        }
        let partition = self.partition(arg.partition)?;
        let pages = (uapi::RUN_PAGE_SIZE / PAGE_SIZE) as u64;
        let offset = self.next_offset.fetch_add(pages, Ordering::Relaxed);
        let result = partition.create_vp(VpIndex(arg.vp), offset);
        arg.status = result.as_ref().map_or(0, |status| status.0);
        arg.run_page_offset = match result {
            Ok(Status::SUCCESS) => offset * PAGE_SIZE as u64,
            _ => 0,
        };
        reply(writer, &arg, result)
    }

    fn delete_vp(&self, user: UserSlice) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::Vp = reader.read()?;
        if arg.reserved != 0 {
            return Err(EINVAL);
        }
        let partition = self.partition(arg.partition)?;
        let result = partition.delete_vp(VpIndex(arg.vp));
        arg.status = result.as_ref().map_or(0, |status| status.0);
        reply_status(writer, &arg, result)
    }

    fn run_vp(&self, user: UserSlice) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::Vp = reader.read()?;
        if arg.reserved != 0 {
            return Err(EINVAL);
        }
        let partition = self.partition(arg.partition)?;
        let result = partition.run_vp(VpIndex(arg.vp), &self.device.marks);
        arg.status = result.as_ref().map_or(0, |status| status.0);
        reply_status(writer, &arg, result)
    }

    /// `GET_VP_STATE`, or `SET_VP_STATE` with `set`.
    fn vp_state(&self, user: UserSlice, set: bool) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::VpState = reader.read()?;
        let size = usize::try_from(arg.size)?;
        if arg.reserved != [0; 3] || size > STATE_MAX {
            return Err(EINVAL);
        }
        let partition = self.partition(arg.partition)?;
        let buffer = UserPtr::from_addr(usize::try_from(arg.buffer)?);
        let (vp, state) = (VpIndex(arg.vp), StateType(arg.state));
        let result = partition.vp_state(vp, state, buffer, size, set);
        if let (false, Ok((_, size))) = (set, &result) {
            arg.size = *size;
        }
        let result = result.map(|(status, _)| status);
        arg.status = result.as_ref().map_or(0, |status| status.0);
        // Only GET_VP_STATE has an output besides the status: the size.
        if set {
            reply_status(writer, &arg, result)
        } else {
            reply(writer, &arg, result)
        }
    }

    fn hvcall(&self, user: UserSlice) -> Result {
        let (mut reader, writer) = user.reader_writer();
        let mut arg: uapi::Hvcall = reader.read()?;
        let code = CallCode(arg.code);
        let names = passthrough::names(code).ok_or(EINVAL)?;
        let (input_size, output_size) = (arg.input_size as usize, arg.output_size as usize);
        if arg.reserved != 0 || input_size > PAGE_SIZE || output_size > PAGE_SIZE {
            return Err(EINVAL);
        }
        let (input, output) = (usize::try_from(arg.input)?, usize::try_from(arg.output)?);
        // New zeroed pages: past the caller's input, hv and the check below read zeros, and past
        // hv's output, the caller gets zeros.
        let pages = Pages::new()?;
        let input = UserSlice::new(UserPtr::from_addr(input), input_size);
        pages.copy_in(&mut input.reader(), input_size)?;
        // hv reads hvdrv's copy of the input, so the partition that it names can't change after
        // this check; the call holds the partition until it returns.
        let partition = match names {
            Names::Nothing => None,
            names => match pages.read_input::<u64>(0)? {
                id if id == PartitionId::ROOT.0 && names == Names::PartitionOrRoot => None,
                id => Some(self.partition(id)?),
            },
        };
        // A call that needs an idle VP keeps it so: a VP runs on one thread at a time.
        let vp = match (names, &partition) {
            (Names::IdleVp, Some(partition)) => {
                let index = VpIndex(pages.read_input(passthrough::VP_OFFSET)?);
                Some(partition.vp(index).ok_or(ENOENT)?)
            }
            _ => None,
        };
        let _claim = vp.as_deref().map(Vp::claim).transpose()?;
        // Only calls on a child need metadata, which its deposits hold.
        let status = match &partition {
            Some(partition) => {
                let call = || pages.simple(code);
                partition.deposits.call(&partition.deposited, call)
            }
            None => pages.simple(code).status(),
        };
        arg.status = status.0;
        if status == Status::SUCCESS {
            let output = UserSlice::new(UserPtr::from_addr(output), output_size);
            pages.copy_out(&mut output.writer(), output_size)?;
        }
        reply_status(writer, &arg, Ok(status))
    }

    /// One of the file's partitions, which the caller holds until its call returns.
    fn partition(&self, id: u64) -> Result<Arc<Partition>> {
        let partitions = self.partitions.lock();
        let partition = partitions.iter().find(|p| p.id.0 == id).ok_or(ENOENT)?;
        Ok(partition.clone())
    }
}

/// The guest pages of the `size` bytes from guest-physical `address`: the first, and how many.
fn pages(address: u64, size: u64) -> Result<(u64, usize)> {
    let page = PAGE_SIZE as u64;
    if !address.is_multiple_of(page)
        || !size.is_multiple_of(page)
        || size == 0
        || address.checked_add(size).is_none()
    {
        return Err(EINVAL);
    }
    Ok((address / page, usize::try_from(size / page)?))
}

/// Where the argument of ioctl `cmd`, one that hvdrv answers, holds the status of the hypercall
/// that failed, if it does.
fn status_offset(cmd: u32) -> Option<usize> {
    Some(match cmd {
        uapi::CREATE_PARTITION => offset_of!(uapi::CreatePartition, status),
        uapi::FINALIZE_PARTITION => offset_of!(uapi::Partition, status),
        uapi::MAP_GPA => offset_of!(uapi::MapGpa, status),
        uapi::UNMAP_GPA => offset_of!(uapi::UnmapGpa, status),
        uapi::CREATE_VP => offset_of!(uapi::CreateVp, status),
        uapi::DELETE_VP | uapi::RUN_VP => offset_of!(uapi::Vp, status),
        uapi::GET_VP_STATE | uapi::SET_VP_STATE => offset_of!(uapi::VpState, status),
        uapi::HVCALL => offset_of!(uapi::Hvcall, status),
        _ => return None,
    })
}

/// Writes an ioctl's argument back, and fails as `result` does: with the errno of the status of the
/// hypercall that failed, or with the error that stopped the ioctl first.
fn reply<T: AsBytes>(mut writer: UserSliceWriter, arg: &T, result: Result<Status>) -> Result {
    writer.write(arg)?;
    match result? {
        Status::SUCCESS => Ok(()),
        status => Err(hypercall::errno(status)),
    }
}

/// [`reply`] for an ioctl whose argument has no output but `status`, which `ioctl` zeroed: it
/// writes the argument back only when a hypercall failed, so that a call that took effect can't
/// fail for an argument in read-only memory.
fn reply_status<T: AsBytes>(writer: UserSliceWriter, arg: &T, result: Result<Status>) -> Result {
    match result? {
        Status::SUCCESS => Ok(()),
        status => reply(writer, arg, Ok(status)),
    }
}
