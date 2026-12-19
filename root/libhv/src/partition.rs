// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Child partitions: their lifecycle and their memory.

use std::sync::Arc;

use hv_abi::hypercall::CallCode;
use hv_abi::memory::Access;
use hv_abi::partition::{
    GetPropertyInput, PartitionId, Property, PropertyOutput, SetPropertyInput,
};
use hvdrv_uapi as uapi;

use crate::hvcall::{bytes, bytes_mut, hvcall};
use crate::{Device, Error, Ioctl, Result, Vp};

/// A child partition of the device's. It starts in setup, in which the VMM sets its properties,
/// CPUID and MSR policy, memory, and VPs, until [`Partition::finalize`]. hvdrv tears it down when
/// it's dropped, or when the device closes.
pub struct Partition {
    pub(crate) device: Arc<dyn Device>,
    pub(crate) id: PartitionId,
}

/// The guest's rights to a range of its memory, which it can always read.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapFlags {
    pub writable: bool,
    pub executable: bool,
}

impl Partition {
    pub(crate) fn create(device: &Arc<dyn Device>, flags: u64) -> Result<Self> {
        let mut arg = uapi::CreatePartition {
            flags,
            ..Default::default()
        };
        // SAFETY: CREATE_PARTITION's argument names no memory.
        let result = unsafe { device.ioctl(Ioctl::CreatePartition(&mut arg)) };
        Error::check("CREATE_PARTITION", result, arg.status)?;
        Ok(Self {
            device: device.clone(),
            id: PartitionId(arg.partition),
        })
    }

    /// hv's ID of the partition.
    pub fn id(&self) -> PartitionId {
        self.id
    }

    /// Ends the partition's setup: its VPs can run, and its properties, policy, and VPs are
    /// fixed.
    pub fn finalize(&self) -> Result<()> {
        let mut arg = uapi::Partition {
            partition: self.id.0,
            ..Default::default()
        };
        // SAFETY: FINALIZE_PARTITION's argument names no memory.
        let result = unsafe { self.device.ioctl(Ioctl::FinalizePartition(&mut arg)) };
        Error::check("FINALIZE_PARTITION", result, arg.status)
    }

    /// Creates VP `index` during setup, in the architectural power-up state, and maps its run
    /// page. The VP keeps the device open; deleting the partition deletes it too.
    pub fn create_vp(&self, index: u32) -> Result<Vp> {
        Vp::create(&self.device, self.id, index)
    }

    /// Reads a property, such as the TSC offset, which a write of any VP's TSC register also
    /// sets.
    pub fn property(&self, property: Property) -> Result<u64> {
        let input = GetPropertyInput {
            partition: self.id,
            property,
            reserved: 0,
        };
        let mut output = PropertyOutput { value: 0 };
        let (name, code) = ("GET_PARTITION_PROPERTY", CallCode::GET_PARTITION_PROPERTY);
        // SAFETY: Reading a property changes no VP's state.
        unsafe {
            hvcall(
                &*self.device,
                name,
                code,
                bytes(&input),
                bytes_mut(&mut output),
            )
        }?;
        Ok(output.value)
    }

    /// Writes a property during setup.
    pub fn set_property(&self, property: Property, value: u64) -> Result<()> {
        let input = SetPropertyInput {
            partition: self.id,
            property,
            reserved: 0,
            value,
        };
        let (name, code) = ("SET_PARTITION_PROPERTY", CallCode::SET_PARTITION_PROPERTY);
        // SAFETY: A property isn't in a VP's run page.
        unsafe { hvcall(&*self.device, name, code, bytes(&input), &mut []) }
    }

    /// Maps `size` bytes of the caller's memory at `user_address` to the guest-physical range at
    /// `gpa`, which mustn't overlap a mapping. hvdrv pins the memory, so it must be anonymous,
    /// memfd, or hugetlbfs memory that the caller may write, whatever the guest's rights; the
    /// addresses and the size are page aligned. hvdrv maps every 2 MiB of the range that's 2 MiB
    /// aligned, in the guest and in the caller, and backed by a huge page, as a large page.
    ///
    /// # Safety
    /// The memory stays mapped in the caller, and no Rust reference covers it, until the range is
    /// unmapped or the partition is torn down: the guest reads and writes it.
    pub unsafe fn map_gpa_range(
        &self,
        user_address: *mut u8,
        size: usize,
        gpa: u64,
        flags: MapFlags,
    ) -> Result<()> {
        let mut access = Access::READ.0;
        if flags.writable {
            access |= Access::WRITE.0;
        }
        if flags.executable {
            access |= Access::EXECUTE.0;
        }
        let mut arg = uapi::MapGpa {
            partition: self.id.0,
            guest_address: gpa,
            user_address: user_address as u64,
            size: size as u64,
            access: access as u32,
            ..Default::default()
        };
        // SAFETY: The caller keeps the memory to the guest until the range is unmapped.
        let result = unsafe { self.device.ioctl(Ioctl::MapGpa(&mut arg)) };
        Error::check("MAP_GPA", result, arg.status)
    }

    /// Unmaps the mappings inside the guest-physical range at `gpa`, page aligned, which may
    /// cover holes but must cover each of its mappings whole. It returns once no CPU can use the
    /// mappings, and hvdrv then unpins their memory.
    pub fn unmap_gpa_range(&self, gpa: u64, size: u64) -> Result<()> {
        let mut arg = uapi::UnmapGpa {
            partition: self.id.0,
            guest_address: gpa,
            size,
            ..Default::default()
        };
        // SAFETY: UNMAP_GPA's argument names guest memory only.
        let result = unsafe { self.device.ioctl(Ioctl::UnmapGpa(&mut arg)) };
        Error::check("UNMAP_GPA", result, arg.status)
    }
}

impl Drop for Partition {
    fn drop(&mut self) {
        // The partition is the device's, so hvdrv takes it out of the device's reach, and logs
        // any failure of its teardown, which only an ABI violation of hv's can cause.
        // SAFETY: DELETE_PARTITION's argument is a partition ID.
        let _ = unsafe { self.device.ioctl(Ioctl::DeletePartition(&mut self.id.0)) };
    }
}
