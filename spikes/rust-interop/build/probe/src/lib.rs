//! Generated: the size and alignment of every Rust type Proverb holds inline,
//! as a static the build reads back from the object file. Nothing runs, so
//! the same probe works when cross-compiling.
use core::mem::{align_of, size_of};
#[repr(C)]
pub struct Layout { size: u64, align: u64 }
macro_rules! probe { ($($t:ty),*) => { [$(Layout { size: size_of::<$t>() as u64, align: align_of::<$t>() as u64 }),*] } }
#[no_mangle]
#[used]
pub static PROVERB_LAYOUTS: [Layout; 7] = probe!(
    uuid::Uuid, chrono::NaiveDate, chrono::DateTime<chrono::Utc>, regex::Regex,
    indexmap::IndexMap<u32, u64>, Option<core::num::NonZeroU64>, (u8, u128));
