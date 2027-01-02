pub fn boom(b: bool)->u32{ if b {panic!("from the crate")} 7 }
pub fn thread(){ let _ = std::thread::spawn(||{ boom(true); }).join(); }
pub fn caught(){ let _ = std::panic::catch_unwind(||{ boom(true); }); }
pub fn resumed(){ let _ = std::panic::catch_unwind(||{ std::panic::resume_unwind(Box::new(1)); }); }
#[track_caller] pub fn tc(){ panic!("track") }
