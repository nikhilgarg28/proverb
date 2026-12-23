// Component timings using the same public operations as sysroot::decode and Library::new.
// Run in fresh processes. The column "prelude" includes lazy initialization of prelude_store.
use proverb_core::chapter13 as c;
use proverb_store::{
    Bytes,
    container::{self, kind},
    terms::{Frozen, Store},
};
use std::{path::Path, sync::Arc, time::Instant};

fn main() {
    let mut start = Instant::now();
    let mut tick = || {
        let elapsed = start.elapsed().as_secs_f64() * 1000.;
        start = Instant::now();
        elapsed
    };
    let bytes = Bytes::map(Path::new(&std::env::args().nth(1).unwrap())).unwrap();
    let f = container::open(&bytes).unwrap();
    assert_eq!(f.header.width, 64);
    assert_eq!(f.header.key, proverb_sysroot::STAMP);
    let idx = f.offset(kind::TERMS).unwrap();
    let frozen = Frozen::open(
        bytes.clone(),
        idx..idx + f.section(kind::TERMS).unwrap().len(),
    )
    .unwrap();
    let mut store = Store::over(Arc::new(frozen));
    let terms = tick();
    let prelude_store = c::prelude_store();
    let prelude = tick();
    assert!(store.extends(prelude_store));
    let extends = tick();
    let (mut p, mut env) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                c::terms::with_ids(&mut store, || {
                    (
                        postcard::from_bytes::<c::Program>(f.section(kind::CORE_PROGRAM).unwrap())
                            .unwrap(),
                        postcard::from_bytes::<proverb_elab::from_typed::Env>(
                            f.section(kind::ELAB_ENV).unwrap(),
                        )
                        .unwrap(),
                    )
                })
            })
            .unwrap()
            .join()
            .unwrap()
    });
    let decode = tick();
    let before_freeze = tick();
    p.freeze();
    env.freeze();
    let freeze = tick();
    let mut top = Store::over_sealed(Arc::new(store));
    let layer = tick();
    let kernel = c::kernel::LibraryKernel::admit(&mut top, &p);
    let admission = tick();
    println!(
        "{terms:.4},{prelude:.4},{extends:.4},{decode:.4},{before_freeze:.4},{freeze:.4},{layer:.4},{admission:.4},{}",
        kernel.is_ok()
    );
}
