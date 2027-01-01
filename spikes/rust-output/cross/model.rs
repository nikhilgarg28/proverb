//! Model of a printed library. The loose version deliberately exposes mistakes.
//! Every observation is an ordinary Rust value, even in the broken model.
use std::marker::PhantomData;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

#[cfg(loose)]
#[derive(Clone, Copy, Default)]
pub struct Key {
    pub id: usize,
    pub generation: u8,
}
#[cfg(not(loose))]
pub struct Key {
    id: usize,
    generation: u8,
}

pub struct Lock {
    expected: usize,
    key: Key,
}
impl Lock {
    pub fn valid(&self) -> bool {
        self.expected == self.key.id
    }
    #[cfg(loose)]
    pub fn key(&mut self) -> &mut Key {
        &mut self.key
    }
}

pub fn lock(id: usize) -> Lock {
    Lock {
        expected: id,
        key: Key { id, generation: 1 },
    }
}
pub fn pair() -> (Key, Key) {
    static NEXT: AtomicUsize = AtomicUsize::new(1);
    let Ok(id) = NEXT.try_update(SeqCst, SeqCst, |x| x.checked_add(2)) else {
        std::process::abort()
    };
    (
        Key { id, generation: 1 },
        Key {
            id: id + 1,
            generation: 1,
        },
    )
}
pub fn valid(k: &Key) -> bool {
    k.id != 0 && k.generation == 1
}
pub fn unique(a: Key, b: Key) -> bool {
    a.id != b.id
}

static OPEN: AtomicUsize = AtomicUsize::new(0);
pub fn active() -> usize {
    OPEN.load(SeqCst)
}
pub struct Ticket {
    _private: (),
}
impl Drop for Ticket {
    fn drop(&mut self) {
        OPEN.fetch_sub(1, SeqCst);
    }
}
#[cfg(loose)]
pub fn begin() -> Ticket {
    OPEN.fetch_add(1, SeqCst);
    Ticket { _private: () }
}
#[cfg(loose)]
pub fn install(slot: &mut Option<Ticket>) {
    *slot = Some(begin())
}
#[cfg(loose)]
pub fn visit(f: impl FnOnce(Ticket)) {
    f(begin())
}

// Inference makes Handle usable without a public module path.
mod hidden {
    pub struct Handle {
        used: bool,
    }
    pub fn new() -> Handle {
        Handle { used: false }
    }
    impl Handle {
        #[cfg(loose)]
        pub fn close(&mut self) -> bool {
            !std::mem::replace(&mut self.used, true)
        }
        #[cfg(not(loose))]
        pub fn close(self) -> bool {
            !self.used
        }
    }
}
#[doc(hidden)]
pub fn open() -> hidden::Handle {
    hidden::new()
}

#[doc(hidden)]
/// # Safety
/// The caller has the exclusive release right for this object.
#[cfg(not(loose))]
pub unsafe fn release() -> bool {
    true
}
#[doc(hidden)]
/// # Safety
/// Both values must carry the same erased origin.
#[cfg(not(loose))]
pub unsafe fn depends(a: Key, b: Key) -> bool {
    a.id == b.id
}

#[cfg(loose)]
#[doc(hidden)]
pub fn release() -> bool {
    false
}
#[cfg(loose)]
#[doc(hidden)]
pub fn depends(a: Key, b: Key) -> bool {
    a.id == b.id
}

pub struct Local {
    creator: std::thread::ThreadId,
    #[cfg(not(loose))]
    marker: PhantomData<*mut ()>,
}
pub fn local() -> Local {
    Local {
        creator: std::thread::current().id(),
        #[cfg(not(loose))]
        marker: PhantomData,
    }
}
impl Local {
    pub fn valid(&self) -> bool {
        self.creator == std::thread::current().id()
    }
}

pub struct Owner {
    creator: std::thread::ThreadId,
    _marker: PhantomData<*mut ()>,
}
pub fn owner() -> Owner {
    Owner {
        creator: std::thread::current().id(),
        _marker: PhantomData,
    }
}
impl Owner {
    #[cfg(not(loose))]
    fn valid(&self) -> bool {
        self.creator == std::thread::current().id()
    }
    #[cfg(loose)]
    pub fn job(self) -> impl FnOnce() -> bool {
        move || self.creator == std::thread::current().id()
    }
    #[cfg(not(loose))]
    pub fn job(self) -> impl FnOnce() -> bool {
        move || self.valid()
    }
}

#[cfg(loose)]
pub trait Certified {
    fn check(&self) -> bool;
}
#[cfg(not(loose))]
pub trait Certified: seal::Checked {
    fn check(&self) -> bool;
}
pub fn rely(x: impl Certified) -> bool {
    x.check()
}

mod seal {
    pub trait Checked {}
}
pub trait Law: seal::Checked {
    fn holds(&self) -> bool;
}
pub fn trust<T: Law>(value: T) -> bool {
    value.holds()
}
#[cfg(loose)]
impl<T: ExactSizeIterator> seal::Checked for T {}
#[cfg(loose)]
impl<T: ExactSizeIterator> Law for T {
    fn holds(&self) -> bool {
        self.len() == self.size_hint().0
    }
}

static STATE: AtomicUsize = AtomicUsize::new(1);
pub fn read() -> usize {
    STATE.load(SeqCst)
}
pub fn update(f: impl FnOnce()) {
    #[cfg(loose)]
    STATE.store(0, SeqCst);
    invoke(f);
    STATE.store(1, SeqCst);
}

// Let the hook or a destructor observe only a committed state.
// The ABI barrier deals separately with an escaping panic.
fn invoke<F: FnOnce()>(f: F) {
    extern "C" fn call<F: FnOnce()>(slot: &mut Option<F>) {
        if let Some(f) = slot.take() {
            f()
        }
    }
    call(&mut Some(f));
}

pub fn replace(x: &mut u32, f: impl FnOnce()) {
    *x = 0;
    #[cfg(loose)]
    f();
    #[cfg(not(loose))]
    invoke(f);
    *x = 1;
}

// Additional counterexamples from the independent review.
pub mod exact {

    use std::{any::TypeId, marker::PhantomData};
    pub struct Record<T: 'static> {
        id: TypeId,
        #[cfg(loose)]
        mark: PhantomData<T>,
        #[cfg(not(loose))]
        mark: PhantomData<fn(T) -> T>,
    }
    impl<T: 'static> Record<T> {
        pub fn stamp() -> Self {
            Self {
                id: TypeId::of::<T>(),
                mark: PhantomData,
            }
        }
        pub fn consistent(&self) -> bool {
            self.id == TypeId::of::<T>()
        }
    }
    use std::sync::atomic::{AtomicU8, Ordering::SeqCst};
    static STATE: AtomicU8 = AtomicU8::new(1);
    pub fn read() -> u8 {
        STATE.load(SeqCst)
    }
    #[doc(hidden)]
    pub async fn update() {
        #[cfg(loose)]
        STATE.store(0, SeqCst);
        std::future::pending::<()>().await;
        STATE.store(1, SeqCst);
    }
    pub struct Mutable {
        flag: std::cell::Cell<u8>,
    }
    pub fn mutable() -> Mutable {
        Mutable { flag: 1.into() }
    }
    impl Mutable {
        pub fn valid(&self) -> bool {
            self.flag.get() == 1
        }
        #[cfg(loose)]
        pub fn view(&self) -> &std::cell::Cell<u8> {
            &self.flag
        }
        #[cfg(not(loose))]
        pub fn view(&self) -> u8 {
            self.flag.get()
        }
    }
}
pub mod pinned {

    use std::marker::PhantomPinned;
    use std::pin::Pin;
    pub struct Key {
        id: u32,
        _marker: PhantomPinned,
    }
    pub fn issue(id: u32) -> Key {
        Key {
            id,
            _marker: PhantomPinned,
        }
    }
    pub struct Lock {
        id: u32,
        key: Pin<Box<Key>>,
    }
    pub fn build(id: u32) -> Lock {
        Lock {
            id,
            key: Box::pin(issue(id)),
        }
    }
    impl Lock {
        pub fn valid(&self) -> bool {
            self.id == self.key.id
        }
        #[cfg(loose)]
        pub fn view(&mut self) -> Pin<&mut Key> {
            self.key.as_mut()
        }
        #[cfg(not(loose))]
        pub fn view(&self) -> Pin<&Key> {
            self.key.as_ref()
        }
    }
}
