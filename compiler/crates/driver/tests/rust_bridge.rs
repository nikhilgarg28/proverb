//! Programs that use Rust crates (RFC 0228). They need `proverb-rust-bridge`,
//! which is built here with rustc's own libraries:
//! `rustup component add rustc-dev llvm-tools`. So they run only when asked for:
//! `cargo test -p proverb-driver --test rust_bridge -- --ignored`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

const HEAD: &str = "use std::ops::abort;
use std::perm::{Abort, Globals, Heap};
use std::thread::{Deadlock, Spawn, Suspend};

fn check(ok: bool) needs(&Abort) { if !ok { abort() } }
";

fn rustc() -> (String, PathBuf) {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let output = Command::new(&rustc)
        .args(["--print", "sysroot"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    let sysroot = String::from_utf8(output.stdout).unwrap().trim().into();
    (rustc, sysroot)
}

fn bridge() -> &'static Path {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT.get_or_init(|| {
        if let Some(path) = std::env::var_os("PROVERB_RUST_BRIDGE") {
            return path.into();
        }
        let to = Path::new(env!("CARGO_TARGET_TMPDIR")).join("rust_bridge");
        let status = Command::new(env!("CARGO"))
            .args(["build", "--quiet", "--target-dir"])
            .arg(&to)
            .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../rust_bridge"))
            .env("RUSTC_BOOTSTRAP", "1")
            .status()
            .unwrap();
        assert!(
            status.success(),
            "the bridge needs rustc-dev and llvm-tools"
        );
        to.join("debug/proverb-rust-bridge")
    })
}

struct Fixture(tempfile::TempDir);

impl Fixture {
    /// A program with one Rust crate, `helpers`. `uses` comes before `main`.
    fn new(rust: &str, uses: &str, main: &str) -> Self {
        let f = Self(tempfile::tempdir().unwrap());
        f.write(
            "Proverb.toml",
            "[package]\nname = \"app\"\n\n[dependencies.rust]\nhelpers = { path = \"helpers\" }\n",
        );
        f.rust("helpers", rust);
        f.main(uses, main);
        f
    }

    fn main(&self, uses: &str, main: &str) {
        let needs = "Abort, Heap, Globals, Spawn, Deadlock, &mut Suspend";
        let text = format!("{HEAD}{uses}\nfn main() needs({needs}) {{\n{main}\n}}\n");
        self.write("src/main.prvb", &text);
    }

    fn rust(&self, name: &str, text: &str) {
        self.write(
            &format!("{name}/Cargo.toml"),
            &format!("[package]\nname = \"{name}\"\nedition = \"2024\"\n"),
        );
        self.write(&format!("{name}/src/lib.rs"), text);
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.path().join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn command(&self, arguments: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_proverb"));
        command
            .args(arguments)
            .current_dir(self.0.path())
            .env("CARGO_NET_OFFLINE", "true")
            .env("PROVERB_RUST", rustc().1)
            .env("PROVERB_RUST_BRIDGE", bridge());
        command
    }

    fn proverb(&self, arguments: &[&str]) -> (Output, String) {
        let output = self.command(arguments).output().unwrap();
        let said = [&output.stdout, &output.stderr].map(|b| String::from_utf8_lossy(b));
        let said = said.concat();
        (output, said)
    }

    fn succeeds(&self, arguments: &[&str]) {
        let (output, said) = self.proverb(arguments);
        assert!(output.status.success(), "{said}");
        assert!(!said.contains("warning"), "{said}");
    }

    fn fails(&self, arguments: &[&str], why: &str) {
        let (output, said) = self.proverb(arguments);
        assert!(!output.status.success(), "accepted, but expected: {why}");
        assert!(said.contains(why), "expected {why:?} in:\n{said}");
    }
}

#[test]
#[ignore = "needs rustc-dev"]
fn values_text_and_errors_cross() {
    let f = Fixture::new(
        "pub struct Book { words: Vec<String> }
         impl Book {
             pub fn new() -> Self { Book { words: vec![] } }
             pub fn add(&mut self, word: &str) -> Result<usize, String> {
                 if word.is_empty() { return Err(\"no word\".into()) }
                 self.words.push(word.into());
                 Ok(self.words.len())
             }
             pub fn longest(&self) -> Option<&str> { self.words.iter().map(|w| w.as_str()).max_by_key(|w| w.len()) }
         }
         #[derive(Clone, Copy)]
         pub enum Side { Left, Right(u32) }
         pub fn turned(side: Side) -> Side { match side { Side::Left => Side::Right(1), Side::Right(_) => Side::Left } }",
        "use rust::helpers::{Book, Side, turned};",
        "    let mut book = Book::new();
    match book.add(\"fig\") { Ok(n) => check(n == 1), Err(_) => abort() }
    match book.add(\"\") { Ok(_) => abort(), Err(e) => check(e.len() == 7) }
    match turned(Side::Left) { Side::Right(n) => check(n == 1), Side::Left => abort() }",
    );
    f.succeeds(&["run"]);
}

#[test]
#[ignore = "needs rustc-dev"]
fn slices_are_lent_without_a_copy() {
    let f = Fixture::new(
        "pub fn double(xs: &mut [i64]) { for x in xs { *x *= 2 } }
         pub fn total(xs: &[u32]) -> u32 { xs.iter().sum() }
         pub struct Source { at: u8 }
         impl Source {
             pub fn new() -> Self { Source { at: 0 } }
             pub fn seen(&self) -> &[u8] { std::slice::from_ref(&self.at) }
             pub async fn read(&mut self, to: &mut [u8]) -> usize {
                 for x in to.iter_mut() { self.at += 1; *x = self.at }
                 to.len()
             }
         }",
        "use rust::helpers::{Source, double, total};",
        "    let mut a = [3i64; 2];
    double(&mut a[..]);
    check(a[0] == 6 && a[1] == 6);
    let b = [1u32, 2, 3];
    check(total(&b[1..]) == 5);
    let mut s = Source::new();
    let mut c = [0u8; 4];
    check(s.read(&mut c[..]) == 4 && c[3] == 4);
    check(s.seen().len() == 1);",
    );
    f.succeeds(&["run"]);
}

#[test]
#[ignore = "needs rustc-dev"]
fn rust_calls_a_proverb_type_that_may_abort() {
    let rust = "pub trait Keep { fn keep(&self, n: u32) -> bool; }
         pub fn count(upto: u32, k: &dyn Keep) -> u32 { (0..upto).filter(|n| k.keep(*n)).count() as u32 }";
    let uses = "use rust::prelude::Rust;
use rust::helpers::{Keep, count};
struct Below { n: u32 }
impl Keep for Below {
    fn keep(&self, n: u32) -> bool needs(&Rust) { if n < 100 { n < self.n } else { abort() } }
}";
    let f = Fixture::new(
        rust,
        uses,
        "    let k = Below { n: 3 };
    check(count(10, &k) == 3);",
    );
    f.succeeds(&["run"]);
    f.main(
        uses,
        "    let k = Below { n: 3 };
    check(count(101, &k) == 3);",
    );
    f.fails(&["run"], "explicit abort");
}

#[test]
#[ignore = "needs rustc-dev"]
fn a_change_in_a_rust_body_reaches_the_program() {
    let f = Fixture::new(
        "pub fn answer() -> u32 { 42 }",
        "use rust::helpers::answer;",
        "    check(answer() == 42);",
    );
    f.succeeds(&["run"]);
    f.rust("helpers", "pub fn answer() -> u32 { 41 }");
    f.fails(&["run"], "explicit abort");
}

#[test]
#[ignore = "needs rustc-dev"]
fn a_name_that_cannot_be_used_says_why() {
    let f = Fixture::new(
        "pub fn kept(f: impl Fn(&u32) -> &u32 + Send + 'static) {}
         struct Hidden;
         pub struct Many<const N: usize>(pub [u8; N], Hidden);",
        "use rust::helpers::Hidden;",
        "",
    );
    f.fails(&["check"], "no public `Hidden` in `helpers`");
    f.main("use rust::helpers::kept;", "");
    f.fails(&["check"], "`rust::helpers::kept` in line 6 can't be used");
    f.main("use rust::helpers::Many;", "");
    f.fails(&["check"], "a const parameter");
    f.main("use rust::other::thing;", "");
    f.fails(&["check"], "no Rust crate `other` is listed");
}

#[test]
#[ignore = "needs rustc-dev"]
fn each_crate_sees_what_it_lists() {
    let f = Fixture::new(
        "pub fn one() -> u32 { 1 }",
        "use rust::helpers::one;",
        "    check(one() == 1);",
    );
    f.rust("tried", "pub fn two() -> u32 { 2 }");
    f.write(
        "Proverb.toml",
        "[package]\nname = \"app\"\n\n[dependencies.rust]\nhelpers = { path = \"helpers\" }\n\n\
         [dev-dependencies.rust]\ntried = { path = \"tried\" }\n",
    );
    f.write(
        "tests/both.prvb",
        "use rust::helpers::one;\nuse rust::tried::two;\nuse std::perm::{Abort, Globals, Heap};\n\
         use std::thread::{Deadlock, Spawn};\nuse std::ops::abort;\n\n\
         #[test]\nfn both() needs(Abort, Heap, Globals, Spawn, Deadlock) { if one() != 1 || two() != 2 { abort() } }\n",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["test"]);
    // the program itself has no crate for tests, and nobody has the C functions
    f.main("use rust::tried::two;", "    check(two() == 2);");
    f.fails(&["run"], "cannot resolve `tried`");
    f.main(
        "use rust::helpers::one;\nuse rust::raw;",
        "    check(one() == 1);",
    );
    f.fails(&["run"], "cannot resolve `raw`");
}

#[test]
#[ignore = "needs rustc-dev"]
fn a_package_that_uses_rust_is_trusted_by_name() {
    let f = Fixture::new(
        "pub fn one() -> u32 { 1 }",
        "use near::first;",
        "    check(first() == 1);",
    );
    let manifest = |trusted| {
        format!(
            "[package]\nname = \"app\"\n\n[dependencies]\nnear = {{ path = \"near\"{trusted} }}\n"
        )
    };
    f.write("Proverb.toml", &manifest(""));
    f.write(
        "near/Proverb.toml",
        "[package]\nname = \"near\"\nversion = \"0.1.0\"\n\n[dependencies.rust]\nhelpers = { path = \"../helpers\" }\n",
    );
    f.write(
        "near/src/lib.prvb",
        "use rust::prelude::Rust;\nuse rust::helpers::one;\n\npub fn first() -> u32 needs(&Rust) { one() }\n",
    );
    f.fails(&["run"], "needs a `trusted` approval for version 0.1.0");
    f.write("Proverb.toml", &manifest(", trusted = \"=0.1.0\""));
    f.succeeds(&["run"]);
}

#[test]
#[ignore = "needs rustc-dev"]
fn types_of_the_crates_below_cross() {
    // `a` and `b` give a type of `deep`, each of another version, and neither names it
    let f = Fixture::new(
        "",
        "use rust::a::one;\nuse rust::b::two;",
        "    check(one().get() == 1 && two().get() == 2);",
    );
    for (n, user) in [(1, "a"), (2, "b")] {
        f.rust(
            &format!("deep{n}"),
            "mod inner {
                 pub struct Deep(u32);
                 impl Deep { pub fn new(n: u32) -> Self { Deep(n) } pub fn get(&self) -> u32 { self.0 } }
             }
             pub use inner::Deep;",
        );
        f.write(
            &format!("deep{n}/Cargo.toml"),
            &format!("[package]\nname = \"deep\"\nversion = \"{n}.0.0\"\nedition = \"2024\"\n"),
        );
        let name = ["one", "two"][n - 1];
        f.rust(
            user,
            &format!("pub fn {name}() -> deep::Deep {{ deep::Deep::new({n}) }}"),
        );
        f.write(
            &format!("{user}/Cargo.toml"),
            &format!("[package]\nname = \"{user}\"\nedition = \"2024\"\n\n[dependencies]\ndeep = {{ path = \"../deep{n}\" }}\n"),
        );
    }
    f.write(
        "Proverb.toml",
        "[package]\nname = \"app\"\n\n[dependencies.rust]\na = { path = \"a\" }\nb = { path = \"b\" }\n",
    );
    f.succeeds(&["run"]);
    // which doesn't make it a crate that the program may name
    f.main("use rust::deep::Deep;", "");
    f.fails(&["check"], "no Rust crate `deep` is listed");
}

#[test]
#[ignore = "needs rustc-dev"]
fn a_person_can_ask_what_crosses() {
    let f = Fixture::new(
        "pub mod inner { pub fn one() -> u32 { 1 } }
         pub struct Book(u32);
         impl Book {
             pub fn new() -> Self { Book(1) }
             pub fn pages(&self) -> u32 { self.0 }
             pub fn each<F: Fn() + Send + 'static>(&self, f: F) { std::thread::spawn(f); }
             pub fn deeper(&self) -> Wrap<Wrap<u32>> { Wrap(Wrap(self.0)) }
         }
         pub type Maybe = Option<Book>;
         pub struct Wrap<T>(pub T);
         impl<T> Wrap<T> { pub fn more(self) -> Wrap<Wrap<T>> { Wrap(self) } }
         pub fn two() -> u32 { 2 }",
        "",
        "",
    );
    let shows = |path: &str, lines: &[&str]| {
        let (output, said) = f.proverb(&["bridge", "show", path]);
        assert!(output.status.success(), "{said}");
        for line in lines {
            assert!(
                said.lines().any(|l| l.trim().starts_with(line)),
                "no {line:?} in:\n{said}"
            );
        }
        said
    };
    // `more` gives a new type each time, so only what is asked for is followed.
    let book = [
        "pub fn new() -> Book needs(&Rust)",
        "pub fn pages(&self) -> u32 needs(&Rust)",
        "pub fn each<F: ?Discard + Closed + rust_Fn>(&self, f: F) needs(&Rust)",
    ];
    let said = shows("helpers::Book", &book);
    assert!(!said.contains("two"), "{said}");
    shows("helpers", &book);
    shows(
        "helpers",
        &[
            "pub fn two() -> u32",
            "rust::helpers::Wrap",
            "pub fn more(self) -> Wrap<Wrap<T>> needs(&Rust)",
            "helpers::inner",
        ],
    );
    shows("rust::helpers::inner::one", &["pub fn one() -> u32"]);
    f.fails(
        &["bridge", "show", "helpers::Nope"],
        "no public `Nope` in `helpers`",
    );
    f.fails(
        &["bridge", "show", "other"],
        "no Rust crate `other` is listed",
    );
    // with `each`, which starts a thread with a closure
    let (output, said) = f.proverb(&["bridge", "status"]);
    let status = "helpers 0.0.0: 7 of 7 functions cross";
    assert!(output.status.success() && said.contains(status), "{said}");
    let nothing = "names nothing after `rust::`";
    let (_, said) = f.proverb(&["bridge", "generate"]);
    assert!(said.contains(nothing), "{said}");
    // It leaves nothing behind that a build would take for its own.
    f.main("use rust::helpers::two;", "    check(two() == 2);");
    let (_, said) = f.proverb(&["bridge", "generate"]);
    let path = said
        .lines()
        .find_map(|l| l.strip_prefix("the Proverb side: "));
    let made = std::fs::read_to_string(path.expect(&said)).unwrap();
    assert!(made.contains("pub fn two() -> u32"), "{made}");
    f.succeeds(&["run"]);
}

#[test]
#[ignore = "needs rustc-dev"]
fn a_program_in_memory_calls_rust() {
    let f = Fixture::new(
        "pub fn answer(n: u32) -> u32 { n + 40 }
         pub fn word(n: usize) -> String { \"fig\".repeat(n) }",
        "use rust::helpers::{answer, word};",
        "    check(answer(2) == 42);\n    check(word(2).len() == 6);",
    );
    let in_memory = || {
        let (output, said) = f.proverb(&["run", "--jit"]);
        assert!(said.contains("in memory"), "{said}");
        (output.status.success(), said)
    };
    assert!(in_memory().0);
    // The next runs take over what was linked, and still get the new library.
    f.rust("helpers", "pub fn answer(n: u32) -> u32 { n + 41 }\npub fn word(n: usize) -> String { \"fig\".repeat(n) }");
    let (succeeded, said) = in_memory();
    assert!(!succeeded && said.contains("explicit abort"), "{said}");
    f.rust(
        "helpers",
        "pub fn other(a: u64) -> u64 { a }\npub fn answer(n: u32) -> u32 { n + 41 }",
    );
    f.main(
        "use rust::helpers::{answer, other};",
        "    check(answer(1) == 42);\n    check(other(7) == 7);",
    );
    assert!(in_memory().0);
    // and one without Rust after it
    f.main("", "    check(true);");
    assert!(in_memory().0);
}

#[test]
#[ignore = "needs rustc-dev"]
fn one_form_that_cannot_cross_leaves_the_others() {
    // Bytes give a function pointer, which can't cross. Text is kept by the result,
    // so it comes after the forms that are only lent.
    let f = Fixture::new(
        "pub trait Keeps { type Kept; fn keep(self) -> Self::Kept; }
         impl<'a> Keeps for &'a str { type Kept = Vec<&'a str>; fn keep(self) -> Self::Kept { vec![self] } }
         impl<'a> Keeps for &'a [u8] { type Kept = fn(&'a u8); fn keep(self) -> Self::Kept { |_| () } }
         impl Keeps for u32 { type Kept = u32; fn keep(self) -> u32 { self + 1 } }
         impl Keeps for u64 { type Kept = u64; fn keep(self) -> u64 { self + 2 } }
         pub fn keep<K: Keeps>(k: K) -> K::Kept { k.keep() }",
        "use rust::helpers::{keep, keep_u64};",
        "    check(keep(1u32) == 2u32);\n    check(keep_u64(1u64) == 3u64);",
    );
    f.succeeds(&["run"]);
    f.main(
        "use rust::helpers::{keep, keep_str};",
        "    let s = &\"two\";
    using s.lend() as r { let _kept = keep_str(r); };
    check(keep(1u32) == 2u32);",
    );
    f.succeeds(&["run"]);
    f.main("use rust::helpers::{keep, keep_bytes};", "");
    f.fails(&["check"], "keep_bytes");
}

#[test]
#[ignore = "needs rustc-dev"]
fn what_rust_may_keep_is_left_out() {
    // rustc accepts each of these functions, which is not enough: `Shorten` implies
    // that `'b` outlives `'a`, and the others borrow a value made for the call.
    let f = Fixture::new(
        "use std::marker::PhantomData;
         pub struct Book(Vec<u32>);
         pub struct Iter<'a>(std::slice::Iter<'a, u32>);
         impl Book {
             pub fn new() -> Self { Book(vec![7]) }
             pub fn iter(&self) -> Iter<'_> { Iter(self.0.iter()) }
         }
         impl<'a> Iter<'a> { pub fn first(&mut self) -> u32 { *self.0.next().unwrap() } }
         pub struct Shorten<'a, 'b>(PhantomData<&'a &'b ()>);
         impl<'a, 'b> Shorten<'a, 'b> {
             pub fn new(_a: &'a Book, _b: &'b Book) -> Self { Shorten(PhantomData) }
             pub fn run(&self, b: &'b Book) -> Iter<'a> { b.iter() }
         }
         pub struct Inside<'a, 'b>(&'a mut Iter<'b>);
         impl<'b> Iter<'b> { pub fn inside<'a>(&'a mut self) -> Inside<'a, 'b> { Inside(self) } }
         impl Inside<'_, '_> { pub fn first(&mut self) -> u32 { self.0.first() } }
         pub fn pick<'a, 'b>(_: Option<&'a Iter<'b>>, b: &'b Book) -> Iter<'a> { b.iter() }
         pub struct Span { pub start: u32, pub end: u32 }
         impl Span { pub fn bounds(&self) -> &[u32] { std::slice::from_ref(&self.start) } }
         pub trait Keep { fn keep(&self, n: u32) -> bool; }
         pub unsafe trait Len { fn len(&self) -> usize; }
         pub struct Marks<'a>(Vec<&'a Span>, Vec<&'a u32>, Vec<&'a dyn Keep>);
         impl<'a> Marks<'a> {
             pub fn new() -> Self { Marks(vec![], vec![], vec![]) }
             pub fn span(&mut self, s: &'a Span) { self.0.push(s) }
             pub fn number(&mut self, n: &'a u32) { self.1.push(n) }
             pub fn keep(&mut self, k: &'a dyn Keep) { self.2.push(k) }
             pub fn len(&self, l: &dyn Len) -> usize { l.len() }
             pub fn count(&self) -> usize { self.0.len() }
         }",
        "",
        "",
    );
    let shows = |path: &str, crosses: &[&str], left_out: &[&str]| {
        let (output, said) = f.proverb(&["bridge", "show", path]);
        assert!(output.status.success(), "{said}");
        for name in crosses {
            assert!(said.contains(&format!("pub fn {name}")), "{name}: {said}");
        }
        for reason in left_out {
            assert!(said.contains(reason), "{reason}: {said}");
        }
    };
    let outlives = "a lifetime that has to outlive another, which no parameter shows";
    shows(
        "helpers::Shorten",
        &["run"],
        &[&format!("Shorten::new: {outlives}")],
    );
    shows("helpers::pick", &[], &[outlives]);
    // Here the value that is lent shows it.
    shows("helpers::Iter", &["first", "inside"], &[]);
    let copied = "a borrow that Rust may keep of a value that is copied";
    shows("helpers::Span", &[], &[&format!("Span::bounds: {copied}")]);
    shows(
        "helpers::Marks",
        &["new", "count"],
        &[
            &format!("Marks::span: {copied}"),
            &format!("Marks::number: {copied}"),
            "Marks::keep: an implementation of a trait that Rust may keep",
            "Marks::len: the trait `Len`, which is `unsafe` to implement",
        ],
    );
    // The rest of the crate still builds and runs.
    f.main(
        "use rust::helpers::Book;",
        "    let b = Book::new();
             let n = using b.lend() as r { let mut i = Book::iter(r); let mut j = i.first(); j };
             check(n == 7u32);",
    );
    f.succeeds(&["run"]);
}

#[test]
#[ignore = "needs rustc-dev"]
fn stated_permissions_count_in_every_crate() {
    // What the attribute `#[proverb::needs(..)]` leaves behind is this documentation.
    let own = "#[doc = \"Proverb: needs() because it returns a number\"]
         pub fn near() -> u32 { 1 }
         pub use below::far;
         #[doc = \"Proverb: needs()\"]
         pub fn bare() -> u32 { 3 }
         #[doc = \"Proverb: needs(Rust, Suspend)\"]
         pub fn sleeps(n: u32) -> u32 { n }
         #[doc = \"Proverb: needs(Rust, Suspend)\"]
         pub fn stays(n: &std::cell::Cell<u32>) -> u32 { n.get() }";
    let f = Fixture::new(
        own,
        "use rust::helpers::near;\nfn quiet() -> u32 { near() }",
        "    check(quiet() == 1);",
    );
    let below =
        "#[doc = \"Proverb: needs() because it returns a number\"]\npub fn far() -> u32 { 2 }";
    f.rust("below", below);
    f.write(
        "helpers/Cargo.toml",
        "[package]\nname = \"helpers\"\nedition = \"2024\"\n\n[dependencies]\nbelow = { path = \"../below\" }\n",
    );
    f.succeeds(&["run"]);
    f.main(
        "use rust::helpers::far;\nfn quiet() -> u32 { far() }",
        "    check(quiet() == 2);",
    );
    f.succeeds(&["run"]);
    // The claim is trusted, so the report has it with its reason.
    let (output, said) = f.proverb(&["build", "--trust-report", "report.txt"]);
    assert!(output.status.success(), "{said}");
    let report = fs::read_to_string(f.0.path().join("report.txt")).unwrap();
    assert!(
        report.contains("needs no more: it returns a number"),
        "{report}"
    );
    f.main("use rust::helpers::bare;", "    check(bare() == 3);");
    f.fails(&["check"], "without a reason");
    let (_, said) = f.proverb(&["bridge", "show", "helpers"]);
    assert!(said.contains("pub fn sleeps"), "{said}");
    assert!(
        said.contains("stays: `Suspend`, for which the call may run on another thread"),
        "{said}"
    );
}

#[test]
#[ignore = "needs rustc-dev"]
fn arrays_and_wide_integers_cross() {
    let f = Fixture::new(
        r#"pub struct Small { pub b: bool, pub n: u16 }
pub struct Point { pub x: u32, pub s: Small }
pub enum Kind { Dot(u8), Line(Point), Other }
pub fn turn(ps: [Point; 2]) -> [Point; 2] { let [a, b] = ps; [b, a] }
pub fn kinds(k: [Kind; 3]) -> [Kind; 3] { let [a, b, c] = k; [c, a, b] }
pub fn grid(x: [[u8; 3]; 2]) -> [[u8; 2]; 3] { std::array::from_fn(|i| std::array::from_fn(|j| x[j][i])) }
pub fn grid_ref(x: &[[u8; 3]; 2]) -> &[[u8; 3]; 2] { x }
pub fn cgrid(x: [[char; 2]; 2]) -> [[char; 2]; 2] { [x[1], x[0]] }
pub fn wides(x: [u128; 2]) -> Option<[i128; 2]> { Some([-(x[1] as i128), x[0] as i128]) }
pub fn floats(x: [f64; 3]) -> ([f32; 3], u128) { (x.map(|v| v as f32 * 2.0), 7) }
pub fn empty(x: [u32; 0]) -> [u64; 0] { x.map(u64::from) }
pub fn empties(x: [[u32; 0]; 3]) -> [[u32; 0]; 3] { x }
pub fn big(x: [u64; 1000]) -> [u64; 1000] { x.map(|v| v + 1) }
pub fn maybe(x: Option<[u8; 4]>) -> Result<[u8; 4], [u16; 2]> { x.ok_or([1, 2]) }
pub fn cell(x: &u128) -> u128 { *x * 2 }
pub struct Hash { h: [u8; 32], w: u128 }
impl Hash {
    pub fn new(h: [u8; 32], w: u128) -> Self { Hash { h, w } }
    pub fn wide(&self) -> &u128 { &self.w }
    pub fn bytes(&self) -> &[u8; 32] { &self.h }
    pub fn fields(&self) -> (u32, &[u8; 32]) { (9, &self.h) }
    pub fn point(&self) -> Option<&[u8; 32]> { Some(&self.h) }
}
pub struct Parts<const N: usize> { v: [u16; N] }
impl<const N: usize> Parts<N> { pub fn of(v: [u16; N]) -> Self { Parts { v } } pub fn get(&self) -> [u16; N] { self.v } }
pub type Two = Parts<2>;
pub struct Lent { s: [Small; 2] }
impl Lent { pub fn new() -> Self { Lent { s: [Small { b: true, n: 1 }, Small { b: false, n: 2 }] } } pub fn small(&self) -> &[Small; 2] { &self.s } }
pub fn larger<'a>(a: &'a u32, b: &'a u32) -> &'a u32 { a.max(b) }
pub struct Inner { pub n: u8 }
pub struct Outer { pub i: Inner, pub m: u32 }
pub struct Keeps { o: Outer }
impl Keeps { pub fn new() -> Self { Keeps { o: Outer { i: Inner { n: 3 }, m: 4 } } } pub fn outer(&self) -> &Outer { &self.o } }
#[derive(Clone, Copy)]
pub struct Twin { pub a: u32, pub b: bool }
pub fn twins(x: [[Twin; 2]; 2]) -> [[Twin; 2]; 2] { [[x[0][1], x[0][0]], [x[1][1], x[1][0]]] }
pub fn total(xs: &[u128]) -> u128 { xs.iter().sum() }"#,
        "use rust::helpers::{Hash, Keeps, Kind, Point, Small, Twin, Two, big, cell, cgrid, empties, empty, floats, grid, grid_ref, kinds, larger, maybe, twins, turn, wides};
fn p(x: u32) -> Point { Point { x: x, s: Small { b: true, n: 5u16 } } }
fn code(k: &Kind) -> u32 { match k { Kind::Dot(n) => n as u32, Kind::Line(p) => p.x, Kind::Other => 99 } }",
        "    let t = turn([p(1), p(2)]);
    check(!(t[0].x != 2 || t[1].x != 1 || t[1].s.n != 5u16 || !t[0].s.b));
    let k = kinds([Kind::Dot(4u8), Kind::Line(p(8)), Kind::Other]);
    check(!(code(&k[0]) != 99 || code(&k[1]) != 4 || code(&k[2]) != 8));
    let g = grid([[1u8, 2u8, 3u8], [4u8, 5u8, 6u8]]);
    check(!(g[0][1] != 4u8 || g[2][0] != 3u8 || g[1][1] != 5u8));
    let rows = [[1u8, 2u8, 3u8], [4u8, 5u8, 6u8]];
    let r = grid_ref(&rows);
    check(!(r[1][2] != 6u8));
    let c = cgrid([['a', 'b'], ['c', 'é']]);
    check(!(c[0][1] != 'é' || c[1][0] != 'a'));
    match wides([18446744073709551617u128, 3u128]) { Some(w) => check(!(w[0] != -3i128 || w[1] != 18446744073709551617i128)), None => abort() }
    let (f, seven) = floats([0.5, 1.5, 2.5]);
    check(!(f[2].to_bits() != 0x40a00000 || f[0].to_bits() != 0x3f800000 || seven != 7u128));
    let e = empty([]);
    check(!(e.len() != 0usize));
    let es = empties([[], [], []]);
    check(!(es.len() != 3usize));
    let b = big([41u64; 1000]);
    check(!(b[999] != 42u64 || b[0] != 42u64));
    match maybe(Some([1u8, 2u8, 3u8, 4u8])) { Ok(x) => check(!(x[3] != 4u8)), Err(_) => abort() }
    match maybe(None) { Ok(_) => abort(), Err(e) => check(!(e[1] != 2u16)) }
    check(!(cell(9223372036854775808u128) != 18446744073709551616u128));
    let h = Hash::new([7u8; 32], 18446744073709551617u128);
    let hs = h.bytes();
    check(!(h.wide() != 18446744073709551617u128 || hs[31] != 7u8));
    let (n, hb) = h.fields();
    check(!(n != 9 || hb[0] != 7u8));
    match h.point() { Some(x) => check(!(x[1] != 7u8)), None => abort() }
    let two = Two::of([3u16, 4u16]).get();
    check(!(two[1] != 4u16));
    check(!(larger(3, 9) != 9));
    let _o = Keeps::new();

    let w = twins([[Twin { a: 1, b: true }, Twin { a: 2, b: false }], [Twin { a: 3, b: true }, Twin { a: 4, b: false }]]);
    check(!(w[0][1].a != 1 || w[1][0].b || w[1][1].a != 3));",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "c", "--profile", "release"]);
    f.main(
        "use rust::helpers::total;",
        "    let xs = [1u128, 2u128];\n    let _n = total(&xs[..]);",
    );
    f.fails(&["check"], "`&[u128]`");
}

#[test]
#[ignore = "needs rustc-dev"]
fn a_rust_function_may_never_return() {
    let f = Fixture::new(
        "pub fn quit(code: i32) -> ! { std::process::exit(code) }
         pub fn next() -> Result<u32, !> { Ok(7) }
         pub fn take(r: Result<u32, !>) -> u32 { match r { Ok(n) => n } }
         pub trait End { fn end(&self, n: u32) -> !; }
         pub fn until(e: &dyn End) -> u32 { e.end(8) }",
        "use rust::helpers::quit;\nfn code(n: u32) -> u32 needs(&Abort, &Heap, &Globals, &Spawn, &Deadlock) { if n == 1 { 5 } else { quit(7) } }",
        "    check(code(1) == 5);\n    let _n = code(2);\n    abort()",
    );
    let (output, said) = f.proverb(&["run"]);
    assert_eq!(output.status.code(), Some(7), "{said}");
    f.main("use rust::helpers::next;", "    let _n = next();");
    f.fails(&["check"], "can't take apart yet");
    f.main("use rust::helpers::take;", "    let _n = take(Ok(3));");
    f.fails(&["check"], "`rust::helpers::take`");
    f.main(
        "use rust::prelude::Rust;\nuse rust::helpers::{End, quit, until};\nstruct Quits {}\nimpl End for Quits { fn end(&self, n: u32) -> ! needs(&Rust) { quit(i32::truncate(n)) } }",
        "    let quits = Quits {};\n    let _n = until(&quits);",
    );
    let (output, said) = f.proverb(&["run"]);
    assert_eq!(output.status.code(), Some(8), "{said}");
}

/// Either language may move, swap or drop a value, which lies in the place
/// where the program put it (`rust.generic.values`).
#[test]
#[ignore = "needs rustc-dev"]
fn rust_values_lie_in_place() {
    let rust = "use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
         static GONE: AtomicU32 = AtomicU32::new(0);
         pub fn gone() -> u32 { GONE.load(SeqCst) }
         pub struct Book { words: Vec<String>, n: u8 }
         impl Drop for Book { fn drop(&mut self) { GONE.fetch_add(1, SeqCst); } }
         impl Book {
             pub fn new(n: u8) -> Self { Book { words: vec![], n } }
             pub fn add(&mut self, w: &str) { self.words.push(w.to_string()) }
             pub fn count(&self) -> usize { self.words.len() }
             pub fn n(&self) -> u8 { self.n }
             pub fn when(self, yes: bool) -> Option<Book> { if yes { Some(self) } else { None } }
             pub fn seen(&self) -> Option<&Book> { Some(self) }
         }
         pub fn swap(a: &mut Book, b: &mut Book) { std::mem::swap(a, b) }
         pub fn larger<'a>(a: &'a mut Book, b: &'a mut Book) -> &'a mut Book { if a.n > b.n { a } else { b } }
         pub struct Small(u8, u8, u8);
         impl Small { pub fn new() -> Self { Small(1, 2, 3) } pub fn sum(&self) -> u8 { self.0 + self.1 + self.2 } }
         pub struct Empty(());
         impl Empty { pub fn new() -> Self { Empty(()) } pub fn seven(self) -> u32 { 7 } }
         pub struct Wide(u128, u8);
         impl Wide {
             pub fn new(n: u8) -> Self { Wide(n as u128, n) }
             pub fn placed(&self) -> bool { (&raw const *self).addr() % 16 == 0 }
             pub fn same(&self) -> bool { self.0 == self.1 as u128 }
         }
         #[repr(align(64))]
         pub struct Line(u8);
         impl Line { pub fn new() -> Self { Line(1) } }
         pub struct Guard(());
         impl Drop for Guard { fn drop(&mut self) {} }
         impl Guard { pub fn new() -> Self { Guard(()) } }";
    let uses = "use rust::helpers::{Book, Empty, Small, Wide, gone, larger, swap};
use std::mem::{align_of, size_of};
struct Shelf { a: Book, n: u32, b: Book }
impl Drop for Shelf {
    type Needs = rust::prelude::Rust;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _a = self.a; let _b = self.b; }
}
struct Odd { first: u8, wide: Wide }
fn books() needs(&Abort, &Heap, &Globals, &Spawn, &Deadlock) {
    let mut s = Shelf { a: Book::new(1), n: 5, b: Book::new(2) };
    s.a.add(\"fig\");
    swap(&mut s.a, &mut s.b);
    check(s.a.n() == 2 && s.b.count() == 1 && s.n == 5);
    std::mem::swap(&mut s.a, &mut s.b);
    check(s.a.n() == 1 && s.a.count() == 1);
    let mut moved = s;
    let n = using (moved.a.lend_mut(), moved.b.lend_mut()) as (a, b) {
        let mut big = larger(a, b);
        big.add(\"pear\");
        let mut c = Book::new(9);
        std::mem::swap(&mut big.*, &mut c);
        c.n()
    };
    check(n == 2 && moved.b.n() == 9);
    match Book::new(4).when(true) { Some(x) => check(x.n() == 4), None => abort() }
    match Book::new(5).when(false) { Some(_) => abort(), None => {} }
    let t = Book::new(3);
    let n = using t.lend() as r { match Book::seen(r) { Some(x) => x.n(), None => 0 } };
    check(n == 3);
}";
    let main = "books();
    // 1, 2 and 9 in the shelf and after it, then 4, 5 and 3
    check(gone() == 6);
    check(size_of<Small>() == 3 && Small::new().sum() == 6);
    check(size_of<Empty>() == 0 && Empty::new().seven() == 7);
    let odd = Odd { first: 1, wide: Wide::new(200) };
    check(align_of<Wide>() == 16 && size_of<Wide>() == 32);
    check(odd.first == 1 && odd.wide.placed() && odd.wide.same());";
    let f = Fixture::new(rust, uses, main);
    for backend in ["cranelift", "llvm", "c"] {
        f.succeeds(&["run", "--backend", backend]);
    }
    f.succeeds(&["run", "--profile", "release"]);
    f.main(uses, &main.replace("gone() == 6", "gone() == 5"));
    assert!(!f.proverb(&["run"]).0.status.success());
    f.main(
        "use rust::helpers::Book;",
        "let b = Book::new(1); let _ = &b.it;",
    );
    f.fails(&["check"], "private");
    f.main("use rust::helpers::Line;", "let _ = Line::new();");
    f.fails(&["check"], "whose address is a multiple of 64");
    f.main("use rust::helpers::Guard;", "let _ = Guard::new();");
    f.fails(&["check"], "which has a destructor and no bytes");
}

/// Only the files that the compiler makes may say that C lends a cell.
#[test]
fn a_program_cannot_lend_a_cell_from_c() {
    let f = Fixture(tempfile::tempdir().unwrap());
    f.write("Proverb.toml", "[package]\nname = \"app\"\n");
    f.write("src/t.h", "void *lent(void *x);\n");
    f.write(
        "src/main.prvb",
        "use std::cell::PrimitiveCell;
use std::ffi::c_void;
use std::lifetime::{Alive, Lifetime, Ref};
use std::mem::Ptr;
import c \"t.h\" {
    trusted \"no\" fn lent<k: Lifetime>(x: Ptr<c_void>) -> Ref<k, PrimitiveCell<u32>> needs(&Alive<k>);
}
fn main() {}
",
    );
    // it has no Rust crates, so it needs no bridge
    let output = Command::new(env!("CARGO_BIN_EXE_proverb"))
        .arg("check")
        .current_dir(f.0.path())
        .output()
        .unwrap();
    assert!(!output.status.success());
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(said.contains("cannot give `Ref`"), "{said}");
}

/// Gives the number of the first thing that is wrong, or 0.
const SHELVES: &str = r#"struct Pair { a: u64, b: u8 }
struct Held { t: Token, n: u32 }
impl Drop for Held { type Needs = rust::prelude::Rust; type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _t = self.t; } }
struct Node { n: u32, kids: Shelf<Node> }
impl Drop for Node { type Needs = rust::prelude::Rust; type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _k = self.kids; } }
fn held(n: u32) -> Held needs(&rust::prelude::Rust) { Held { t: Token::new(n), n: n } }
fn plain() -> u32 needs(&rust::prelude::Rust) {
    if same(7u32) != 7 { return 1; }
    let p = same(Pair { a: 5, b: 6 });
    if p.a != 5 || p.b != 6 { return 2; }
    let (q, n) = pick(p, 9u64, 3);
    if q.a != 5 || n != 4 { return 3; }
    let mut s = Shelf::new();
    s.put(q);
    s.put(Pair { a: 8, b: 9 });
    if s.count() != 2 { return 4; }
    let around = (1u64, Inline::new(Pair { a: 3, b: 4 }), 2u64);
    if around.0 != 1 || around.1.n() != 77 || around.2 != 2 { return 8; }
    if around.1.into().a != 3 { return 9; }
    match s.take() { Some(x) => { if x.a != 8 { return 5; } }, None => { return 6; } }
    let _ = s.take();
    match s.take() { Some(_) => { return 7; }, None => {} }
    0
}
fn owned() -> u32 needs(&rust::prelude::Rust) {
    {
        let mut s = Shelf::new();
        s.put(held(1)); s.put(held(2)); s.put(held(4));
        match s.take() { Some(h) => { if h.n != 4 || h.t.n() != 4 { return 11; } }, None => { return 12; } }
        if gone() != 4 { return 13; }
    }
    if gone() != 3 { return 14; }
    { let e = either(held(1), held(2), false); if e.n != 2 { return 15; } if gone() != 1 { return 16; } }
    if gone() != 2 { return 17; }
    match tried(held(8), false) { Ok(_) => { return 18; }, Err(n) => { if n != 7 { return 19; } } }
    if gone() != 8 { return 20; }
    match tried(held(8), true) { Ok(h) => { if h.n != 8 { return 21; } }, Err(_) => { return 22; } }
    if gone() != 8 { return 23; }
    let mut a = held(1); let mut b = held(2);
    swap(&mut a, &mut b);
    if a.n != 2 || b.t.n() != 1 { return 24; }
    0
}
fn nested() -> u32 needs(&rust::prelude::Rust) {
    let mut top = Node { n: 1, kids: Shelf::new() };
    let mut mid = Node { n: 2, kids: Shelf::new() };
    mid.kids.put(Node { n: 3, kids: Shelf::new() });
    top.kids.put(mid);
    if top.kids.count() != 1 { return 31; }
    match top.kids.take() { Some(k) => { if k.n != 2 || k.kids.count() != 1 { return 32; } }, None => { return 33; } }
    let mut of: Shelf<Shelf<u8>> = Shelf::new();
    let mut one = Shelf::new(); one.put(1u8); one.put(2);
    of.put(one);
    match of.take() { Some(x) => { if x.count() != 2 { return 34; } }, None => { return 35; } }
    let mut t: Shelf<Token> = Shelf::new();
    let _ = gone();
    t.put(Token::new(16));
    std::mem::drop(t);
    if gone() != 16 { return 36; }
    0
}
fn lent() -> u32 needs(&rust::prelude::Rust) {
    let mut a = Shelf::new(); a.put(held(1));
    let mut b = Shelf::new(); b.put(held(2)); b.put(held(3));
    let n = using (a.lend(), b.lend()) as (x, y) { longer(x, y).count() };
    if n != 2 { return 41; }
    let n = using b.lend() as y { match Shelf::at_(y, 1) { Some(h) => h.n, None => 0 } };
    if n != 3 { return 42; }
    0
}
fn all() -> u32 needs(&rust::prelude::Rust) {
    let n = plain(); if n != 0 { return n; }
    let n = owned(); if n != 0 { return n; }
    let _ = gone();
    let n = nested(); if n != 0 { return n; }
    let _ = gone();
    let n = lent(); if n != 0 { return n; }
    if gone() != 6 { return 50; }
    0
}"#;

/// The program's own types are arguments of generic Rust code (RFC 0234).
#[test]
#[ignore = "needs rustc-dev"]
fn generic_rust_takes_the_types_of_the_program() {
    let rust = r#"pub struct Shelf<T> { all: Vec<T> }
pub struct Inline<T> { x: T, n: u32 }
impl<T> Inline<T> {
    pub fn new(x: T) -> Self { Inline { x, n: 77 } }
    pub fn n(&self) -> u32 { self.n }
    pub fn into(self) -> T { self.x }
}
impl<T> Shelf<T> {
    pub fn new() -> Self { Shelf { all: vec![] } }
    pub fn put(&mut self, x: T) { self.all.push(x) }
    pub fn take(&mut self) -> Option<T> { self.all.pop() }
    pub fn count(&self) -> usize { self.all.len() }
    pub fn at(&self, i: usize) -> Option<&T> { self.all.get(i) }
}
pub fn same<T>(x: T) -> T { x }
pub fn pick<A, B>(a: A, _b: B, n: u32) -> (A, u32) { (a, n + 1) }
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
static GONE: AtomicU32 = AtomicU32::new(0);
pub struct Token(u32);
impl Token { pub fn new(n: u32) -> Self { Token(n) } pub fn n(&self) -> u32 { self.0 } }
impl Drop for Token { fn drop(&mut self) { GONE.fetch_add(self.0, SeqCst); } }
pub fn gone() -> u32 { GONE.swap(0, SeqCst) }
pub fn either<T>(a: T, b: T, first: bool) -> T { if first { a } else { b } }
pub fn swap<T>(a: &mut T, b: &mut T) { std::mem::swap(a, b) }
pub fn tried<T>(x: T, ok: bool) -> Result<T, u32> { if ok { Ok(x) } else { Err(7) } }
pub fn longer<'a, T>(a: &'a Shelf<T>, b: &'a Shelf<T>) -> &'a Shelf<T> { if a.count() >= b.count() { a } else { b } }"#;
    let uses =
        "use rust::helpers::{Inline, Shelf, Token, either, gone, longer, pick, same, swap, tried};";
    let main = "    check(all() == 0);";
    let f = Fixture::new(rust, &format!("{uses}\n{SHELVES}"), main);
    for options in [
        &["run"][..],
        &["run", "--backend", "c"],
        &["run", "--backend", "c", "--profile", "release"],
    ] {
        f.succeeds(options);
    }
    let test =
        "#[test]\nfn works() needs(Abort, Heap, Globals, Spawn, Deadlock) { check(all() == 0) }";
    f.main(&format!("{uses}\n{SHELVES}\n{test}"), main);
    f.succeeds(&["test"]);
    // a type that gets larger has another size in Rust then, too
    let larger = SHELVES.replace("a: u64, b: u8", "a: u64, b: u8, c: [u64; 9]");
    let larger = larger
        .replace("b: 4 }", "b: 4, c: [3; 9] }")
        .replace("b: 6 }", "b: 6, c: [1; 9] }")
        .replace("b: 9 }", "b: 9, c: [2; 9] }");
    for length in ["9]", "30]"] {
        let larger = larger.replace("9]", length);
        f.main(&format!("{uses}\n{larger}\n{test}"), main);
        f.succeeds(&["run"]);
    }
    f.succeeds(&["test"]);
}

/// Rust's traits are bounds, and rustc says which types have them.
#[test]
#[ignore = "needs rustc-dev"]
fn bounds_by_rust_traits_are_kept() {
    let uses = "use rust::std::collections::HashMap;
use rust::std::string::String as Text;
struct P { a: u32 }";
    let main = "    let k = 1u32;
    let mut a: HashMap<u32, P> = HashMap::new();
    match a.insert(k, P { a: 7 }) { Some(_) => abort(), None => {} }
    check(a.contains_key(&k));
    match a.remove(&k) { Some(p) => check(p.a == 7), None => abort() }
    check(!a.contains_key(&k));
    let mut b: HashMap<Text, u32> = HashMap::new();
    let mut s = Text::new();
    s.push_str(\"x\");
    let _ = b.insert(s, 5u32);
    check(b.contains_key_str(\"x\") && !b.contains_key_str(\"y\"));";
    let f = Fixture::new("", uses, main);
    f.succeeds(&["run"]);
    // no lookup by text among numbers
    f.main(
        uses,
        "    let a: HashMap<u32, u32> = HashMap::new();\n    check(!a.contains_key_str(\"x\"));",
    );
    f.fails(&["check"], "`rust_Borrow_str`");
    // nobody says how a `P` is hashed
    f.main(
        uses,
        "    let mut a: HashMap<P, u32> = HashMap::new();\n    let _ = a.insert(P { a: 1 }, 1u32);",
    );
    f.fails(&["check"], "`P` does not satisfy `rust_");
}

/// The program says how its types are compared and hashed, and Rust's maps do
/// it that way (`rust.generic.implement`).
#[test]
#[ignore = "needs rustc-dev"]
fn types_of_the_program_are_keys_of_rust() {
    let uses = "use rust::helpers::{fresh, least, two};
use rust::std::clone::Clone;
use rust::std::cmp::{Eq, Ord, Ordering, PartialEq, PartialOrd};
use rust::std::collections::{BTreeMap, HashMap};
use rust::std::default::Default;
use rust::std::hash::{Hash, Hasher};
struct Key { a: u32, b: u64 }
// `b` doesn't count
impl PartialEq for Key { fn eq(&self, other: &Self) -> bool needs(&rust::prelude::Rust) { self.a == other.a } }
impl Eq for Key {}
impl Hash for Key {
    fn hash<H: Hasher + ?Discard + ?Send>(&self, state: &mut H) needs(&rust::prelude::Rust) { self.a.hash(&mut state) }
}
// the greatest first
impl Ord for Key {
    fn cmp(&self, other: &Self) -> Ordering needs(&rust::prelude::Rust) {
        if self.a > other.a { Ordering::Less } else if self.a < other.a { Ordering::Greater } else { Ordering::Equal }
    }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> needs(&rust::prelude::Rust) { Some(self.cmp(&other)) }
}
impl Default for Key { fn default() -> Self needs(&rust::prelude::Rust) { Key { a: 77, b: 0 } } }
impl Clone for Key { fn clone(&self) -> Self needs(&rust::prelude::Rust) { Key { a: self.a.wrapping_add(1), b: self.b } } }";
    let f = Fixture::new(
        "pub fn least<T: Ord>(a: T, b: T) -> T { if a < b { a } else { b } }
         pub fn fresh<T: Default>() -> T { T::default() }
         pub fn two<T: Clone>(x: &T) -> (T, T) { (x.clone(), x.clone()) }",
        uses,
        "    let mut m: HashMap<Key, u32> = HashMap::new();
    let mut i = 0u32;
    while i < 100 { let _ = m.insert(Key { a: i, b: 1 }, i); i = i + 1; }
    check(m.len() == 100);
    let k = Key { a: 41, b: 2 };
    match m.remove(&k) { Some(n) => check(n == 41), None => abort() }
    check(!m.contains_key(&k) && m.len() == 99);
    let mut t: BTreeMap<Key, u32> = BTreeMap::new();
    let _ = t.insert(Key { a: 1, b: 0 }, 10u32);
    let _ = t.insert(Key { a: 2, b: 0 }, 20u32);
    match t.pop_first() { Some((k, v)) => check(k.a == 2 && v == 20), None => abort() }
    check(least(Key { a: 3, b: 0 }, Key { a: 5, b: 0 }).a == 5 && least(3u32, 5u32) == 3);
    let d: Key = fresh();
    check(d.a == 77);
    let (x, y) = two(&d);
    check(x.a == 78 && y.a == 78);",
    );
    f.succeeds(&["run"]);
}

const SHAPES: &str = "pub trait Sink { fn put(&mut self, text: &str) -> usize; fn full(&self) -> bool { false } }
    pub trait Shape {
        fn area(&self) -> u64;
        fn grow(&mut self, by: u32);
        fn name(&self) -> Option<char>;
        fn split(self) -> (Self, Self) where Self: Sized;
        fn parse(text: &str) -> Result<Self, u8> where Self: Sized;
        fn show<W: Sink>(&self, to: &mut W) -> usize where Self: Sized;
        fn twice(&self) -> u64 { self.area() * 2 }
    }
    struct Text<'a>(&'a mut String);
    impl Sink for Text<'_> { fn put(&mut self, text: &str) -> usize { self.0.push_str(text); text.len() } }
    struct Count(usize);
    impl Sink for Count { fn put(&mut self, text: &str) -> usize { self.0 += text.len(); self.0 } }
    struct Nothing;
    impl Sink for Nothing { fn put(&mut self, _: &str) -> usize { 0 } }
    pub fn test<S: Shape>(mut s: S) -> (u64, S, S) { s.grow(2); let n = s.twice(); let (a, b) = s.split(); (n, a, b) }
    pub fn named<S: Shape>(s: &S) -> u32 { s.name().map_or(0, |c| c as u32) }
    pub fn read<S: Shape>(text: &str) -> Option<S> { S::parse(text).ok() }
    pub fn right<S: Shape>(s: &S) -> bool {
        let mut out = String::new();
        s.show(&mut Text(&mut out));
        let mut c = Count(0);
        s.show(&mut c);
        out == \"square\" && c.0 == 6 && s.show(&mut Nothing) == 0
    }
    pub fn around<S: Shape + Send + Sync + 'static>(s: S) -> bool {
        let s = std::sync::Arc::new(s);
        let all: Vec<_> = (0..4).map(|_| { let s = s.clone(); std::thread::spawn(move || (0..200).all(|_| right(&*s))) }).collect();
        all.into_iter().all(|t| t.join().unwrap())
    }
    pub fn feed<W: Sink>(to: &mut W, text: &str) -> usize { to.put(text) }
    pub fn hold<W: Sink>(to: &mut W, other: Option<W>) -> usize { other.map_or(0, |_| 1) + to.put(\"\") }
    pub fn beside<W: Sink, X>(_to: &mut W, _x: Option<X>) -> usize { 0 }
    pub fn size<W: Sink>() -> usize { size_of::<W>() }
    pub trait Watch { fn seen(&self, n: u32) -> u32; }
    pub fn watch(w: &dyn Watch) -> u32 { w.seen(20) }
    pub fn watch_it<W: Watch>(w: &W) -> u32 { w.seen(21) }";

/// The same for the traits of a crate, also for a method whose type Rust
/// chooses (`rust.generic.picked`).
#[test]
#[ignore = "needs rustc-dev"]
fn types_of_the_program_implement_traits_of_a_crate() {
    let square = |with: &str, show: &str| {
        format!(
            "use rust::helpers::{{around, {with}, named, read, right, test, watch, watch_it, Shape, Sink, Watch}};
struct Sq {{ side: u32 }}
impl Shape for Sq {{
    fn area(&self) -> u64 needs(&rust::prelude::Rust) {{ (self.side as u64).wrapping_mul(self.side as u64) }}
    fn grow(&mut self, by: u32) needs(&rust::prelude::Rust) {{ self.side = self.side.wrapping_add(by); }}
    fn name(&self) -> Option<char> needs(&rust::prelude::Rust) {{ Some('q') }}
    fn split(self) -> (Self, Self) needs(&rust::prelude::Rust) {{ (Sq {{ side: 1 }}, Sq {{ side: self.side }}) }}
    fn parse(text: &str) -> Result<Self, u8> needs(&rust::prelude::Rust) {{ if text.len() == 3 {{ Ok(Sq {{ side: 3 }}) }} else {{ Err(4u8) }} }}
    fn show<W: Sink + ?Discard + ?Send>(&self, to: &mut W) -> usize needs(&rust::prelude::Rust) {{ {show} }}
}}
struct Two<T> {{ x: T, y: T }}
impl<T: Watch> Watch for Two<T> {{ fn seen(&self, n: u32) -> u32 needs(&rust::prelude::Rust) {{ self.x.seen(n).wrapping_add(self.y.seen(1)) }} }}
struct Plus {{ a: u32 }}
impl Watch for Plus {{ fn seen(&self, n: u32) -> u32 needs(&rust::prelude::Rust) {{ self.a.wrapping_add(n) }} }}"
        )
    };
    let main = "    let (n, a, b) = test(Sq { side: 3 });
    check(n == 50 && a.side == 1 && b.side == 5);
    check(named(&a) == 113);
    let r: Option<Sq> = read(\"abc\");
    match r { Some(s) => check(s.side == 3), None => abort() }
    let r: Option<Sq> = read(\"ab\");
    match r { Some(_) => abort(), None => {} }
    check(right(&b));
    check(around(b));
    let p = Plus { a: 100 };
    check(watch(&p) == 120);
    let t = Two { x: Plus { a: 1 }, y: Plus { a: 10 } };
    check(watch_it(&t) == 33 && watch(&t) == 32);";
    // through the trait, and through a Rust function that borrows it
    let show = "let _ = to.put(\"squ\"); feed(&mut to, \"are\")";
    let f = Fixture::new(SHAPES, &square("feed", show), main);
    f.succeeds(&["run"]);
    // its size isn't known here
    f.main(&square("size", "size<W>()"), main);
    f.fails(&["build"], "`size` is used with a type that Rust chose");
    f.main(&square("hold", "hold(&mut to, None)"), main);
    f.fails(&["build"], "`hold` is used with a type that Rust chose");
    let show = "let x: Option<W> = None; beside(&mut to, x)";
    f.main(&square("beside", show), main);
    f.fails(&["build"], "`beside` is used with a type that Rust chose");
    // an implementation may do what any Rust function may, and no more
    f.main(
        "use rust::helpers::{watch_it, Watch};
struct P { a: u32 }
impl Watch for P { fn seen(&self, n: u32) -> u32 needs(&rust::prelude::Rust, &mut Suspend) { n } }",
        "",
    );
    f.fails(&["check"], "seen");
}

/// A trait that Rust implements for every type is told for a generic type with
/// its parameters, as for the numbers of `typenum`.
#[test]
#[ignore = "needs rustc-dev"]
fn a_generic_type_has_a_trait_that_all_types_have() {
    let f = Fixture::new(
        "pub trait Digit { fn worth(&self) -> u32; }
         impl Digit for u8 { fn worth(&self) -> u32 { *self as u32 } }
         pub struct Next<D: Digit>(D);
         impl<D: Digit> Next<D> { pub fn new(d: D) -> Self { Next(d) } }
         impl<D: Digit> Digit for Next<D> { fn worth(&self) -> u32 { self.0.worth() * 10 + 1 } }
         pub fn worth<D: Digit>(d: &D) -> u32 { d.worth() }
         pub trait Same {}
         impl<T> Same for T {}
         pub fn same<T: Same + Digit>(d: &T) -> u32 { d.worth() }",
        "use rust::helpers::{same, worth, Next};",
        "    let a = Next::new(7u8);
    check(worth(&a) == 71);
    let b = Next::new(a);
    check(same(&b) == 711);",
    );
    f.succeeds(&["run"]);
}

/// A method may say its types through a trait that its own type has, with the
/// lifetimes of that type.
#[test]
#[ignore = "needs rustc-dev"]
fn types_named_through_a_trait_keep_their_lifetimes() {
    let f = Fixture::new(
        "pub trait Parts: Sized {
             type Item;
             fn next(&mut self) -> Option<Self::Item>;
             fn first(mut self) -> Option<Self::Item> { self.next() }
             fn least(mut self) -> Option<Self::Item> where Self::Item: Ord {
                 let mut least = self.next()?;
                 while let Some(x) = self.next() { least = least.min(x) }
                 Some(least)
             }
             fn flat(self) -> u32 where Self::Item: Iterator { 0 }
         }
         pub struct Words<'a> { text: &'a str }
         pub struct Page(String);
         impl Page {
             pub fn new(text: &str) -> Self { Page(text.into()) }
             pub fn words(&self) -> Words<'_> { Words { text: &self.0 } }
         }
         impl<'a> Parts for Words<'a> {
             type Item = &'a str;
             fn next(&mut self) -> Option<&'a str> {
                 let (a, b) = self.text.split_once(' ').unwrap_or((self.text, \"\"));
                 self.text = b;
                 (!a.is_empty()).then_some(a)
             }
         }",
        "use rust::helpers::{Page, Parts, Words};",
        "    let p = Page::new(\"two fifth nine\");
    let n = using p.lend() as h { match Words::first(Page::words(h)) { Some(w) => w.get().len(), None => 0 } };
    check(n == 3);
    let n = using p.lend() as h { match Words::least(Page::words(h)) { Some(w) => w.get().len(), None => 0 } };
    check(n == 5);
    let p = Page::new(\"\");
    let n = using p.lend() as h { match Words::least(Page::words(h)) { Some(w) => w.get().len(), None => 9 } };
    check(n == 9);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "c"]);
    // Rust has no `flat` there either, and the sixth is the trait itself
    let (_, said) = f.proverb(&["bridge", "status"]);
    assert!(said.contains("5 of 6 functions cross"), "{said}");
    let (_, said) = f.proverb(&["bridge", "show", "helpers"]);
    assert!(said.contains("str: Iterator`, which isn't true"), "{said}");
    // the word borrows the page
    f.main(
        "use rust::helpers::{Page, Parts, Words};",
        "    let p = Page::new(\"two\");
    let w = using p.lend() as h { Words::first(Page::words(h)) };
    drop(p);",
    );
    f.fails(&["check"], "P0");
}

/// The caller picks the type of a result or of a list, as in `collect`, if Rust
/// has the bounds, also those on the items.
#[test]
#[ignore = "needs rustc-dev"]
fn the_caller_picks_lists_and_results() {
    let uses =
        "use rust::helpers::{letters, names, lengths, sum_of, Bag, Chars, Gives, Numbers, Only};
use rust::std::string::String as Text;
use rust::std::vec::Vec as List;";
    let f = Fixture::new(
        "pub struct Name(String);
         impl From<String> for Name { fn from(x: String) -> Self { Name(x) } }
         pub struct Chars(Vec<char>);
         pub trait Gives: Sized {
             type Item;
             fn all(self) -> Vec<Self::Item>;
             fn collect<C: FromIterator<Self::Item>>(self) -> C { self.all().into_iter().collect() }
             fn total<S: std::iter::Sum<Self::Item>>(self) -> S { self.all().into_iter().sum() }
         }
         impl Gives for Chars { type Item = char; fn all(self) -> Vec<char> { self.0 } }
         pub struct Numbers(Vec<u32>);
         impl Gives for Numbers { type Item = u32; fn all(self) -> Vec<u32> { self.0 } }
         impl Chars { pub fn new(s: &str) -> Self { Chars(s.chars().collect()) } }
         impl Numbers { pub fn up_to(n: u32) -> Self { Numbers((0..=n).collect()) } }
         pub struct Bag(Vec<u32>);
         impl Bag { pub fn new() -> Self { Bag(vec![3, 4]) } }
         impl IntoIterator for Bag { type Item = u32; type IntoIter = std::vec::IntoIter<u32>; fn into_iter(self) -> Self::IntoIter { self.0.into_iter() } }
         pub trait Number {}
         impl Number for u32 {}
         pub struct Only<T>(Option<T>);
         impl<T> Only<T> { pub fn new(x: T) -> Self { Only(Some(x)) } }
         impl<T: Number> IntoIterator for Only<T> { type Item = T; type IntoIter = std::option::IntoIter<T>; fn into_iter(self) -> Self::IntoIter { self.0.into_iter() } }
         pub struct Twice<T>(Option<T>);
         impl<T> Twice<T> { pub fn new(x: T) -> Self { Twice(Some(x)) } }
         impl<T: Clone> IntoIterator for Twice<T> { type Item = (T, T); type IntoIter = std::option::IntoIter<(T, T)>; fn into_iter(self) -> Self::IntoIter { self.0.map(|x| (x.clone(), x)).into_iter() } }
         pub fn sum_of(all: impl IntoIterator<Item = u32>) -> u32 { all.into_iter().sum() }
         pub fn letters(all: impl IntoIterator<Item = char>) -> u32 { all.into_iter().map(|c| c as u32).sum() }
         pub fn names(all: impl IntoIterator<Item = impl Into<Name>>) -> usize { all.into_iter().map(|n| n.into().0.len()).sum() }
         pub fn lengths<I, T>(all: I) -> usize where I: IntoIterator<Item = T>, T: AsRef<[u8]> { all.into_iter().map(|n| n.as_ref().len()).sum() }",
        uses,
        "    let mut l = List<char>::new(); l.push('a'); l.push('b');
    check(letters(l) == 195);
    let n: u32 = Numbers::up_to(4).total();
    check(n == 10);
    let all: List<char> = Chars::new(\"abc\").collect();
    check(all.len() == 3);
    let all: Text = Chars::new(\"abcd\").collect();
    check(all.len() == 4);
    let mut w = List<Text>::new(); let mut x = Text::new(); x.push_str(\"four\"); w.push(x);
    check(names(w) == 4);
    let mut w = List<Text>::new(); let mut x = Text::new(); x.push_str(\"fives\"); w.push(x);
    check(lengths(w) == 5);
    check(sum_of(Bag::new()) == 7);
    check(sum_of(Only::new(8u32)) == 8);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "c"]);
    for (main, missing) in [
        (
            "let mut l = List<u32>::new(); l.push(1u32); check(letters(l) == 1);",
            "`Vec<u32>` does not satisfy `rust_IntoIterator_Item_char`",
        ),
        (
            "let mut l = List<char>::new(); l.push('a'); check(names(l) == 1);",
            "`Vec<char>` does not satisfy `rust_IntoIterator_Item_Into_Name`",
        ),
        (
            "let l: List<u32> = Chars::new(\"a\").collect(); check(l.len() == 1);",
            "`Vec<u32>` does not satisfy `rust_FromIterator_char`",
        ),
        (
            "check(letters(Bag::new()) == 7);",
            "`Bag` does not satisfy `rust_IntoIterator_Item_char`",
        ),
        (
            "check(letters(Only::new('a')) == 97);",
            "`Only<char>` does not satisfy `rust_IntoIterator_Item_char`",
        ),
        (
            "check(letters(rust::helpers::Twice::new('a')) == 97);",
            "`Twice<char>` does not satisfy `rust_IntoIterator_Item_char`",
        ),
    ] {
        f.main(uses, main);
        f.fails(&["check"], missing);
    }
}

/// A key is looked up by its own type and by text, if the crate asks for a trait
/// of its own that all types have that can be compared so, as indexmap does.
#[test]
#[ignore = "needs rustc-dev"]
fn a_key_is_looked_up_by_text() {
    let uses = "use rust::helpers::{Bag, Tin, twice};
use rust::std::string::String as Text;
struct P { a: u32 }";
    let f = Fixture::new(
        "use std::borrow::Borrow;
         pub trait Same<K: ?Sized> { fn same(&self, key: &K) -> bool; }
         impl<Q: ?Sized + Eq, K: ?Sized + Borrow<Q>> Same<K> for Q { fn same(&self, key: &K) -> bool { self == key.borrow() } }
         pub struct Bag<K>(Vec<K>);
         impl<K> Bag<K> {
             pub fn new() -> Self { Bag(vec![]) }
             pub fn add(&mut self, k: K) { self.0.push(k) }
             pub fn has<Q: ?Sized + std::hash::Hash + Same<K>>(&self, key: &Q) -> bool { self.0.iter().any(|k| key.same(k)) }
         }
         pub trait Plus<T> { fn plus(self, other: T) -> Self; }
         impl Plus<u32> for u32 { fn plus(self, other: u32) -> u32 { self + other } }
         pub fn twice<T: Copy + Plus<T>>(x: T) -> T { x.plus(x) }
         impl<K: Plus<K>> Bag<K> { pub fn sum(mut self, more: K) -> K { self.0.pop().unwrap().plus(more) } }
         pub struct Tin<T>(T);
         impl<T> Tin<T> { pub fn new(x: T) -> Self { Tin(x) } pub fn open(self) -> T { self.0 } }
         impl<T> Plus<T> for Tin<T> { fn plus(self, _: T) -> Self { self } }",
        uses,
        "    let mut b: Bag<Text> = Bag::new();
    let mut k = Text::new(); k.push_str(\"fig\"); b.add(k);
    let mut k = Text::new(); k.push_str(\"fig\");
    check(b.has(&k) && b.has_str(\"fig\") && !b.has_str(\"pear\"));
    let mut n: Bag<u32> = Bag::new(); n.add(4u32);
    let (four, five) = (4u32, 5u32);
    check(n.has(&four) && !n.has(&five));
    check(twice(4u32) == 8 && n.sum(5u32) == 9 && Tin::new(four).open() == 4);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "c"]);
    f.main(
        uses,
        "let b: Bag<u32> = Bag::new(); check(b.has_str(\"x\"));",
    );
    f.fails(&["check"], "has_str");
    f.main(
        uses,
        "let b: Bag<P> = Bag::new(); let p = P { a: 1 }; check(b.has(&p));",
    );
    f.fails(&["check"], "rust_Hash");
}

/// `R: Try<Output = T>` with a trait that only its crate can name, as rayon
/// has it. It is a `Result`, and the caller picks the error.
#[test]
#[ignore = "needs rustc-dev"]
fn the_caller_picks_the_error_of_a_result() {
    let uses = "use rust::helpers::{Row, Token, tokens};
struct Bad { at: u8 }";
    let f = Fixture::new(
        "mod private {
             pub trait Try { type Output; fn done(x: Self::Output) -> Self; fn failed(&self) -> bool; }
             impl<T, E> Try for Result<T, E> { type Output = T; fn done(x: T) -> Self { Ok(x) } fn failed(&self) -> bool { self.is_err() } }
             impl<T> Try for Option<T> { type Output = T; fn done(x: T) -> Self { Some(x) } fn failed(&self) -> bool { self.is_none() } }
         }
         use private::Try;
         use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
         static ALIVE: AtomicU32 = AtomicU32::new(0);
         pub fn tokens() -> u32 { ALIVE.load(SeqCst) }
         pub struct Token(u8);
         impl Token { pub fn new(n: u8) -> Self { ALIVE.fetch_add(1, SeqCst); Token(n) } pub fn n(&self) -> u8 { self.0 } }
         impl Drop for Token { fn drop(&mut self) { ALIVE.fetch_sub(1, SeqCst); } }
         pub struct Row(Vec<u8>);
         impl Row {
             pub fn new(n: u8) -> Self { Row((0..n).collect()) }
             pub fn each<OP: Fn(u8) -> R + Sync + Send, R: Try<Output = ()> + Send>(&self, op: OP) -> R {
                 for x in &self.0 { let r = op(*x); if r.failed() { return r; } }
                 R::done(())
             }
             pub fn last<T, R: Try<Output = T>, OP: Fn(u8) -> R>(&self, first: T, op: OP) -> R {
                 let mut last = R::done(first);
                 for x in &self.0 { last = op(*x); if last.failed() { break; } }
                 last
             }
         }",
        uses,
        "    let row = Row::new(5);
    let limit = 3u8;
    match row.each([limit] |x| -> Result<(), u32> { if x == limit { Err(40u32) } else { Ok(()) } }) {
        Ok(_) => abort(),
        Err(e) => check(e == 40),
    }
    match row.each([] |x| -> Result<(), u32> { Ok(()) }) { Ok(_) => {}, Err(_) => abort() }
    match row.each([limit] |x| -> Result<(), Bad> { if x == limit { Err(Bad { at: x }) } else { Ok(()) } }) {
        Ok(_) => abort(),
        Err(e) => check(e.at == 3),
    }
    match row.last(Token::new(9), [] |x| -> Result<Token, Bad> { Ok(Token::new(x)) }) {
        Ok(t) => check(t.n() == 4 && tokens() == 1),
        Err(_) => abort(),
    }
    check(tokens() == 0);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "c"]);
    f.main(
        uses,
        "let row = Row::new(5); let _ = row.each([] |x| -> Option<()> { None });",
    );
    f.fails(&["check"], "Result");
}

/// A closure that owns a Rust value drops it, whoever ends the closure
/// (`fn.closure.move.class`).
#[test]
#[ignore = "needs rustc-dev"]
fn a_closure_is_given_tuples() {
    let f = Fixture::new(
        "pub struct Day { pub year: u16, pub month: u8 }
         #[derive(Clone, Copy)]
         pub struct Date { pub year: u16, pub month: u8 }
         pub struct Stamp { pub date: Option<Date> }
         pub fn dated(s: Stamp) -> u32 { s.date.map_or(0, |d| d.year as u32) }
         pub fn each(text: &str, mut f: impl FnMut((usize, char)) -> u32) -> u32 { text.char_indices().map(|x| f(x)).sum() }
         pub fn count(text: &str, f: impl Fn(&(usize, char)) -> bool) -> u32 { text.char_indices().filter(|x| f(x)).count() as u32 }
         pub fn pairs<K, V, R>(k: K, v: V, f: impl FnOnce((K, V)) -> R) -> R { f((k, v)) }
         pub fn maybe<T, R>(x: T, f: impl FnOnce(Option<T>) -> R) -> R { f(Some(x)) }
         pub fn day(f: impl FnOnce(Day) -> u32) -> u32 { f(Day { year: 2027, month: 1 }) }",
        // Its `map` makes the bridge print every `map` that it knows. `Option` has one.
        "use rust::helpers::{Date, Stamp, count, dated, day, each, maybe, pairs};
struct Own {}
impl Own { fn map(&self) -> u32 { 1 } }",
        "    let n = each(\"abc\", |x: (usize, char)| -> u32 { let (at, c) = x; if c == 'b' { u32::truncate(at).wrapping_add(10) } else { 1 } });
    check(n == 13);
    check(count(\"abab\", |x| -> bool { x.1 == 'a' && x.0 > 0 }) == 1);
    check(pairs(7u8, 300u32, |x: (u8, u32)| -> u32 { let (k, v) = x; if k == 7 { v } else { 0 } }) == 300);
    check(maybe(4u32, |x: Option<u32>| -> u32 { match x { Some(n) => n, None => 0 } }) == 4);
    check(day(|d| -> u32 { if d.month == 1 { 2027 } else { 0 } }) == 2027);
    check(dated(Stamp { date: Some(Date { year: 1999, month: 2 }) }) == 1999);
    check(Own {}.map() == 1);",
    );
    for backend in ["cranelift", "llvm", "c"] {
        f.succeeds(&["run", "--backend", backend]);
    }
}

#[test]
#[ignore = "needs rustc-dev"]
fn open_type_parameters_get_usual_types() {
    let f = Fixture::new(
        "use std::collections::HashMap;
         use std::hash::{BuildHasher, Hash};
         pub struct Table<K, V, S = std::hash::RandomState>(HashMap<K, V, S>);
         impl<K: Hash + Eq, V> Table<K, V> { pub fn new() -> Self { Table(HashMap::new()) } }
         impl<K: Hash + Eq, V, S: BuildHasher> Table<K, V, S> {
             pub fn add(&mut self, k: K, v: V) { self.0.insert(k, v); }
             pub fn len(&self) -> usize { self.0.len() }
             pub fn append<S2: BuildHasher>(&mut self, other: &mut Table<K, V, S2>) { self.0.extend(other.0.drain()) }
         }
         pub trait Number: Copy { fn up(self) -> Self; }
         impl Number for u32 { fn up(self) -> Self { self + 1 } }
         impl Number for u64 { fn up(self) -> Self { self + 2 } }
         pub trait Span<T> { fn low(self) -> T; }
         impl<T: Number + PartialOrd> Span<T> for std::ops::Range<T> { fn low(self) -> T { self.start.up() } }
         impl<T: Number + PartialOrd> Span<T> for std::ops::RangeInclusive<T> { fn low(self) -> T { self.start().up() } }
         pub fn low<T: Number, R: Span<T>>(r: R) -> T { r.low() }
         pub struct Name(String);
         impl From<String> for Name { fn from(s: String) -> Self { Name(s) } }
         impl From<&str> for Name { fn from(s: &str) -> Self { Name(s.into()) } }
         pub fn both(a: impl Into<Name>, b: impl Into<Name>) -> u32 { (a.into().0.len() * 10 + b.into().0.len()) as u32 }
         pub struct Words(&'static str);
         impl Iterator for Words { type Item = &'static str; fn next(&mut self) -> Option<&'static str> { Some(self.0) } }
         pub trait Copies: Iterator { fn same<'a, T: 'a + Copy>(self) -> u32 where Self: Sized + Iterator<Item = &'a T>; }
         impl<I: Iterator> Copies for I { fn same<'a, T: 'a + Copy>(self) -> u32 where Self: Sized + Iterator<Item = &'a T> { 0 } }",
        "use rust::helpers::{Table, both, low, low_u64};",
        "    let (mut a, mut b) = (Table<u8, u32>::new(), Table<u8, u32>::new());
    a.add(1, 10); b.add(2, 20); b.add(3, 30);
    a.append(&mut b);
    check(a.len() == 3 && b.len() == 0);
    check(low(4u32..9) == 5);
    check(low_u64(4..9) == 6);
    check(both(\"ab\", \"c\") == 21);",
    );
    f.succeeds(&["run"]);
    f.main(
        "use rust::helpers::{Copies, Words};",
        "    Words::same(Words::next());",
    );
    let (_, said) = f.proverb(&["bridge", "show", "helpers"]);
    assert!(said.contains("next: `'static` in a value"), "{said}");
    assert!(said.contains("str: Sized`, which isn't true"), "{said}");
}

#[test]
#[ignore = "needs rustc-dev"]
fn text_is_kept_and_lent_twice() {
    // `T` is `&'k [u8]` or `&'k str` where the result keeps it
    let helpers = "pub trait Feed { fn poll(self: std::pin::Pin<&mut Self>) -> u32; }
         impl Feed for &[u8] { fn poll(self: std::pin::Pin<&mut Self>) -> u32 { self.iter().map(|b| *b as u32).sum() } }
         pub struct Both<A, B>(A, B);
         pub struct Head(u8);
         impl Head {
             pub fn new(n: u8) -> Self { Head(n) }
             pub fn then<R: Feed>(self, rest: R) -> Both<Head, R> { Both(self, rest) }
         }
         pub fn sum(x: Both<Head, &[u8]>) -> u32 { x.0.0 as u32 + std::pin::pin!(x.1).poll() }
         pub fn forever<R: Feed + 'static>(rest: R) -> Both<Head, R> { Both(Head(0), rest) }
         pub fn longest(text: &str, by: impl Fn(&&str) -> u32) -> u32 { text.lines().map(|l| by(&l)).max().unwrap_or(0) }";
    let f = Fixture::new(
        helpers,
        "use rust::helpers::{Head, longest, sum};",
        "    let bytes = [1u8, 2u8, 3u8];
    let s = &bytes[..];
    let n = using s.lend() as r { sum(Head::new(4).then(r)) };
    check(n == 10);
    check(longest(\"ab\\nabcd\\nc\", |l| -> u32 { u32::truncate(l.len()) }) == 4);",
    );
    f.succeeds(&["run"]);
    // The result can't outlive the bytes, and `'static` is not any lifetime.
    f.main(
        "use rust::helpers::{Head, sum};",
        "    let bytes = [1u8, 2u8, 3u8];
    let s = &bytes[..];
    let both = using s.lend() as r { Head::new(4).then(r) };
    check(sum(both) == 10);",
    );
    f.fails(&["check"], "P0234");
    let (_, said) = f.proverb(&["bridge", "show", "helpers::forever"]);
    assert!(said.contains("Closed + rust_Feed"), "{said}");
}

#[test]
#[ignore = "needs rustc-dev"]
fn a_generic_value_that_borrows_is_read() {
    // that `'a` outlives `'b` in `&'b Entry<'a, K, V>` is shown by the value
    let f = Fixture::new(
        "pub struct Table<K, V>(Vec<(K, V)>);
         pub struct Entry<'a, K, V> { of: &'a mut Table<K, V>, at: usize }
         impl<K, V> Table<K, V> {
             pub fn new() -> Self { Table(vec![]) }
             pub fn add(&mut self, k: K, v: V) { self.0.push((k, v)) }
             pub fn entry(&mut self, at: usize) -> Entry<'_, K, V> { Entry { of: self, at } }
         }
         impl<'a, K, V> Entry<'a, K, V> {
             pub fn key(&self) -> &K { &self.of.0[self.at].0 }
             pub fn get_mut(&mut self) -> &mut V { &mut self.of.0[self.at].1 }
         }",
        "use rust::helpers::{Entry, Table};",
        "    let mut t = Table<u8, u32>::new();
    t.add(3, 30); t.add(4, 40);
    let n = using t.lend_mut() as r {
        let mut e = Table::entry(r, 1);
        let k = using e.lend() as b { let k = Entry::key(b); k.* };
        using e.lend_mut() as b { let mut v = Entry::get_mut(b); v.* = (v.*).wrapping_add(2); };
        let v = using e.lend_mut() as b { let v = Entry::get_mut(b); v.* };
        if k == 4 { v } else { 0 }
    };
    check(n == 42);",
    );
    f.succeeds(&["run"]);
}

#[test]
#[ignore = "needs rustc-dev"]
fn a_closure_owns_a_rust_value() {
    let uses = "use rust::helpers::{Jobs, Token, alive, lose, once};
struct Busy { n: u32 }
impl Drop for Busy { type Needs = (); type NeedsMut = std::thread::Suspend; type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} }";
    let f = Fixture::new(
        "use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
         static ALIVE: AtomicU32 = AtomicU32::new(0);
         pub fn alive() -> u32 { ALIVE.load(SeqCst) }
         pub struct Token(u32);
         impl Token { pub fn new(n: u32) -> Self { ALIVE.fetch_add(1, SeqCst); Token(n) } pub fn n(&self) -> u32 { self.0 } }
         impl Drop for Token { fn drop(&mut self) { ALIVE.fetch_sub(1, SeqCst); } }
         pub struct Jobs(Vec<Box<dyn FnMut(u32) -> u32 + Send>>);
         impl Jobs {
             pub fn new() -> Self { Jobs(vec![]) }
             pub fn add(&mut self, f: impl FnMut(u32) -> u32 + Send + 'static) { self.0.push(Box::new(f)) }
             pub fn run(&mut self, x: u32) -> u32 { self.0.iter_mut().map(|f| f(x)).sum() }
         }
         pub fn once<T, R>(x: T, f: impl FnOnce(T) -> R) -> R { f(x) }
         pub fn lose<T>(x: T, f: impl FnOnce(T) -> T) -> T { drop(f); x }",
        uses,
        "    let (t, u) = (Token::new(5), Token::new(6));
    check(once(2u32, [t, u] |x: u32| -> u32 needs(&rust::prelude::Rust) { x.wrapping_add(t.n()).wrapping_add(u.n()) }) == 13);
    check(alive() == 0);
    let t = Token::new(6);
    check(lose(1u32, [t] |x: u32| -> u32 needs(&rust::prelude::Rust) { x.wrapping_add(t.n()) }) == 1);
    check(alive() == 0);
    let t = Token::new(8);
    let back = once(1u32, [t] |_x| -> Token { t });
    check(back.n() == 8 && alive() == 1);
    std::mem::drop(back);
    {
        let mut jobs = Jobs::new();
        let t = Token::new(7);
        let mut all = 0u32;
        jobs.add([t, mut all] |x: u32| -> u32 needs(&rust::prelude::Rust) { all = all.wrapping_add(x).wrapping_add(t.n()); all });
        check(jobs.run(1) == 8 && jobs.run(1) == 16 && alive() == 1);
    }
    check(alive() == 0);",
    );
    for backend in ["cranelift", "llvm", "c"] {
        f.succeeds(&["run", "--backend", backend]);
    }
    // Rust can't give what this `drop` asks for
    f.main(
        uses,
        "let b = Busy { n: 1 }; let mut j = Jobs::new(); j.add([b] |x: u32| -> u32 { x.wrapping_add(b.n) });",
    );
    f.fails(&["run"], "generic Rust code, which may lose it");
}

/// Traits of a crate with types of their own, as serde has them
/// (`rust.generic.picked`). Each value that Rust picks counts itself.
const WRITING: &str = "use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
static LEFT: AtomicU32 = AtomicU32::new(0);
pub fn left() -> u32 { LEFT.load(SeqCst) }
struct Live(Box<u64>);
impl Live { fn new(n: u64) -> Self { LEFT.fetch_add(1, SeqCst); Live(Box::new(n)) } }
impl Drop for Live { fn drop(&mut self) { LEFT.fetch_sub(1, SeqCst); } }
pub trait Write { fn write<S: Sink>(&self, s: S) -> Result<S::Ok, S::Error>; }
pub trait Sink: Sized {
    type Ok;
    type Error: std::error::Error;
    type Fields: Fields<Ok = Self::Ok, Error = Self::Error>;
    fn number(self, x: u64) -> Result<Self::Ok, Self::Error>;
    fn some<T: ?Sized + Write>(self, x: &T) -> Result<Self::Ok, Self::Error>;
    fn fields(self, name: &'static str, n: usize) -> Result<Self::Fields, Self::Error>;
    fn fresh() -> Self;
}
pub trait Fields {
    type Ok;
    type Error: std::error::Error;
    fn field<T: ?Sized + Write>(&mut self, name: &'static str, x: &T) -> Result<(), Self::Error>;
    fn end(self) -> Result<Self::Ok, Self::Error>;
}
impl Write for u32 { fn write<S: Sink>(&self, s: S) -> Result<S::Ok, S::Error> { s.number(*self as u64) } }
#[derive(Debug)] struct Full(String);
impl std::fmt::Display for Full { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.0) } }
impl std::error::Error for Full {}
struct Text<'a> { out: &'a mut String, most: u32 }
struct Parts<'a> { out: &'a mut String, most: u32, first: bool, _live: Live }
impl<'a> Sink for Text<'a> {
    type Ok = (); type Error = Full; type Fields = Parts<'a>;
    fn number(self, x: u64) -> Result<(), Full> {
        if x > self.most as u64 { return Err(Full(format!(\"{x} is too much\"))) }
        *self.out += &x.to_string(); Ok(())
    }
    fn some<T: ?Sized + Write>(self, x: &T) -> Result<(), Full> { x.write(self) }
    fn fields(self, name: &'static str, _: usize) -> Result<Parts<'a>, Full> {
        *self.out += name; *self.out += \"{\";
        Ok(Parts { out: self.out, most: self.most, first: true, _live: Live::new(0) })
    }
    fn fresh() -> Self { panic!() }
}
impl<'a> Fields for Parts<'a> {
    type Ok = (); type Error = Full;
    fn field<T: ?Sized + Write>(&mut self, name: &'static str, x: &T) -> Result<(), Full> {
        if !self.first { *self.out += \",\"; }
        self.first = false; *self.out += name; *self.out += \":\";
        x.write(Text { out: self.out, most: self.most })
    }
    fn end(self) -> Result<(), Full> { *self.out += \"}\"; Ok(()) }
}
struct Count(Live);
struct Counts(Live);
impl Sink for Count {
    type Ok = u64; type Error = Full; type Fields = Counts;
    fn number(self, _: u64) -> Result<u64, Full> { Ok(*self.0.0 + 1) }
    fn some<T: ?Sized + Write>(self, x: &T) -> Result<u64, Full> { x.write(self) }
    fn fields(self, _: &'static str, _: usize) -> Result<Counts, Full> { Ok(Counts(Live::new(*self.0.0))) }
    fn fresh() -> Self { Count(Live::new(0)) }
}
impl Fields for Counts {
    type Ok = u64; type Error = Full;
    fn field<T: ?Sized + Write>(&mut self, _: &'static str, x: &T) -> Result<(), Full> { *self.0.0 += x.write(Count::fresh())?; Ok(()) }
    fn end(self) -> Result<u64, Full> { Ok(*self.0.0) }
}
pub fn show<T: ?Sized + Write>(x: &T, most: u32) -> Result<String, String> {
    let mut out = String::new();
    x.write(Text { out: &mut out, most }).map_err(|e| e.0)?;
    Ok(out)
}
pub fn count<T: ?Sized + Write>(x: &T) -> u64 { x.write(Count::fresh()).unwrap() }
pub fn is(a: &String, b: &str) -> bool { if a != b { println!(\"{a}\"); } a == b }
pub trait Pot { fn put(&mut self, n: u32); fn n(&self) -> u32; fn twin(&self) -> Self; fn gone(self) -> u32; }
struct Small(Live);
struct Large([u32; 9], Live);
impl Pot for Small { fn put(&mut self, n: u32) { *self.0.0 += n as u64; } fn n(&self) -> u32 { *self.0.0 as u32 } fn twin(&self) -> Self { Small(Live::new(*self.0.0 + 10)) } fn gone(self) -> u32 { self.n() } }
impl Pot for Large { fn put(&mut self, n: u32) { self.0[8] += n; } fn n(&self) -> u32 { self.0[8] } fn twin(&self) -> Self { Large([self.0[8] + 10; 9], Live::new(0)) } fn gone(self) -> u32 { self.n() } }
pub trait Mix { fn mix<P: Pot>(&self, a: P, b: &mut P) -> P; }
fn mixed<P: Pot>(x: &impl Mix, a: P, mut b: P) -> u32 { let c = x.mix(a, &mut b); b.n() * 100 + c.n() }
pub trait Alone { fn alone<P: Pot>(&self, a: &mut P) -> u32; }
fn one<P: Pot>(x: &impl Alone, mut a: P) -> u32 { let n = x.alone(&mut a); a.n() * 100 + n }
pub fn alone(x: &impl Alone) -> u32 { one(x, Small(Live::new(1))) * 10000 + one(x, Large([2; 9], Live::new(0))) }
pub fn small(x: &impl Mix) -> u32 { mixed(x, Small(Live::new(1)), Small(Live::new(2))) }
pub fn large(x: &impl Mix) -> u32 { mixed(x, Large([1; 9], Live::new(0)), Large([2; 9], Live::new(0))) }";

#[test]
#[ignore = "needs rustc-dev"]
fn rust_picks_types_for_the_traits_of_the_program() {
    let any = "?Discard + ?Send + Drop<Needs = Rust, NeedsMut = (), Gives = ()>";
    let uses = |end: &str| {
        format!(
            "use rust::helpers::{{count, is, left, show}};
use rust::{{rust_Fields, rust_Sink, rust_Write, Rust, String}};
struct Point {{ x: u32, y: u32 }}
impl rust_Write for Point {{
    fn write<S: {any} + rust_Sink>(&self, s: S) -> Result<S::Ok, S::Error> needs(&Rust) {{
        let mut f = s.fields(\"Point\", 2)?;
        f.field(\"x\", &self.x)?;
        f.field(\"y\", &self.y)?;
        {end}
    }}
}}
struct Line {{ from: Point, to: Point }}
impl rust_Write for Line {{
    fn write<S: {any} + rust_Sink>(&self, s: S) -> Result<S::Ok, S::Error> needs(&Rust) {{
        let mut f = s.fields(\"Line\", 2)?;
        f.field(\"from\", &self.from)?;
        f.field(\"to\", &self.to)?;
        f.end()
    }}
}}
fn said(a: Result<String, String>, b: &str) -> bool needs(&Rust) {{
    match a {{ Ok(a) => is(&a, &b), Err(a) => is(&a, &b) }}
}}
fn go() -> u32 needs(&Rust) {{
    let p = Point {{ x: 3, y: 4 }};
    if !said(show(&p, 10), \"Point{{x:3,y:4}}\") {{ return 1; }}
    if !said(show(&p, 3), \"4 is too much\") {{ return 2; }}
    if count(&p) != 2 {{ return 3; }}
    let l = Line {{ from: p, to: Point {{ x: 5, y: 60 }} }};
    if !said(show(&l, 100), \"Line{{from:Point{{x:3,y:4}},to:Point{{x:5,y:60}}}}\") {{ return 4; }}
    if count(&l) != 4 {{ return 5; }}
    if !said(show(&l, 50), \"60 is too much\") {{ return 6; }}
    if left() != 0 {{ return 7; }}
    0
}}"
        )
    };
    let f = Fixture::new(WRITING, &uses("f.end()"), "    check(go() == 0);");
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--profile", "release"]);
    f.succeeds(&["run", "--backend", "c"]);
    // what Rust picked isn't known where the program runs
    f.main(&uses("S::fresh().number(1)"), "    check(go() == 0);");
    f.fails(&["build"], "`fresh` is used with a type that Rust chose");
    // and is none of the program's own
    f.main(&uses("Ok(())"), "");
    f.fails(&["check"], "S::Ok");
}

/// The program may put a value that it owns where it has `&mut` of one.
#[test]
#[ignore = "needs rustc-dev"]
fn values_that_rust_picked_change_places() {
    let any = "?Discard + ?Send + Drop<Needs = Rust, NeedsMut = (), Gives = ()>";
    let uses = format!(
        "use rust::helpers::{{alone, large, left, small}};
use rust::{{rust_Alone, rust_Mix, rust_Pot, Rust}};
use std::mem::swap;
struct Swap {{ by: u32 }}
impl rust_Mix for Swap {{
    fn mix<P: {any} + rust_Pot>(&self, a: P, b: &mut P) -> P needs(&Rust) {{
        let mut a = a;
        a.put(self.by);
        swap(&mut a, &mut b);
        b.put(1);
        a
    }}
}}
struct Over {{}}
impl rust_Mix for Over {{
    fn mix<P: {any} + rust_Pot>(&self, a: P, b: &mut P) -> P needs(&Rust) {{
        b.put(20);
        a
    }}
}}
impl rust_Alone for Over {{
    fn alone<P: ?Discard + ?Send + rust_Pot>(&self, a: &mut P) -> u32 needs(&Rust) {{
        let mut b = a.twin();
        swap(&mut a, &mut b);
        b.gone()
    }}
}}
fn go() -> u32 needs(&Rust) {{
    let s = Swap {{ by: 5 }};
    if small(&s) != 702 {{ return 1; }}
    if large(&s) != 702 {{ return 2; }}
    let o = Over {{}};
    if small(&o) != 2201 {{ return 3; }}
    if large(&o) != 2201 {{ return 4; }}
    if alone(&o) != 11011202 {{ return 5; }}
    if left() != 0 {{ return 6; }}
    0
}}"
    );
    let f = Fixture::new(WRITING, &uses, "    check(go() == 0);");
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--profile", "release"]);
    f.succeeds(&["run", "--backend", "c"]);
}

/// Closures that Rust keeps, gives to another thread, or has as a type of their
/// own (`rust.generic.kept`).
const JOBS: &str = "use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
static LEFT: AtomicU32 = AtomicU32::new(0);
pub struct Token(u32);
impl Token { pub fn new(n: u32) -> Self { LEFT.fetch_add(1, SeqCst); Token(n) } pub fn n(&self) -> u32 { self.0 } }
impl Drop for Token { fn drop(&mut self) { LEFT.fetch_sub(1, SeqCst); } }
pub fn left() -> u32 { LEFT.load(SeqCst) }
pub fn twice(f: impl Fn(u32) -> u32 + 'static) -> u32 { f(f(1)) }
pub fn there(f: impl FnOnce(u32) -> u32 + Send + 'static) -> u32 { std::thread::spawn(move || f(7)).join().unwrap() }
pub fn never(f: impl FnOnce(u32) -> u32 + 'static) { drop(f) }
fn any<F: FnOnce(u32) -> u32>(f: F) -> u32 { f(2) }
pub fn once<F: Fn(u32) -> u32 + 'static>(f: F) -> u32 { any(&f) + any(f) }
pub struct Kept<F> { f: F, calls: u32 }
impl<F: FnMut(&str) -> usize> Kept<F> {
    pub fn new(f: F) -> Self { Kept { f, calls: 0 } }
    pub fn tell(&mut self, t: &str) -> usize { self.calls += 1; (self.f)(t) }
    pub fn calls(&self) -> u32 { self.calls }
}
pub struct Jobs { all: Vec<Box<dyn FnMut(u32) -> u32 + Send>> }
impl Jobs {
    pub fn new() -> Self { Jobs { all: vec![] } }
    pub fn add(&mut self, f: impl FnMut(u32) -> u32 + Send + 'static) { self.all.push(Box::new(f)) }
    pub fn run(&mut self, x: u32) -> u32 { self.all.iter_mut().map(|f| f(x)).sum() }
}
pub fn apply<T, R>(x: T, f: impl FnOnce(T) -> R) -> R { f(x) }
pub fn maybe<T, R>(x: T, f: impl FnOnce(T) -> Option<R>) -> Option<R> { f(x) }
pub fn look<T>(x: &T, mut f: impl FnMut(&T) -> bool) -> bool { f(x) && f(x) }
pub fn change<T>(mut x: T, mut f: impl FnMut(&mut T)) -> T { f(&mut x); f(&mut x); x }
pub fn weigh<F: Fn(usize) -> X, X: Into<u64>>(f: F) -> u64 { f(1).into() + f(2).into() }
pub struct Seen<T: Clone>(pub T);
impl<T: Clone> Seen<T> { pub fn new(x: T) -> Self { Seen(x) } pub fn with<R>(&self, f: impl FnOnce(&Seen<T>) -> R) -> R { f(self) } }
pub trait Typed { type Value; fn value(&self) -> Self::Value; }
pub struct Number(u32);
impl Typed for Number { type Value = u32; fn value(&self) -> u32 { self.0 } }
impl Number { pub fn new() -> Self { Number(6) } pub fn map(&self, f: impl Fn(<Number as Typed>::Value) -> u32 + Send + 'static) -> u32 { f(self.value()) } }
pub trait Sink { fn put(&mut self, text: &str) -> usize; }
pub trait Shape { fn show<W: Sink>(&self, to: &mut W) -> usize; }
struct Count(usize);
impl Sink for Count { fn put(&mut self, text: &str) -> usize { self.0 += text.len(); self.0 } }
struct Forward<F>([u64; 4], F);
impl<F: FnMut(&str) -> usize> Sink for Forward<F> { fn put(&mut self, text: &str) -> usize { (self.1)(text) + self.0[3] as usize } }
pub fn count<S: Shape>(s: &S) -> usize { s.show(&mut Count(5)) }
pub fn forward<S: Shape>(s: &S, f: impl FnMut(&str) -> usize) -> usize { s.show(&mut Forward([1, 2, 3, 1000], f)) }
pub fn back<T>(f: impl Fn(&T) -> &T) -> u32 { 0 }";

#[test]
#[ignore = "needs rustc-dev"]
fn rust_keeps_closures_of_the_program() {
    let f = Fixture::new(
        JOBS,
        "use rust::helpers::{apply, change, count, forward, left, look, maybe, never, once, there, twice, weigh, Jobs, Kept, Number, Seen, Shape, Sink, Token};
use rust::{rust_FnMut_u32_u32, rust_FnOnce_T0_T1, rust_FnOnce_u32_u32};
struct Point { x: u32, t: Token }
impl Drop for Point { type Needs = rust::prelude::Rust; type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _t = self.t; } }
impl rust_FnMut_u32_u32 for Point {
    fn call(&mut self, x: u32) -> u32 needs(&rust::prelude::Rust) { self.x = self.x.wrapping_add(x); self.x.wrapping_add(self.t.n()) }
}
struct Once { t: Token }
impl Drop for Once { type Needs = rust::prelude::Rust; type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _t = self.t; } }
impl rust_FnOnce_u32_u32 for Once { fn call(self, x: u32) -> u32 needs(&rust::prelude::Rust) { self.t.n().wrapping_add(x) } }
struct Both { n: u32 }
impl rust_FnOnce_T0_T1<u32> for Both { type Output = u32; fn call(self, x: u32) -> u32 needs(&rust::prelude::Rust) { x.wrapping_add(self.n) } }
impl rust_FnOnce_T0_T1<u64> for Both { type Output = bool; fn call(self, x: u64) -> bool needs(&rust::prelude::Rust) { x == 9 } }
struct Inner { a: u32 }
impl Shape for Inner { fn show<W: Sink + ?Discard + ?Send>(&self, to: &mut W) -> usize needs(&rust::prelude::Rust) { to.put(\"abc\") } }
struct Outer { a: u32 }
impl Shape for Outer {
    // a sink of another type is used while this one is
    fn show<W: Sink + ?Discard + ?Send>(&self, to: &mut W) -> usize needs(&rust::prelude::Rust) {
        let a = to.put(\"abc\");
        let s = Inner { a: 1 };
        let b = forward(&s, [] |t| -> usize { t.len() });
        if a != 8 || b != 1003 { return 0; }
        to.put(\"d\")
    }
}
fn all() -> u32 needs(&rust::prelude::Rust) {
    let k = 3u32;
    if twice([k] |x: u32| -> u32 { x.wrapping_mul(k) }) != 9 { return 1; }
    if there([k] |x: u32| -> u32 { x.wrapping_mul(k) }) != 21 { return 2; }
    if once([k] |x: u32| -> u32 { x.wrapping_mul(k) }) != 12 { return 3; }
    let n = 0usize;
    let mut kept = Kept::new([mut n] |t| -> usize { n = n.wrapping_add(t.len()); n });
    if kept.tell(\"hello\") != 5 { return 4; }
    if kept.tell(\"you\") != 8 { return 5; }
    if kept.calls() != 2 { return 6; }
    // each of these has a value of its own, which is dropped with it
    let mut jobs = Jobs::new();
    jobs.add(Point { x: 0, t: Token::new(4) });
    let m = 10u32;
    jobs.add([mut m] |x: u32| -> u32 { m = m.wrapping_add(x); m });
    if jobs.run(1) != 16 { return 7; }
    if jobs.run(1) != 18 { return 8; }
    never(Once { t: Token::new(5) });
    if left() != 1 { return 9; }
    if there(Once { t: Token::new(6) }) != 13 { return 10; }
    if left() != 1 { return 11; }
    // the closure decides what these return
    let p = apply(8u32, [] |x| { Point { x: x, t: Token::new(x) } });
    if apply(p, [k] |p: Point| -> u32 { p.x.wrapping_add(k) }) != 11 { return 12; }
    if left() != 1 { return 13; }
    match maybe(5u64, [] |x| { Some(Point { x: 5, t: Token::new(5) }) }) {
        Some(p) => { if !look(&p, [] |p| -> bool { p.x == 5 }) { return 14; } }
        None => { return 15; }
    }
    let p = Point { x: 1, t: Token::new(1) };
    if change(p, [] |p| { p.x = p.x.wrapping_add(4); }).x != 9 { return 16; }
    if left() != 1 { return 17; }
    if Seen::new(7u32).with([] |x| -> u64 { 9 }) != 9 { return 18; }
    if weigh([] |i| { u32::truncate(i) }) != 3 { return 19; }
    if apply(1u32, Both { n: 3 }) != 4 || !apply(9u64, Both { n: 3 }) { return 20; }
    let s = Outer { a: 1 };
    if count(&s) != 9 { return 21; }
    if Number::new().map([k] |x| -> u32 { x.wrapping_mul(k) }) != 18 { return 22; }
    0
}",
        "    check(all() == 0);
    check(left() == 0);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "llvm"]);
    f.succeeds(&["run", "--backend", "c"]);

    let refused = |names: &str, body: &str, why: &str| {
        let text = format!(
            "use rust::helpers::{{{names}}};\nfn go() needs(&rust::prelude::Rust) {{ {body} }}"
        );
        f.main(&text, "");
        f.fails(&["check"], why);
    };
    // what Rust keeps may not borrow
    refused(
        "never",
        "let k = 3u32; never([&k] |x: u32| -> u32 { x.wrapping_mul(k) });",
        "cannot keep a closure with a borrowed capture",
    );
    refused(
        "never",
        "let k = 3u32; using<a> k.lend() as h { never([h] |x: u32| -> u32 { x }); }",
        "Closed",
    );
    // a closure that asks for more than Rust has
    refused(
        "twice",
        "let _ = twice([] |x: u32| -> u32 needs(&mut Suspend) { x });",
        "Suspend",
    );
    refused("back", "", "a closure that returns");
}

/// A slice crosses as the place of its first element and its length, whoever's
/// type its elements have (`rust.generic.bytes`).
const SLICES: &str = "pub fn count<T>(all: &[T]) -> usize { all.len() }
pub fn which<T: PartialEq>(all: &[T], x: &T) -> Option<usize> { all.iter().position(|y| y == x) }
pub fn swap<T>(all: &mut [T]) { all.reverse() }
pub fn first<T>(all: &[T]) -> Option<&T> { all.first() }
pub fn tail<T>(all: &[T]) -> &[T] { &all[1..] }
pub struct Bag<T>(Vec<T>);
impl<T> Bag<T> { pub fn new() -> Self { Bag(vec![]) } pub fn add(&mut self, x: T) { self.0.push(x) } pub fn all(&self) -> &[T] { &self.0 } pub fn all_mut(&mut self) -> &mut [T] { &mut self.0 } }
pub fn many<T>(x: T, y: T, f: impl Fn(&[T]) -> u32) -> u32 { f(&[x, y]) }
pub fn change<T>(x: T, y: T, mut f: impl FnMut(&mut [T])) -> T { let mut a = [x, y]; f(&mut a); let [x, _] = a; x }
pub fn none<T>(x: &T, f: impl Fn(&[T]) -> u32) -> u32 { f(&[]) }
pub fn sums(all: &[f64]) -> u32 { all.iter().sum::<f64>() as u32 }
pub fn flags(all: &[bool]) -> bool { all.iter().all(|x| *x) }
pub struct Word(String);
impl Word { pub fn new(t: &str) -> Self { Word(t.into()) } pub fn len(&self) -> usize { self.0.len() } }
pub struct Book(Vec<Word>);
impl Book { pub fn new() -> Self { Book(vec![Word::new(\"abc\"), Word::new(\"de\")]) } pub fn words(&self) -> &[Word] { &self.0 } pub fn each(&self, f: impl Fn(&[Word]) -> usize) -> usize { f(&self.0) } }
pub fn lens(all: &[Word]) -> usize { all.iter().map(|x| x.len()).sum() }
pub enum Color { Red, Blue(u32) }
pub fn colors(all: &[Color]) -> usize { all.len() }";

#[test]
#[ignore = "needs rustc-dev"]
fn slices_of_any_type_cross() {
    let f = Fixture::new(
        SLICES,
        "use rust::helpers::{flags, lens, sums, Book, change, count, first, many, none, swap, tail, Bag};
struct Point { x: u32, y: u8 }
fn sum(all: &[Point]) -> u32 { let mut n = 0u32; for i in 0..all.len() { n = n.wrapping_mul(10).wrapping_add(all[i].x); } n }
fn go() -> u32 needs(&rust::prelude::Rust) {
    let mut a = [Point { x: 1, y: 1 }, Point { x: 2, y: 1 }, Point { x: 3, y: 1 }];
    if count(&a[..]) != 3 { return 1; }
    if count(&a[1..2]) != 1 { return 2; }
    if count(&a[1..1]) != 0 { return 3; }
    swap(&mut a[..]);
    if sum(&a[..]) != 321 { return 4; }
    swap(&mut a[1..]);
    if sum(&a[..]) != 312 { return 5; }
    let mut b = Bag::new();
    b.add(Point { x: 4, y: 1 });
    b.add(Point { x: 5, y: 1 });
    let r = using<_k> b.lend() as h { let s = Bag::all(h); sum(&s.deref()) };
    if r != 45 { return 6; }
    let r = using<_k> b.lend() as h { let s = tail(Bag::all(h)); sum(&s.deref()) };
    if r != 5 { return 7; }
    let r = using<_k> b.lend() as h { match first(Bag::all(h)) { Some(p) => p.deref().x, None => 0u32 } };
    if r != 4 { return 8; }
    using<_k> b.lend_mut() as h { let mut s = Bag::all_mut(h); swap(&mut s.deref_mut()); }
    let r = using<_k> b.lend() as h { let s = Bag::all(h); sum(&s.deref()) };
    if r != 54 { return 9; }
    if many(Point { x: 7, y: 1 }, Point { x: 8, y: 1 }, [] |all| { sum(&all) }) != 78 { return 10; }
    let p = change(Point { x: 7, y: 1 }, Point { x: 8, y: 1 }, [] |all| { if all.len() == 2 { all[0].x = 6; } });
    if p.x != 6 { return 11; }
    if none(&p, [] |all| { u32::truncate(all.len()) }) != 0 { return 12; }
    let f = [1.5f64, 2.0];
    if sums(&f[..]) != 3 { return 14; }
    let f = [true, false];
    if flags(&f[..]) || !flags(&f[..1]) { return 15; }
    let b = Book::new();
    let r = using<_k> b.lend() as h { let s = Book::words(h); let t = &s.deref(); if t.len() != 2 { 0usize } else { t[0].len().wrapping_mul(10).wrapping_add(t[1].len()).wrapping_add(lens(&t[..]).wrapping_mul(100)) } };
    if r != 532 { return 16; }
    if b.each([] |all| { all.len() }) != 2 { return 17; }
    0
}",
        "    check(go() == 0);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "llvm"]);
    f.succeeds(&["run", "--backend", "c"]);
    // an enum has other bytes in each language
    f.main("use rust::helpers::colors;", "");
    f.fails(&["check"], "the type `&[");
}

/// What Rust keeps for as long as the program runs is a `Static` in Proverb, as
/// a literal is.
const FOREVER: &str = "pub struct Names { all: Vec<&'static str> }
impl Names {
    pub fn new() -> Self { Names { all: vec![] } }
    pub fn add(&mut self, name: &'static str) { self.all.push(name) }
    pub fn total(&self) -> usize { self.all.iter().map(|x| x.len()).sum() }
    pub fn first(&self) -> &'static str { self.all[0] }
}
pub fn bytes(all: &'static [u8]) -> u32 { all.iter().map(|x| *x as u32).sum() }
pub fn keep<T>(x: T, name: &'static str) -> (T, usize) { (x, name.len()) }
pub fn number(all: &'static u32) -> u32 { *all }";

#[test]
#[ignore = "needs rustc-dev"]
fn rust_keeps_text_that_lives_forever() {
    let f = Fixture::new(
        FOREVER,
        "use rust::helpers::{bytes, keep, Names};
struct Point { x: u32 }
fn go() -> u32 needs(&rust::prelude::Rust) {
    let mut n = Names::new();
    n.add(\"one\");
    n.add(\"three\");
    if n.total() != 8 { return 1; }
    if n.first().len() != 3 { return 2; }
    if bytes(b\"ab\") != 195 { return 3; }
    let (p, l) = keep(Point { x: 4 }, \"four\");
    if p.x != 4 || l != 4 { return 4; }
    0
}",
        "    check(go() == 0);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "c"]);
    // text that the program may let go
    f.main(
        "use rust::helpers::Names;\nfn add(n: &mut Names, name: &str) needs(&rust::prelude::Rust) { n.add(name) }",
        "",
    );
    f.fails(&["check"], "Static<str>");
    f.main("use rust::helpers::number;", "");
    f.fails(&["check"], "a parameter that is borrowed for `'static`");
}

/// A type whose parameter has a default has one implementation, and one with a
/// bound on what borrows is left out.
#[test]
#[ignore = "needs rustc-dev"]
fn bounds_of_types_are_declared_once() {
    let rust = "pub trait Tone { fn tone(&self) -> u32; }
         pub struct Plain;
         pub struct Trouble<F = Plain> { n: u32, of: std::marker::PhantomData<F> }
         impl Trouble {
             pub fn new(n: u32) -> Self { Trouble { n, of: std::marker::PhantomData } }
             pub fn other<F>(&self, x: Trouble<F>) -> Trouble<F> { x }
         }
         impl<F> Tone for Trouble<F> { fn tone(&self) -> u32 { self.n } }
         pub fn sing<T: Tone>(x: &T) -> u32 { x.tone() }
         pub struct Text(String);
         pub struct Part<'a>(&'a str);
         impl Tone for Part<'_> { fn tone(&self) -> u32 { self.0.len() as u32 } }
         pub struct Choir<T: Tone>(T);
         impl Text {
             pub fn new() -> Self { Text(String::new()) }
             pub fn len(&self) -> usize { self.0.len() }
             pub fn choir(&self) -> Choir<Part<'_>> { Choir(Part(&self.0)) }
         }";
    // the bridge reads the methods whose names the program calls
    let uses = "use rust::helpers::{sing, Choir, Text, Trouble};
fn none(_x: Option<Choir<Trouble>>) needs(&rust::prelude::Rust) {}
struct Me { n: u32 }
impl Me {
    fn other(&self) -> u32 { self.n }
    fn choir(&self) -> u32 { self.n }
}";
    let f = Fixture::new(
        rust,
        uses,
        "    let x: Trouble = Trouble::new(4);
    check(sing(&x) == 4);
    let t = Text::new();
    check(t.len() == 0);
    none(None);
    let me = Me { n: 2 };
    check(me.other() == 2 && me.choir() == 2);",
    );
    f.succeeds(&["run"]);
    f.main(uses, "    let t = Text::new();\n    let _ = t.choir();");
    f.fails(&["check"], "choir");
}

/// The bridge turns on a feature of Tokio for its runtime. A type that is larger
/// with it has that size in the program too.
#[test]
#[ignore = "needs rustc-dev"]
fn sizes_are_those_with_the_runtime_of_tokio() {
    let f = Fixture::new("", "", "");
    f.write(
        "Proverb.toml",
        "[package]\nname = \"app\"\n\n[dependencies.rust]\ntokio = { path = \"tokio\" }\n",
    );
    f.write(
        "tokio/Cargo.toml",
        "[package]\nname = \"tokio\"\nversion = \"1.0.0\"\nedition = \"2024\"\n\n[features]\nrt-multi-thread = []\n",
    );
    f.write(
        "tokio/src/lib.rs",
        "pub struct Socket { n: u32, #[cfg(feature = \"rt-multi-thread\")] more: [u64; 4] }
         impl Socket {
             pub fn new(n: u32) -> Self { Socket { n, #[cfg(feature = \"rt-multi-thread\")] more: [7; 4] } }
             pub fn take(self) -> Take<Socket> { Take { of: self } }
         }
         pub struct Take<T> { of: T }
         impl<T> Take<T> { pub fn give(self) -> T { self.of } }
         pub fn sum(x: &Socket) -> u64 {
             #[cfg(feature = \"rt-multi-thread\")]
             return x.more.iter().sum::<u64>() + u64::from(x.n);
             #[cfg(not(feature = \"rt-multi-thread\"))]
             return u64::from(x.n);
         }
         pub mod runtime {
             pub struct EnterGuard<'a>(std::marker::PhantomData<&'a ()>);
             pub struct Handle;
             impl Handle { pub fn try_current() -> Result<Handle, ()> { Err(()) } }
             pub struct Runtime;
             impl Runtime { pub fn enter(&self) -> EnterGuard<'_> { EnterGuard(std::marker::PhantomData) } }
             pub struct Builder;
             impl Builder {
                 #[cfg(feature = \"rt-multi-thread\")]
                 pub fn new_multi_thread() -> Builder { Builder }
                 pub fn enable_all(&mut self) -> &mut Builder { self }
                 pub fn build(&mut self) -> Result<Runtime, String> { Ok(Runtime) }
             }
         }",
    );
    f.main(
        "use rust::tokio::{sum, Socket, Take};",
        "    let one = Socket::new(2);
    check(sum(&one) == 30);
    let held: Take<Socket> = one.take();
    let back = held.give();
    check(sum(&back) == 30);",
    );
    f.succeeds(&["run"]);
}

/// Rust reads a key when it likes, and a borrow in it may have ended.
#[test]
#[ignore = "needs rustc-dev"]
fn what_borrows_has_no_bounds_by_rust_traits() {
    let f = Fixture::new(
        "#[derive(PartialEq)]
         pub struct Part<'a>(&'a str);
         pub struct Text(String);
         impl Text { pub fn part(&self) -> Part<'_> { Part(&self.0) } }
         pub struct Keep<T> { x: T }
         impl<T: PartialEq> Keep<T> { pub fn same(&self) -> bool { self.x == self.x } }",
        "use rust::helpers::Keep;
fn later(x: &Keep<u32>) -> bool needs(&rust::prelude::Rust) { x.same() }",
        "",
    );
    f.succeeds(&["check"]);
    f.main(
        "use rust::helpers::{Keep, Part};
use std::lifetime::Lifetime;
fn later<k: Lifetime>(x: &Keep<Part<k>>) -> bool needs(&rust::prelude::Rust) { x.same() }",
        "",
    );
    f.fails(&["check"], "does not satisfy `rust_PartialEq`");
}

#[test]
#[ignore = "needs rustc-dev"]
fn generic_rust_refuses_what_it_may_not_have() {
    let f = Fixture::new(
        "pub fn keep<T>(x: T) { std::mem::forget(x) }
         pub fn send<T: Send + 'static>(x: T) -> T { std::thread::spawn(move || x).join().unwrap() }
         pub fn twice<T: Copy>(x: T) -> (T, T) { (x, x) }",
        "use rust::helpers::{keep, send, twice};
struct P { a: u32 }
#[derive(Copy)]
struct C { a: u32 }",
        "    keep(P { a: 1 });
    check(send(P { a: 2 }).a == 2);
    let (a, b) = twice(C { a: 3 });
    check(a.a == 3 && b.a == 3);",
    );
    f.succeeds(&["run"]);
    let linear = "use rust::helpers::keep;\n#[derive(!Discard)]\nstruct L { a: u32 }";
    f.main(linear, "    keep(L { a: 1 });");
    f.fails(&["build"], "generic Rust code, which may lose it");
    f.main(
        "use rust::helpers::send;\nstruct S { a: u32, stays: std::marker::OneThread }",
        "    let _ = send(S { a: 1, stays: std::marker::OneThread {} });",
    );
    f.fails(&["check"], "`S` does not satisfy `Send`");
    f.main(
        "use rust::helpers::twice;\nstruct P { a: u32 }",
        "    let _ = twice(P { a: 1 });",
    );
    f.fails(&["check"], "`P` does not satisfy `Copy`");
}

/// Iterators as rayon has them: each method gives a type around the last one, and
/// says what it asks by the `Item` of that one.
const ROWS: &str = "pub trait Row: Sized {
    type Item;
    fn step(&mut self) -> Option<Self::Item>;
    fn map<F: Fn(Self::Item) -> R, R>(self, f: F) -> Map<Self, F> { Map { of: self, f } }
    fn filter<F: Fn(&Self::Item) -> bool>(self, f: F) -> Filter<Self, F> { Filter { of: self, f } }
    fn chain<C: IntoRow<Item = Self::Item>>(self, other: C) -> Chain<Self, C::Row> {
        Chain { a: self, b: other.into_row() }
    }
    fn zip<Z: IntoRow>(self, other: Z) -> Zip<Self, Z::Row> { Zip { a: self, b: other.into_row() } }
    fn skip(self) -> Skip<Self> { Skip { of: self } }
    fn total<S: Total<Self::Item>>(self) -> S { S::total(self) }
    fn count(mut self) -> usize { let mut n = 0; while self.step().is_some() { n += 1; } n }
}
pub trait IntoRow { type Row: Row<Item = Self::Item>; type Item; fn into_row(self) -> Self::Row; }
impl<R: Row> IntoRow for R { type Row = R; type Item = R::Item; fn into_row(self) -> R { self } }
pub trait Total<A = Self>: Sized { fn total<R: Row<Item = A>>(row: R) -> Self; }
impl Total<u32> for u32 {
    fn total<R: Row<Item = u32>>(mut row: R) -> u32 { let mut n = 0; while let Some(x) = row.step() { n += x; } n }
}
pub struct Few<T> { all: Vec<T> }
impl<T> Few<T> {
    pub fn two(a: T, b: T) -> Self { Few { all: vec![b, a] } }
}
impl<T> Row for Few<T> { type Item = T; fn step(&mut self) -> Option<T> { self.all.pop() } }
pub struct Map<I, F> { of: I, f: F }
impl<I: Row, F: Fn(I::Item) -> R, R> Row for Map<I, F> {
    type Item = R;
    fn step(&mut self) -> Option<R> { self.of.step().map(&self.f) }
}
pub struct Filter<I, F> { of: I, f: F }
impl<I: Row, F: Fn(&I::Item) -> bool> Row for Filter<I, F> {
    type Item = I::Item;
    fn step(&mut self) -> Option<I::Item> { loop { let x = self.of.step()?; if (self.f)(&x) { return Some(x) } } }
}
pub struct Skip<I> { of: I }
impl<I: Row> Row for Skip<I> {
    type Item = I::Item;
    fn step(&mut self) -> Option<I::Item> { self.of.step()?; self.of.step() }
}
pub struct Chain<A, B> { a: A, b: B }
impl<A: Row, B: Row<Item = A::Item>> Row for Chain<A, B> {
    type Item = A::Item;
    fn step(&mut self) -> Option<A::Item> { self.a.step().or_else(|| self.b.step()) }
}
pub struct Zip<A, B> { a: A, b: B }
impl<A: Row, B: Row> Row for Zip<A, B> {
    type Item = (A::Item, B::Item);
    fn step(&mut self) -> Option<(A::Item, B::Item)> { Some((self.a.step()?, self.b.step()?)) }
}";

#[test]
#[ignore = "needs rustc-dev"]
fn chains_of_iterators_cross() {
    let uses = "use rust::helpers::{Few, Row};\nstruct Point { x: u32, y: u32 }";
    let f = Fixture::new(
        ROWS,
        uses,
        "    let n: u32 = Few::two(3u32, 4u32).map([] |x: u32| -> u32 { x.wrapping_mul(2) }).total();
    check(n == 14);
    let n: u32 = Few::two(3u32, 4u32).map([] |x: u32| -> Point { Point { x: x, y: 1 } })
        .map([] |p: Point| -> u32 { p.x.wrapping_mul(10).wrapping_add(p.y) }).total();
    check(n == 72);
    let n: u32 = Few::two(3u32, 4u32).filter([] |x| -> bool { *x > 3 }).total();
    check(n == 4);
    let n: u32 = Few::two(3u32, 4u32).chain(Few::two(5u32, 6u32)).total();
    check(n == 18);
    let n: u32 = Few::two(3u32, 4u32).skip().map([] |x: u32| -> u32 { x }).total();
    check(n == 4);
    check(Few::two(3u32, 4u32).zip(Few::two(5u32, 6u32)).count() == 2);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "c"]);
    // nothing adds up `Point`s
    f.main(
        uses,
        "    let _n: u32 = Few::two(Point { x: 1, y: 2 }, Point { x: 3, y: 4 }).total();",
    );
    f.fails(&["check"], "does not satisfy `rust_Total_of");
    f.main(
        uses,
        "    let _n: u32 = Few::two(3u32, 4u32).map([] |p: Point| -> u32 { p.x }).total();",
    );
    f.fails(&["check"], "Point");
}

/// A `for` loop, methods of a trait on a generic type, and the usual ways to make a
/// value from a literal.
const USUAL: &str = "use std::io::Write;
pub struct Down { n: u32 }
impl Down { pub fn from_top(n: u32) -> Self { Down { n } } }
impl Iterator for Down {
    type Item = u32;
    fn next(&mut self) -> Option<u32> { self.n = self.n.checked_sub(1)?; Some(self.n + 1) }
}
pub struct Packer<W: Write> { to: W, n: usize }
impl<W: Write> Packer<W> {
    pub fn new(to: W) -> Self { Packer { to, n: 0 } }
    pub fn finish(self) -> (W, usize) { (self.to, self.n) }
}
impl<W: Write> Write for Packer<W> {
    fn write(&mut self, all: &[u8]) -> std::io::Result<usize> { self.n += 1; self.to.write(all) }
    fn flush(&mut self) -> std::io::Result<()> { self.to.flush() }
}
pub struct Word(&'static str);
impl From<&'static str> for Word { fn from(x: &'static str) -> Self { Word(x) } }
pub struct Tool { name: Word }
impl Tool {
    pub fn new(name: impl Into<Word>) -> Self { Tool { name: name.into() } }
    pub fn len(&self, default: &str) -> usize { default.len() + self.name.0.len() }
}
pub struct Big(u128);
impl From<u32> for Big { fn from(x: u32) -> Self { Big(x as u128 * 100) } }
impl From<u64> for Big { fn from(x: u64) -> Self { Big(x as u128) } }
impl Big { pub fn small(&self) -> u32 { self.0 as u32 } }
pub struct Pair<T> { a: T }
impl<T> Pair<T> {
    pub fn new(a: T) -> Self { Pair { a } }
}
pub trait Other<T> { fn swap<U>(self, by: U) -> (T, U); }
pub trait Same { fn with<T>(self, x: T) -> (Self, T) where Self: Sized; }
impl<T> Same for Pair<T> { fn with<U>(self, x: U) -> (Self, U) { (self, x) } }
impl<T> Pair<T> { pub fn give(self) -> T { self.a } }";

#[test]
#[ignore = "needs rustc-dev"]
fn usual_first_examples_cross() {
    let f = Fixture::new(
        USUAL,
        "use rust::helpers::{Big, Down, Packer, Pair, Same, Tool};
use rust::std::io::Write;
use rust::std::vec::Vec;
struct Point { x: u32 }",
        "    let mut all = 0u32;
    for n in Down::from_top(3) { all = all.wrapping_mul(10).wrapping_add(n); }
    check(all == 321);
    let mut p = Packer::new(Vec<u8>::new());
    let bytes = [7u8; 5];
    match p.write_all(&bytes[..]) { Ok(_) => {} Err(_) => abort() }
    let (to, n) = p.finish();
    check(to.len() == 5 && n == 1);
    check(Tool::new(\"greet\").len(\"x\") == 6);
    check(Big::from(3u32).small() == 300);
    check(Big::from(3u64).small() == 3);
    let (pair, x) = Pair::new(Point { x: 4 }).with(5u32);
    check(pair.give().x == 4 && x == 5);",
    );
    f.succeeds(&["run"]);
    f.succeeds(&["run", "--backend", "c"]);
    f.main(
        "use rust::helpers::Packer;\nstruct Point { x: u32 }",
        "    let _ = Packer::new(Point { x: 4 });",
    );
    f.fails(&["check"], "does not satisfy `rust_Write`");
}

/// The crate `typenum` has numbers as types, and a bound may compare two of them.
#[test]
#[ignore = "needs rustc-dev"]
fn arithmetic_in_types_is_said_of_the_types_that_need_it() {
    let f = Fixture::new("", "", "");
    f.write(
        "Proverb.toml",
        "[package]\nname = \"app\"\n\n[dependencies.rust]\ntypenum = { path = \"typenum\" }\n",
    );
    f.rust(
        "typenum",
        "#[derive(Clone, Copy)] pub struct End;
         #[derive(Clone, Copy)] pub struct One;
         #[derive(Clone, Copy)] pub struct Zero;
         #[derive(Clone, Copy)] pub struct Digit<U, B>(std::marker::PhantomData<(U, B)>);
         pub type Two = Digit<Digit<End, One>, Zero>;
         pub type Four = Digit<Two, Zero>;
         pub type Eight = Digit<Four, Zero>;
         pub type Sixteen = Digit<Eight, Zero>;
         pub trait Number: Copy { const N: usize; }
         impl Number for End { const N: usize = 0; }
         impl<U: Number> Number for Digit<U, Zero> { const N: usize = 2 * U::N; }
         impl<U: Number> Number for Digit<U, One> { const N: usize = 2 * U::N + 1; }
         pub trait Yes {}
         impl Yes for One {}
         pub trait Less<T> { type Output; }
         pub trait Under<U, V> { type Is; }
         impl<U, B, V, C> Less<Digit<V, C>> for Digit<U, B> where (U, V): Under<B, C> {
             type Output = <(U, V) as Under<B, C>>::Is;
         }
         impl<U, V, B, C> Under<B, C> for (Digit<U, B>, Digit<V, C>) { type Is = One; }
         impl<V, B, C> Under<B, C> for (End, Digit<V, C>) { type Is = One; }
         pub trait Long<T>: Number {}
         impl<T> Long<T> for End {}
         impl<T, U: Long<T>> Long<T> for Digit<U, Zero> {}
         impl<T, U: Long<T>> Long<T> for Digit<U, One> {}
         pub struct Buffer<N: Long<u8> + Less<Sixteen, Output: Yes>>(std::marker::PhantomData<N>);
         pub struct Plain<N: Long<u8>>(std::marker::PhantomData<N>);
         pub fn plain<N: Long<u8>>() -> Plain<N> { Plain(std::marker::PhantomData) }
         impl<N: Long<u8>> Plain<N> { pub fn size(&self) -> usize { N::N } }
         pub struct Hash;
         impl Hash {
             pub fn new() -> Self { Hash }
             pub fn buffer(&self) -> Buffer<Eight> { Buffer(std::marker::PhantomData) }
         }
         impl<N: Long<u8> + Less<Sixteen, Output: Yes>> Buffer<N> { pub fn room(&self) -> usize { N::N } }",
    );
    f.main(
        "use rust::typenum::{plain, Buffer, Digit, End, Hash, One, Zero};
fn room(x: &Buffer<Digit<Digit<Digit<Digit<End, One>, Zero>, Zero>, Zero>>) -> usize needs(&rust::prelude::Rust) { x.room() }",
        "    let b = Hash::new().buffer();\n    check(room(&b) == 8);
    let p = plain<Digit<Digit<End, One>, One>>();
    check(p.size() == 3);",
    );
    f.succeeds(&["run"]);
}

#[test]
#[ignore = "needs rustc-dev"]
fn two_libraries_in_one_c_program_call_their_own_rust() {
    let side = |name: &str, n: u32| {
        let f = Fixture::new(
            &format!(
                "pub fn answer() -> u32 {{ {n} }}
pub fn twice<T: Clone>(x: T) -> (T, u32) {{ (x.clone(), {n}) }}
pub struct Count(u32);
impl Count {{
    pub fn new() -> Count {{ Count({n}) }}
    pub fn get(&self) -> u32 {{ self.0 }}
}}
impl Drop for Count {{ fn drop(&mut self) {{}} }}"
            ),
            "",
            "",
        );
        fs::remove_file(f.0.path().join("src/main.prvb")).unwrap();
        f.write(
            "src/lib.prvb",
            &format!(
                "use std::perm::{{Abort, Globals, Heap}};
use std::thread::{{Deadlock, Spawn}};
use rust::helpers::{{Count, answer, twice}};

pub extern fn value_{name}() -> u32 needs(&Abort, &Heap, &Globals, &Spawn, &Deadlock) {{
    let count = Count::new();
    let (_, n) = twice(7u32);
    if n == answer() && count.get() == n {{ n }} else {{ 0 }}
}}
"
            ),
        );
        f
    };
    let (left, right) = (side("left", 11), side("right", 22));
    let c = left.0.path();
    let mut command = Command::new("cc");
    for f in [&left, &right] {
        f.succeeds(&[
            "build",
            "--backend",
            "c",
            "--emit",
            "obj",
            "-o",
            "program.o",
        ]);
        f.succeeds(&["build", "--backend", "c", "--emit", "header", "-o", "api.h"]);
        command.arg(f.0.path().join("program.o"));
    }
    let made = |f: &Fixture, file| {
        f.0.path()
            .join("target/proverb-cache/rust/bridge")
            .join(file)
    };
    let native = fs::read_to_string(made(&left, "native.txt")).unwrap();
    fs::write(
        c.join("host.c"),
        format!(
            "#include <stdio.h>\n#include \"api.h\"\n#include \"{}\"
int main(void) {{ printf(\"%u %u\", value_left(), value_right()); return 0; }}",
            right.0.path().join("api.h").display()
        ),
    )
    .unwrap();
    for f in [&left, &right] {
        command.arg(made(f, "target/release/libproverb_rust_shim.a"));
    }
    let output = command
        .arg(c.join("host.c"))
        .args(native.split_whitespace())
        .arg("-o")
        .arg(c.join("host"))
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{said}");
    let output = Command::new(c.join("host")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&output.stdout), "11 22");
}

#[test]
#[ignore = "needs rustc-dev"]
fn nothing_outside_turns_off_the_abort() {
    let f = Fixture::new(
        "pub fn lose() -> u32 { let _ = std::thread::spawn(|| panic!(\"lost\")).join(); 7 }",
        "",
        "check(rust::helpers::lose() == 7u32);",
    );
    let aborts = |name: &str, value: &str| {
        let output = f.command(&["run"]).env(name, value).output().unwrap();
        let said = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(!output.status.success(), "the panic was ignored");
        said
    };
    let said = aborts("CARGO_PROFILE_RELEASE_PANIC", "unwind");
    assert!(said.contains("lost"), "{said}");
    let said = aborts("RUSTFLAGS", "-Cpanic=unwind");
    assert!(said.contains("has to end a Proverb program"), "{said}");
}

#[test]
#[ignore = "needs rustc-dev"]
fn rust_std_packages() {
    let cases = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-packages/rust-std");
    for file in fs::read_dir(cases).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "json") {
            continue;
        }
        let data: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        let f = Fixture(tempfile::tempdir().unwrap());
        let entry = proverb_testkit::package_fixture::materialize(
            &f.0.path().join("case"),
            data["entry"].as_str().unwrap(),
            &serde_json::from_value(data["files"].clone()).unwrap(),
        )
        .unwrap();
        let expected = data["error"]["contains"].as_str();
        let action = if expected.is_some() { "check" } else { "run" };
        let output = f.command(&[action]).current_dir(entry).output().unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            output.status.success(),
            expected.is_none(),
            "{path:?}: {text}"
        );
        if let Some(expected) = expected {
            assert!(text.contains(expected), "{path:?}: {text}");
        }
    }
}
