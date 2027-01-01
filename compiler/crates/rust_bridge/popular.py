"""A small, typical program for each of 15 popular crates, and one that
uses Tokio with no Rust code.

    popular.py <proverb> <folder to work in> [crate ..]

PROVERB_RUST and PROVERB_RUST_BRIDGE have to be set, and Cargo downloads what
it doesn't have. Each program needs its crate, and a crate `helpers` of its own.

`rust` is what a program had to write in Rust. Every program also has `same`,
since `str` has no `==` in Proverb yet; it isn't counted.
"""
import os, pathlib, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

proverb, work = sys.argv[1], pathlib.Path(sys.argv[2]).resolve() / "popular"
START = """use rust::Rust;
use rust::helpers::same;
use std::ops::abort;
use std::perm::{Abort, Globals, Heap};
use std::thread::{Deadlock, Spawn, Suspend};
%s
fn check(ok: bool) needs(&Abort) { if !ok { abort() } }
%s
fn main() -> u32 needs(Abort, Heap, Globals, Spawn, Deadlock, &mut Suspend) {
%s
    0
}
"""
SAME = "pub fn same(a: &str, b: &str) -> bool { a == b }\n"
CRATES = {
    # name: (dependency, uses, more functions, main, Rust)
    "semver": ('"1"', "use rust::semver::{Version, VersionReq};", """
fn version(text: &str) -> Version needs(&Rust) { match Version::parse(&text) { Ok(v) => v, Err(_) => abort() } }
""", """    let v = version("1.2.3");
    match VersionReq::parse(">=1.2, <2") {
        Ok(r) => { let w = version("2.0.0"); check(r.matches(&v) && !r.matches(&w)) }
        Err(_) => abort(),
    }
    match Version::parse("1.x") { Ok(_) => abort(), Err(e) => check(e.to_string().len() > 5) }""", ""),
    "uuid": ('{ version = "1", features = ["v4"] }', "use rust::uuid::Uuid;", "", """    let a = Uuid::new_v4();
    check(a.get_version_num() == 4 && a.to_string().len() == 36);
    match Uuid::parse_str("67e55044-10b1-426f-9247-bb680e5fe0c8") { Ok(u) => check(!u.is_nil() && !u.eq(&a)), Err(_) => abort() }""", ""),
    "url": ('"2"', "use rust::url::Url;", "", """    match Url::parse("https://example.com:8080/a/b?q=1#top") {
        Ok(mut u) => {
            check(same(&u.scheme(), "https") && same(&u.path(), "/a/b") && u.port() == Some(8080));
            u.set_path("/c");
            check(same(&u.as_str(), "https://example.com:8080/c?q=1#top"));
            match u.join("d") { Ok(d) => check(same(&d.path(), "/d")), Err(_) => abort() }
        }
        Err(_) => abort(),
    }""", ""),
    "chrono": ('"0.4"', "use rust::chrono::{Datelike, NaiveDate};", """
fn date(y: i32, m: u32, d: u32) -> NaiveDate needs(&Rust) { match NaiveDate::from_ymd_opt(y, m, d) { Some(d) => d, None => abort() } }
""", """    let a = date(2024, 2, 29);
    let b = date(2024, 12, 25);
    check(b.signed_duration_since(a).num_days() == 300);
    check(date(2024, 2, 29).ordinal() == 60);
    using "%d %b %Y".lend() as f { check(same(&date(2024, 2, 29).format(f).to_string().as_str(), "29 Feb 2024")); }""", ""),
    "base64": ('"0.22"', "use rust::base64::Engine;\nuse rust::helpers::standard;", "", """    let e = standard();
    check(same(&e.encode("hello").as_str(), "aGVsbG8="));
    match e.decode("aGVsbG8=") { Ok(v) => check(v.len() == 5), Err(_) => abort() }
    match e.decode("?") { Ok(_) => abort(), Err(_) => {} }""",
        "pub fn standard() -> base64::engine::GeneralPurpose { base64::engine::general_purpose::STANDARD }\n"),
    "sha2": ('"0.10"', "use rust::sha2::{Digest, Sha256};", """
fn right(b: &[u8]) -> bool { if b.len() == 32 { b[0] == 0xba && b[31] == 0xad } else { false } }
""", """    let mut h = Sha256::new();
    h.update("ab");
    h.update("c");
    let out = h.finalize();
    check(right(&out.as_slice()));""", ""),
    "csv": ('"1"', "use rust::csv::StringRecord;\nuse rust::helpers::reader;", "", """    let mut r = reader("name,age\\nAda,36\\nAlan,41\\n");
    let mut row = StringRecord::new();
    let mut rows = 0u32;
    loop {
        match r.read_record(&mut row) {
            Ok(more) => if !more { break; },
            Err(_) => abort(),
        }
        rows = rows.wrapping_add(1);
        check(row.len() == 2);
    }
    check(rows == 2);""",
        "pub fn reader(text: &str) -> csv::Reader<std::io::Cursor<Vec<u8>>> { csv::Reader::from_reader(std::io::Cursor::new(text.into())) }\n"),
    "toml": ('"0.9"', "use rust::toml::Table;\nuse rust::rust_std::str::FromStr;", "", """    match Table::from_str("[package]\\nname = \\"a\\"\\nyear = 2024") {
        Ok(t) => {
            check(t.len() == 1);
            using t.lend() as r {
                match Table::get(r, "package") {
                    Some(p) => { check(p.is_table()); }
                    None => abort(),
                }
            }
        }
        Err(_) => abort(),
    }""", ""),
    "flate2": ('"1"', "use rust::helpers::{Gz, UnGz, vec_of};\nuse rust::flate2::Compression;\nuse rust::rust_std::io::Write;", "", """    let mut z = Gz::new(vec_of(), Compression::default());
    let input = [7u8; 1000];
    match z.write_all(&input[..]) { Ok(_) => {} Err(_) => abort() }
    let packed = match z.finish() { Ok(v) => { check(v.len() < 100); v } Err(_) => abort() };
    let mut u = UnGz::new(vec_of());
    match u.write_all(&packed.as_slice()) { Ok(_) => {} Err(_) => abort() }
    match u.finish() { Ok(v) => check(v.len() == 1000), Err(_) => abort() }""",
        "pub type Gz = flate2::write::GzEncoder<Vec<u8>>;\npub type UnGz = flate2::write::GzDecoder<Vec<u8>>;\npub fn vec_of() -> Vec<u8> { Vec::new() }\n"),
    "indexmap": ('"2"', "use rust::helpers::{Map, owned};", "", """    let mut m = Map::new();
    let _ = m.insert(owned("b"), 2);
    let _ = m.insert(owned("a"), 1);
    check(m.len() == 2 && m.get("a") == Some(1) && m.get_index_of("b") == Some(0));
    m.sort_keys();
    check(m.get_index_of("b") == Some(1));""",
        "pub type Map = indexmap::IndexMap<String, u32>;\npub fn owned(s: &str) -> String { s.into() }\n"),
    "num-bigint": ('"0.4"', "use rust::num_bigint::BigUint;\nuse rust::rust_std::ops::Mul;\nuse rust::rust_std::str::FromStr;", """
fn number(text: &str) -> BigUint needs(&Rust) { match BigUint::from_str(&text) { Ok(n) => n, Err(_) => abort() } }
""", """    let p = number("2").pow(100);
    check(same(&p.to_string().as_str(), "1267650600228229401496703205376"));
    let gross = number("144");
    check(number("12").mul(number("12")).eq(&gross));""", ""),
    "rand": ('"0.9"', "use rust::rand::{Rng, SeedableRng};\nuse rust::rand::rngs::StdRng;", "", """    let mut a = StdRng::seed_from_u64(7);
    let mut b = StdRng::seed_from_u64(7);
    check(a.random_u64() == b.random_u64());
    check(a.random_bool(1.0) && !b.random_bool(0.0));""", ""),
    "clap": ('{ version = "4", features = ["string"] }', "use rust::clap::{Arg, Command};\nuse rust::helpers::{owned, parsed};", "", """    let c = Command::new(owned("greet")).arg(Arg::new(owned("name")).long(owned("name")).required(true));
    match parsed(c, "greet --name Ada") {
        Ok(m) => check(m.contains_id("name")),
        Err(_) => abort(),
    }
    match parsed(Command::new(owned("greet")), "greet --what") { Ok(_) => abort(), Err(e) => check(e.exit_code() == 2) }""",
        "pub fn owned(s: &str) -> String { s.into() }\npub fn parsed(c: clap::Command, line: &str) -> Result<clap::ArgMatches, clap::Error> { c.try_get_matches_from(line.split(' ')) }\n"),
    "rayon": ('"1"', "use rust::helpers::sum_of_squares;", "", "    check(sum_of_squares(1000) == 332833500);",
        "use rayon::prelude::*;\npub fn sum_of_squares(n: u64) -> u64 { (0..n).into_par_iter().map(|x| x * x).sum() }\n"),
    "tokio": ('{ version = "1", features = ["rt-multi-thread", "net", "io-util", "macros"] }', "use rust::helpers::echo;", "", """    match echo("hello") { Ok(s) => check(same(&s.as_str(), "hello")), Err(_) => abort() }""",
        """use tokio::io::{AsyncReadExt, AsyncWriteExt};
pub fn echo(text: &str) -> std::io::Result<String> {
    tokio::runtime::Runtime::new()?.block_on(async {
        let l = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
        let to = l.local_addr()?;
        tokio::spawn(async move {
            let (mut s, _) = l.accept().await.unwrap();
            let (mut r, mut w) = s.split();
            tokio::io::copy(&mut r, &mut w).await
        });
        let mut s = tokio::net::TcpStream::connect(to).await?;
        s.write_all(text.as_bytes()).await?;
        s.shutdown().await?;
        let mut out = String::new();
        s.read_to_string(&mut out).await?;
        Ok(out)
    })
}
"""),
    "tokio-direct": ('{ package = "tokio", version = "1", features = ["net", "time", "io-util"] }', "use rust::tokio_direct::net::{TcpListener, TcpStream};\nuse rust::tokio_direct::io::{AsyncReadExt, AsyncWriteExt};\nuse rust::tokio_direct::time::sleep;\nuse rust::rust_std::time::Duration;", "", """    sleep(Duration::from_millis(5)).wait();
    let l = match TcpListener::bind("127.0.0.1:0") { Ok(l) => l, Err(_) => abort() };
    let at = match l.local_addr() { Ok(a) => a.to_string(), Err(_) => abort() };
    let mut s = match TcpStream::connect(&at.as_str()) { Ok(s) => s, Err(_) => abort() };
    let (mut t, _) = match l.accept() { Ok(p) => p, Err(_) => abort() };
    let c = [7u8, 8, 9];
    match s.write_all(&c[..]) { Ok(_) => {}, Err(_) => abort() }
    let mut b = [0u8; 8];
    match t.read(&mut b[..]) { Ok(n) => check(n == 3), Err(_) => abort() }
    check(b[2] == 9);""", ""),
}


def run(name):
    dependency, uses, more, main, rust = CRATES[name]
    package = work / name
    for file, text in {
        "Proverb.toml": f"[package]\nname = \"app\"\n\n[dependencies.rust]\nhelpers = {{ path = \"helpers\" }}\n{name} = {dependency}\n",
        "src/main.prvb": START % (uses, more, main),
        "helpers/src/lib.rs": SAME + rust,
        "helpers/Cargo.toml": f"[package]\nname = \"helpers\"\nedition = \"2024\"\n\n[dependencies]\n{name} = {dependency}\n",
    }.items():
        (package / file).parent.mkdir(parents=True, exist_ok=True)
        (package / file).write_text(text)
    start = time.time()
    ran = subprocess.run([proverb, "run", package], capture_output=True, text=True)
    said = ran.stdout + ran.stderr
    (package / "said.txt").write_text(said)
    lines = len([l for l in rust.splitlines() if l.strip()])
    if ran.returncode == 0:
        return True, f"runs  {name:11} {lines:2} lines of Rust  {time.time() - start:.0f} s"
    why = [l for l in said.splitlines() if l.startswith("error") or "left out" in l or "panicked" in l]
    return False, f"FAILS {name:11} {ran.returncode}: {' // '.join(why[:4])[:700]}"


with ThreadPoolExecutor(4) as pool:
    done = list(pool.map(run, sys.argv[3:] or CRATES))
print("\n".join(line for _, line in done))
sys.exit(not all(ok for ok, _ in done))
