//! Slot construction uses ordinary checked Core, including for non-Copy T.
use proverb_erase::chapter13::{Erasure, Specialization};
use proverb_target::Target;
use proverb_testkit::{checked, run_c, test_options};

#[test]
fn repeated_empty_slots_return_by_value() {
    // Return ownership of the array to the harness. No Proverb operation
    // to drop or finish a non-plain array is assumed here.
    let source = r#"
use std::heap::Slot;
struct Guard { n: u32 }
impl Drop for Guard {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Self::Needs, &mut Self::NeedsMut) gives(Self::Gives) {}
}
#[derive(!Discard)]
struct Ticket { n: u32 }
fn empty<T: ?Discard>() -> [Slot<T>; 100] { [Slot::Uninit; 100] }
fn main() -> ([Slot<u32>; 100], [Slot<Guard>; 100], [Slot<Ticket>; 100], usize) {
    let a = empty<u32>();
    let b = empty<Guard>();
    let c = empty<Ticket>();
    let n = a.len().wrapping_add(b.len()).wrapping_add(c.len());
    (a, b, c, n)
}
"#;
    let target = Target::host();
    let (ir, main) = checked::with_program(source, target, |checked, main| {
        let roots = checked.roots([main.as_str()]).unwrap();
        let ir = Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap();
        (ir, main)
    })
    .unwrap();
    let id = ir.functions.iter().position(|f| f.name == main).unwrap();
    let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
    let call = proverb_backend_c::c_function(&ir, id);
    let harness = format!("\nint main(void) {{ return {call}().pv_field3_n_3 != 300; }}\n");
    assert_eq!(run_c(&(c + &harness), false, true).unwrap(), "");
}

#[test]
fn borrowing_an_array_keeps_the_shared_body() {
    let source = "
fn first<T>(a: &[T; 4]) -> &T { &a[0] }
fn main() -> u32 { let xs = [42u32; 4]; let v = first(&xs); v }
";
    let target = Target::host();
    checked::with_program(source, target, |checked, main| {
        let roots = checked.roots([main.as_str()]).unwrap();
        let ir = Erasure::new(&checked, target, Specialization::AlwaysShare)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap();
        assert!(
            ir.functions
                .iter()
                .any(|f| f.name.ends_with("first<shared>"))
        );
    })
    .unwrap();
}

#[test]
fn fresh_partial_calls_have_distinct_results() {
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let source = r#"
use std::partial::Partible;
#[derive(Partible)]
struct Point { x: u32 }

struct Other {}
impl Other { fn uninit() -> u32 { 42 } }
fn empty() -> [PointPartial; 0] { [Point::uninit(); 0] }
fn build() -> [PointPartial; 3] { [Point::uninit(); 3] }
fn ordinary() -> [u32; 3] { [Other::uninit(); 3] }
fn main() -> u32 { 42 }
"#;
    let (st, p) = checked::finished(source, target, &lib).unwrap();
    for (name, count) in [("::empty", 0), ("::build", 3), ("::ordinary", 1)] {
        let b = p
            .bodies
            .iter()
            .rev()
            .find(|b| b.name().ends_with(name))
            .unwrap();
        let text = proverb_core::chapter13::print::body_text(&st, &b.read());
        assert_eq!(text.matches("::uninit(").count(), count, "{text}");
    }
}

#[test]
fn cleanup_requires_evidence_and_a_consumable_payload() {
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let source = r#"
use std::partial::{Partible, Slot};
struct Guard { n: u32 }
impl Drop for Guard {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
struct Holder { s: Slot<Guard>, n: u32 }
fn empty(h: Holder) needs(@(h.s === Slot::Uninit)) {}
#[derive(Partible)]
struct Trip { days: u32, name: Guard }
fn early(name: Guard, days: Option<u32>) -> Option<Trip> {
    let mut t = Trip::uninit();
    t.name.write(name);
    let Some(d) = days else { return None; };
    t.days.write(d);
    Some(t.finish())
}
fn filled<T>(s: Slot<T>) needs(@(matches!(s, Slot::Init(_)))) {}
fn main() -> u32 { 42 }
"#;
    checked::finished(source, target, &lib).unwrap();
    for broken in [
        source.replace("needs(@(h.s === Slot::Uninit))", ""),
        source.replace("needs(@(matches!(s, Slot::Init(_))))", ""),
        source.replace("filled<T>", "filled<T: ?Discard>"),
    ] {
        assert!(
            checked::finished(&broken, target, &lib).is_err(),
            "{broken}"
        );
    }
}

#[test]
fn slot_cleanup_sees_the_last_borrow_until_the_scope_ends() {
    let source = r#"
use std::heap::Slot;
struct Guard { n: u32 }
impl Drop for Guard {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
fn w(s: &mut Slot<Guard>) needs(@(s === Slot::Uninit)) gives(@(final!(s) === Slot::Uninit)) {}
fn main() {
    { let mut s: Slot<Guard> = Slot::Uninit; w(&mut s); }
    loop { let mut s: Slot<Guard> = Slot::Uninit; w(&mut s); break; }
}
"#;
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    checked::finished(source, target, &lib).unwrap();
    let unknown = source.replace(" gives(@(final!(s) === Slot::Uninit))", "");
    let error = checked::finished(&unknown, target, &lib).err().unwrap();
    assert!(error.contains("elab.hole"), "{error}");
}

const PARTIAL_PAIR: &str = r#"
use std::partial::{Partible, Slot};
struct Guard { n: u32 }
fn observe(n: u32) {}
impl Drop for Guard {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { observe(self.n); }
}
#[derive(Partible)]
struct Pair { a: Guard, b: Guard, k: u32 }
"#;

#[test]
fn a_proof_type_keeps_its_repeated_array_in_scope() {
    let source = format!(
        "{PARTIAL_PAIR}{}",
        r#"
fn main() {
    let a = [Pair::uninit(); 2];
    let p: @(snap!(a) === snap!(a)) = _;
}
"#
    );
    // PairPartial is a struct. Only arrays of Slot can use forget_empty.
    // Reject its ownership, never a missing binding in Core.
    let report = proverb_testkit::litmus::erased(&source);
    let codes: Vec<_> = report.all().map(|e| e.code.to_string()).collect();
    assert_eq!(codes, ["P0311"]);
}

#[test]
fn cleanup_of_a_known_full_field_requires_its_evidence() {
    let source = format!(
        "{PARTIAL_PAIR}{}",
        r#"
struct H { s: Slot<Guard> }
fn full(h: H) needs(@(matches!(h.s, Slot::Init(_)))) {}
fn main() {}
"#
    );
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    checked::finished(&source, target, &lib).unwrap();
    let unknown = source.replace("needs(@(matches!(h.s, Slot::Init(_))))", "");
    let error = checked::finished(&unknown, target, &lib).err().unwrap();
    assert!(error.contains("elab.hole"), "{error}");
}

#[test]
fn derived_partials_keep_each_drop_across_moves_and_replacement() {
    let source = format!(
        "{PARTIAL_PAIR}{}",
        r#"
fn main() -> u32 {
    loop { let p = Pair::uninit(); break; }
    { let mut p = Pair::uninit(); p.a.write(Guard { n: 1 }); let q = p; }
    { let mut p = Pair::uninit(); p.a.write(Guard { n: 2 }); p = Pair::uninit(); }
    { let mut p = Pair::uninit(); p.a.write(Guard { n: 3 }); let q = Pair::uninit(); p = q; }
    { let mut p = Pair::uninit(); p.a.write(Guard { n: 4 });
      let mut q = Pair::uninit(); q.b.write(Guard { n: 5 }); p = q; }
    let mut i = 6u32;
    while i < 8 {
        let mut p = Pair::uninit();
        p.a.write(Guard { n: i });
        i += 1;
    }
    42
}
"#
    );
    check_drops(&source, 7, 1234567);
}

fn check_drops(source: &str, count: u32, drops: u32) {
    let target = Target::host();
    let (ir, main) = checked::with_program(source, target, |checked, main| {
        let roots = checked.roots([main.as_str()]).unwrap();
        let ir = Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap();
        (ir, main)
    })
    .unwrap();
    assert!(!ir.functions.iter().any(|f| f.name.contains("forget_empty")));
    let id = ir.functions.iter().position(|f| f.name == main).unwrap();
    let observer = ir
        .functions
        .iter()
        .position(|f| f.name.ends_with("::observe"))
        .unwrap();
    let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
    // Instrument the test callback in the C harness. Guard can then
    // remain Discard without requiring Globals in its destructor.
    let name = format!(" {}(", proverb_backend_c::c_function(&ir, observer));
    let mut out = String::from("static unsigned drops, count;\n");
    for line in c.lines() {
        out.push_str(line);
        out.push('\n');
        if line.starts_with("static inline ") && line.contains(&name) && line.ends_with('{') {
            let (head, _) = line.split_once(" PV_UNUSED").unwrap();
            let (_, arg) = head.rsplit_once(' ').unwrap();
            out.push_str(&format!("++count; drops = drops * 10 + {arg};\n"));
        }
    }
    let call = proverb_backend_c::c_function(&ir, id);
    out.push_str(&format!(
        "int main(void) {{ return {call}() != 42 || count != {count} || drops != {drops}; }}\n"
    ));
    assert_eq!(run_c(&out, false, true).unwrap(), "");
}

const END_ARRAY: &str = r#"
use std::partial::forget_empty;
fn end<T: ?Discard + ?Send, const N: usize>(a: [Slot<T>; N])
    needs(@(forall |i: Nat| i < N ==> snap!(a[i]) === Slot::Uninit))
{
    forget_empty(a);
}
"#;

#[test]
fn forget_empty_requires_every_slot() {
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let source = format!(
        "{PARTIAL_PAIR}{END_ARRAY}{}",
        r#"
fn main() -> usize {
    let a: [Slot<Guard>; 3] = [Slot::Uninit; 3];
    let z: [Slot<Guard>; 0] = [Slot::Uninit; 0];
    end(z);
    let b: [Slot<Guard>; 2] = [Slot::Uninit; 2];
    end(b);
    a.len()
}
"#
    );
    checked::finished(&source, target, &lib).unwrap();
    for broken in [
        source.replace("needs(@(forall |i: Nat| i < N ==> snap!(a[i]) === Slot::Uninit))", ""),
        source.replace("i < N ==>", "i < N ==> i + 1 < N ==>"),
        source.replace("    a.len()", "    let c = [Slot::Init(Guard { n: 1 })]; forget_empty(c); a.len()"),
        source.replace("    a.len()", "    let mut c: [Slot<Guard>; 2] = [Slot::Uninit; 2]; c[1] = Slot::Init(Guard { n: 1 }); a.len()"),
    ] {
        let err = checked::finished(&broken, target, &lib).err().unwrap();
        assert!(err.contains("elab.hole"), "{err}");
    }
}

#[test]
fn forget_empty_after_drain() {
    let source = format!(
        "{PARTIAL_PAIR}{END_ARRAY}{}",
        r#"
fn main() -> u32 {
    // Copy elements take the Core repeat path, including at zero.
    let zero: [Slot<u32>; 0] = [Slot::Uninit; 0];
    end(zero);
    let a: [Slot<Guard>; 3] = [Slot::Uninit; 3];
    let n = a.len();
    let mut b: [Slot<Guard>; 2] = [Slot::Uninit; 2];
    b[0] = Slot::Init(Guard { n: 1 });
    b[1] = Slot::Init(Guard { n: 2 });
    {
        let p = &mut b[0];
        let old = p;
        p = Slot::Uninit;
        let x = match old { Slot::Init(v) => v, Slot::Uninit => unreachable(_) };
    }
    {
        let p = &mut b[1];
        let old = p;
        p = Slot::Uninit;
        let y = match old { Slot::Init(v) => v, Slot::Uninit => unreachable(_) };
    }
    forget_empty(b);
    if n == 3 { 42 } else { 0 }
}
"#
    );
    check_drops(&source, 2, 12);
}
