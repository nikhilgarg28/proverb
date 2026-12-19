use proverb_fmt::{SourceKind, format_source};

fn golden(input: &str, expected: &str) {
    let format = |s: &str| format_source(s, SourceKind::Module).unwrap();
    let output = format(input);
    assert_eq!(output, expected);
    assert_eq!(format(&output), output);
}

#[test]
fn headers_and_loop_contracts() {
    golden(
        "#[cfg(test)] fn first(v:&Vec<u32>)->(r:u32)\n needs(h:@(v.len()>0))\n gives(@(r===v[0]))\n{v[0]}",
        "#[cfg(test)]
fn first(v: &Vec<u32>) -> (r: u32) needs(h: @(v.len() > 0)) gives(@(r === v[0])) {
    v[0]
}
",
    );
    golden(
        "fn f(){loop gives(@true){break # (p);}while i<max gives(@(i<=max)){i+=1;}for i in xs gives(@true){f(i);}}",
        "fn f() {
    loop gives(@true) {
        break # (p);
    }
    while i < max gives(@(i <= max)) {
        i += 1;
    }
    for i in xs gives(@true) {
        f(i);
    }
}
",
    );
}

#[test]
fn width_includes_indentation_and_brace() {
    for len in [100, 101] {
        let name = "a".repeat(len - "fn () needs(@true) gives(@true) {".len());
        let head = format!("fn {name}()");
        let input = format!("{head} needs(@true) gives(@true) {{0}}");
        let expected = if len == 100 {
            format!("{head} needs(@true) gives(@true) {{\n    0\n}}\n")
        } else {
            format!("{head}\n    needs(@true)\n    gives(@true)\n{{\n    0\n}}\n")
        };
        golden(&input, &expected);
        let cond = "a".repeat(len - "    while  gives(@true) {".len());
        let input = format!("fn f(){{while {cond} gives(@true){{break;}}}}");
        let sep = if len == 100 {
            " gives(@true) "
        } else {
            "\n        gives(@true)\n    "
        };
        golden(
            &input,
            &format!("fn f() {{\n    while {cond}{sep}{{\n        break;\n    }}\n}}\n"),
        );
    }
}

#[test]
fn permissions_and_logic() {
    golden("logic fn sorted(s:Seq<Int>)->Prop{forall |i:Nat,j:Nat|0<=i<j&&j<s.len()==>s[i]<=s[j]}
fn f(){let x#(a,b)=foo(1,2)#{a:b,c:d};prove!(1===1) by compute;rewrite a=>b using h;using <k> x as z{take Alive(k);}}",
"logic fn sorted(s: Seq<Int>) -> Prop {
    forall |i: Nat, j: Nat| 0 <= i < j && j < s.len() ==> s[i] <= s[j]
}

fn f() {
    let x # (a, b) = foo(1, 2) # { a: b, c: d };
    prove!(1 === 1) by compute;
    rewrite a => b using h;
    using <k> x as z {
        take Alive(k);
    }
}
");
}

#[test]
fn declarations() {
    golden(
        "#[derive(Logical)]pub struct Foo<T>{a:T,b:usize,}enum Thing{None,Some(i32),}",
        "#[derive(Logical)]
pub struct Foo<T> {
    a: T,
    b: usize,
}

enum Thing {
    None,
    Some(i32),
}
",
    );
}

#[test]
fn source_sensitive_text_and_comments() {
    golden(
        r#"// docs
fn f(){let s=f"v=  {v:08x}"; // keep
assert_eq!(a+b,  c);}
fn empty(){
// inside
}"#,
        r#"// docs
fn f() {
    let s = f"v=  {v:08x}"; // keep
    assert_eq!(a+b,  c);
}

fn empty() {
    // inside
}
"#,
    );
    golden(
        "fn f(){\nx+y; //~ error[P1234]: message\n//~^ error[P0000]: another\n}",
        "fn f() {
    x + y; //~ error[P1234]: message
    //~^ error[P0000]: another
}
",
    );
}

#[test]
fn whitespace_variants_converge() {
    for gap in ["", " ", "  ", "\t", "\n", "\n  "] {
        let input = ["fn f", "(", ")", "{", "x", "<==>", "y", "&&", "z", "}"].join(gap);
        golden(&input, "fn f() {\n    x <==> y && z\n}\n");
    }
}

#[test]
fn protected_regions_and_script() {
    golden(
        "#!/usr/bin/env proverb\n---proverb\n[package]\nname  =  'test'\n---\nfn main(){// fmt: off\n  let   x =  1;\n  // fmt: on\nlet y=2;}",
        "#!/usr/bin/env proverb
---proverb
[package]
name  =  'test'
---

fn main() { // fmt: off
  let   x =  1;
  // fmt: on
    let y = 2;
}
",
    );
}

#[test]
fn long_contract_entries_and_where_predicates() {
    golden(
        "fn f<T>(x:T) where T:Logical needs(first:@(very_long_predicate_name(x)),second:@(another_long_predicate_name(x)),third:@true) gives(@true){x}",
        "fn f<T>(x: T)
where T: Logical
    needs(
        first: @(very_long_predicate_name(x)),
        second: @(another_long_predicate_name(x)),
        third: @true
    )
    gives(@true)
{
    x
}
",
    );
}
