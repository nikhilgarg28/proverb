use proverb_fmt::{FormatError, SourceKind, format_source};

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
fn f(){let x#(a,b)=foo(1,2)#{a:b,c:d};prove!(1===1) by compute;rewrite a=>b by h;using <k> x as z{take Alive(k);}}",
"logic fn sorted(s: Seq<Int>) -> Prop {
    forall |i: Nat, j: Nat| 0 <= i < j && j < s.len() ==> s[i] <= s[j]
}

fn f() {
    let x # (a, b) = foo(1, 2) # { a: b, c: d };
    prove!(1 === 1) by compute;
    rewrite a => b by h;
    using <k> x as z {
        take Alive(k);
    }
}
");
}

/// A strategy after `by` is a closure like any other, and `names!` a call
/// (`logic.prove.strategy`).
#[test]
fn strategies() {
    golden(
        "logic fn f(a:Nat,b:Nat)->@(a<=max(a,b)){prove!(_)by|g:Goal|g.open(names!(max,m::min)).linear()}
logic fn g(a:Nat,b:Nat)->@(a<=max(a,b)){prove!(_)by|g:Goal|g.open(names!(max)).split(|yes|yes.linear(),|no|no.linear())}",
        "logic fn f(a: Nat, b: Nat) -> @(a <= max(a, b)) {
    prove!(_) by |g: Goal| g.open(names!(max, m::min)).linear()
}

logic fn g(a: Nat, b: Nat) -> @(a <= max(a, b)) {
    prove!(_) by |g: Goal| g.open(names!(max)).split(|yes| yes.linear(), |no| no.linear())
}
",
    );
}

/// `try` breaks as any block, and an empty one closes on its line.
#[test]
fn try_blocks() {
    golden(
        "fn f(a:Option<u32>)->Option<u32>{let r:Option<u32>=try{let x#(h)=a  ?;x};let s:Option<()>=try{};r?;try{1u32}}",
        r"fn f(a: Option<u32>) -> Option<u32> {
    let r: Option<u32> = try {
        let x # (h) = a?;
        x
    };
    let s: Option<()> = try {};
    r?;
    try {
        1u32
    }
}
",
    );
}

/// A rewrite that fits stays on one line; one that does not breaks before
/// `=>` and before the `by` of its proof (`logic.rewrite.by`).
#[test]
fn rewrite_proof_after_by() {
    golden(
        "fn f(){rewrite a=>b by h;}",
        "fn f() {\n    rewrite a => b by h;\n}\n",
    );
    golden(
        "fn f(){rewrite State::join(State::Conflict, State::Ended)=>State::Conflict by State::conflict_left(State::Ended, a, a);}",
        "fn f() {
    rewrite State::join(State::Conflict, State::Ended)
        => State::Conflict
        by State::conflict_left(State::Ended, a, a);
}
",
    );
}

/// The formatter does not touch a rewrite still written with `using`, and
/// says so first, whether or not a proof follows it.
#[test]
fn rewrite_proof_after_using_is_reported() {
    for proof in ["h", ""] {
        let input = format!("fn f(){{rewrite a=>b using {proof};}}");
        let Err(FormatError::Syntax(diags)) = format_source(&input, SourceKind::Module) else {
            panic!("formatted {input}");
        };
        assert_eq!(
            diags[0].message, "a rewrite takes its proof after `by`",
            "{input}"
        );
    }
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
        third: @true,
    )
    gives(@true)
{
    x
}
",
    );
}

#[test]
fn canonical_commas_keep_singletons_and_comments() {
    for comma in ["", ","] {
        let src = format!("fn f(x:T{comma})needs(@true{comma}){{let y=(x,);call(y,x{comma})}}");
        golden(
            &src,
            "fn f(x: T) needs(@true) {\n    let y = (x,);\n    call(y, x)\n}\n",
        );
        golden(
            &format!("fn f(){{call(x{comma} // last\n)}}"),
            "fn f() {\n    call(\n        x, // last\n    )\n}\n",
        );
    }
    golden(
        "fn f(){let (x,)= (y,); let z=(x); (x,z,)}",
        "fn f() {\n    let (x,) = (y,);\n    let z = (x);\n    (x, z)\n}\n",
    );
}

#[test]
fn nested_permissions_and_witnesses() {
    golden(
        "fn run(){let v#{own:h}=get<T>(xs[i])#{own:p};match v{Some(x)=>Ctor(x)@h,Via(m)@(a,_,)=>k(a),None=>fallback()#(h)}}",
        "fn run() {
    let v # { own: h } = get<T>(xs[i]) # { own: p };
    match v {
        Some(x) => Ctor(x) @ h,
        Via(m) @ (a, _) => k(a),
        None => fallback() # (h),
    }
}
",
    );
}

// Deterministic property test. Vary only grammar-safe boundaries, leaving
// compound operators atomic. Any failure can be replayed with the same seed.
#[test]
fn randomized_whitespace_and_optional_commas_converge() {
    let mut seed = 0x51493u32;
    let mut next = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        seed >> 16
    };
    let expected =
        "fn f(x: T) needs(@(x < n)) gives(@true) {\n    let y # h = get(x) # (p);\n    y\n}\n";
    for _ in 0..512 {
        let mut input = String::new();
        for t in [
            "fn f", "(", "x", ":", "T", ")", "needs", "(", "@", "(", "x", "<", "n", ")", ")",
            "gives", "(", "@", "true", ")", "{", "let y", "#", "h", "=", "get", "(", "x", ")", "#",
            "(", "p", ")", ";", "y", "}",
        ] {
            if matches!(t, "T" | "true" | "p") && next() % 2 == 0 {
                input.push_str(t);
                input.push(',');
            } else {
                input.push_str(t);
            }
            input.push_str(["", " ", "  ", "\t", "\n", "\r\n  "][next() as usize % 6]);
        }
        golden(&input, expected);
    }
}

#[test]
fn signature_reserves_the_return_type() {
    golden(
        "trait Iter{logic fn step(before: ModelOf<Self>, item: ModelOf<Option<Self::Item>>, after: ModelOf<Self>) -> Prop;}",
        "trait Iter {
    logic fn step(
        before: ModelOf<Self>,
        item: ModelOf<Option<Self::Item>>,
        after: ModelOf<Self>,
    ) -> Prop;
}
",
    );
}

#[test]
fn capture_headers_and_parenthesized_array_pipe_expressions() {
    golden(
        "fn test(){let a=[x] | y | z;let b=([x]) | y | z;}",
        "fn test() {
    let a = [x] |y| z;
    let b = ([x]) | y | z;
}
",
    );
}

#[test]
fn function_pointer_contracts() {
    golden(
        "struct S{run:fn(u32)->u32 needs(&Abort)gives(Heap)}
fn f(t:fn(u32)->u32   needs( &Abort ),u:u32)->(fn()  gives(Heap)) needs(&Abort){t(u)#(_);g}",
        "struct S {
    run: fn(u32) -> u32 needs(&Abort) gives(Heap),
}

fn f(t: fn(u32) -> u32 needs(&Abort), u: u32) -> (fn() gives(Heap)) needs(&Abort) {
    t(u) # (_);
    g
}
",
    );
}

#[test]
fn contracts_keep_the_match_with_its_comparison() {
    golden(
        "impl<T> Option<T>{fn get_or_insert(&mut self,value:T)->(r:&mut T) gives(@(r === match self {Some(x) => x, None => value,}), @(final!(self) === Some(final!(r)))) {r}}",
        "impl<T> Option<T> {
    fn get_or_insert(&mut self, value: T) -> (r: &mut T)
        gives(
            @(r === match self {
                Some(x) => x,
                None => value,
            }),
            @(final!(self) === Some(final!(r))),
        )
    {
        r
    }
}
",
    );
    golden(
        "fn f() needs(@(r <==> match self {Some(x) => predicate_with_a_long_name(x), None => alternative_predicate(value)})) {r}",
        "fn f()
    needs(
        @(r <==> match self {
            Some(x) => predicate_with_a_long_name(x),
            None => alternative_predicate(value),
        }),
    )
{
    r
}
",
    );
}

#[test]
fn match_comments_and_omitted_block_commas_keep_arms_separate() {
    golden(
        "fn f(){match x { A => a, // keep\n B => b } match y { A => {} B => {} }}",
        "fn f() {
    match x {
        A => a, // keep
        B => b,
    }
    match y {
        A => {}
        B => {},
    }
}
",
    );
}

#[test]
fn short_matches_expand_in_proofs_and_executable_code() {
    golden(
        "fn f(x:T) gives(@(match x {A=>a,B=>b})) {match x {A=>a,B=>b}}",
        "fn f(x: T)
    gives(
        @(match x {
            A => a,
            B => b,
        }),
    )
{
    match x {
        A => a,
        B => b,
    }
}
",
    );
}

#[test]
fn contextual_whenever() {
    golden(
        "trait Extra<Q>:Base<Q> whenever Self:P+R,Q:S{} fn whenever(){}",
        "trait Extra<Q>: Base<Q> whenever Self: P + R, Q: S {}\n\nfn whenever() {}\n",
    );
    golden(
        "trait Compatible<Query>:Borrow<Query> whenever Self:Equality+Ordering+Hash, Query:Equality+Ordering+Hash where Query:Equality{}",
        "trait Compatible<Query>: Borrow<Query>\nwhenever Self: Equality + Ordering + Hash, Query: Equality + Ordering + Hash\nwhere Query: Equality\n{}\n",
    );
}
