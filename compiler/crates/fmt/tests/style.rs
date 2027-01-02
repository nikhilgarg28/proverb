use proverb_fmt::{FormatError, SourceKind, format_source};

fn golden(input: &str, expected: &str) {
    let format = |s: &str| format_source(s, SourceKind::Module).unwrap();
    let output = format(input);
    assert_eq!(output, expected);
    assert_eq!(format(&output), output);
}

#[test]
fn signature_splice_keeps_statement_fills_inside_the_generated_function() {
    golden(
        "macro fn by_mode(n:Name,f:Fn)->Fn{`fn $n$(f.signature){$for p in f.params{$match p.mode{Mode::Ref=>{note();},}}$f($(f.arguments))}`}",
        "macro fn by_mode(n: Name, f: Fn) -> Fn {
    `fn $n $(f.signature) {
        $for p in f.params {
            $match p.mode {
                Mode::Ref => {
                    note();
                },
            }
        }
        $f($(f.arguments))
    }`
}
",
    );
}

#[test]
fn signature_splice_follows_the_generated_name() {
    golden(
        "macro fn forward(n:Name,f:Fn)->Fn{`fn $n$(f.signature){$f($(f.arguments))}`}",
        "macro fn forward(n: Name, f: Fn) -> Fn {
    `fn $n $(f.signature) {
        $f($(f.arguments))
    }`
}
",
    );
}

#[test]
fn templates_and_splices_preserve_argument_spelling() {
    golden(
        "macro fn answer<S>(s:Struct<S>)->Impl<S>{`impl S{pub fn answer(&self)->u32{value()}}`}",
        "macro fn answer<S>(s: Struct<S>) -> Impl<S> {
    `impl S {
        pub fn answer(&self) -> u32 {
            value()
        }
    }`
}
",
    );
    golden(
        "fn pair(t:Type)->Type{`($t,$(t))`}",
        "fn pair(t: Type) -> Type {
    `($t, $(t))`
}
",
    );
    golden(
        "fn tagged(x:Pat)->Pat{`Some($x)`}",
        "fn tagged(x: Pat) -> Pat {
    `Some($x)`
}
",
    );
    golden(
        "fn value(x:word!())->u32{x}",
        "fn value(x: word!()) -> u32 {
    x
}
",
    );
    golden(
        "fn part(x:Expr<u32>)->Expr<u32>{let mut s:Stmts=Stmts::new();s+=`emit($x);`;`{ $s 1u32 }`}",
        "fn part(x: Expr<u32>) -> Expr<u32> {
    let mut s: Stmts = Stmts::new();
    s += `emit($x);`;
    `{
        $s
        1u32
    }`
}
",
    );
    golden(
        "fn part(x:Expr<u32>)->Stmts{`emit($x);`}",
        "fn part(x: Expr<u32>) -> Stmts {
    `emit($x);`
}
",
    );
    golden(
        "macro fn many(.. xs:ConstArray<bool>,flag:Flags)->Expr<bool>{`true`}",
        "macro fn many(..xs: ConstArray<bool>, flag: Flags) -> Expr<bool> {
    `true`
}
",
    );
    golden(
        "macro fn pick(on:bool)->Expr<u32>{`{let mut v=0u32;$if on{v=43u32;}v}`}",
        "macro fn pick(on: bool) -> Expr<u32> {
    `{
        let mut v = 0u32;
        $if on {
            v = 43u32;
        }
        v
    }`
}
",
    );
    golden(
        "macro fn each(..xs:ConstArray<Expr<u32>>)->Expr<u32>{`{ $for x in xs {observe($x);}43u32}`}",
        "macro fn each(..xs: ConstArray<Expr<u32>>) -> Expr<u32> {
    `{
        $for x in xs {
            observe($x);
        }
        43u32
    }`
}
",
    );
    golden(
        "macro fn pick(on:bool)->Expr<u32>{`{let mut v=0u32;$match on{true=>{v=43u32;}}v}`}",
        "macro fn pick(on: bool) -> Expr<u32> {
    `{
        let mut v = 0u32;
        $match on {
            true => {
                v = 43u32;
            },
        }
        v
    }`
}
",
    );
    golden(
        "macro fn pick(on:bool)->Expr<u32>{`$match on{true=>1u32,_=>2u32}`}",
        "macro fn pick(on: bool) -> Expr<u32> {
    `$match on {
        true => 1u32,
        _ => 2u32
    }`
}
",
    );
    golden(
        "macro fn pick(on:bool)->Expr<u32>{`$if on{1u32}else $if false{2u32}else{3u32}`}",
        "macro fn pick(on: bool) -> Expr<u32> {
    `$if on {
        1u32
    } else $if false {
        2u32
    } else {
        3u32
    }`
}
",
    );
    golden(
        "macro fn pick(on:bool)->Expr<u32>{`4u32|$if on{1u32}else{2u32}`}",
        "macro fn pick(on: bool) -> Expr<u32> {
    `4u32
        | $if on {
            1u32
        } else {
            2u32
        }`
}
",
    );
    golden(
        "macro fn pick(on:bool)->Expr<u32>{`$if on{1u32}else{2u32}`}",
        "macro fn pick(on: bool) -> Expr<u32> {
    `$if on {
        1u32
    } else {
        2u32
    }`
}
",
    );
    golden(
        "macro fn twice(x:Expr<u32>)->Expr<u32>{`$x+$(x)`}\nfn call(){twice!(1u32+  2u32);}",
        "macro fn twice(x: Expr<u32>) -> Expr<u32> {
    `$x + $(x)`
}

fn call() {
    twice!(1u32+  2u32);
}
",
    );
    golden(
        "fn helper(x:Expr<u32>)->Expr<u32>{`$(helper(`$x`))`}
fn caller(){twice!(a + // retain
  b);}",
        "fn helper(x: Expr<u32>) -> Expr<u32> {
    `$(helper(`$x`))`
}

fn caller() {
    twice!(a + // retain
  b);
}
",
    );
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
    golden(
        "logic fn sorted(s:Seq<Int>)->Prop{forall |i:Nat,j:Nat|0<=i<j&&j<s.len()==>s[i]<=s[j]}
fn f(){let x#(a,b)=foo(1,2)#{a:b,c:d};prove!(1===1) by compute;using <k> x as z{take Alive(k);}}",
        "logic fn sorted(s: Seq<Int>) -> Prop {
    forall |i: Nat, j: Nat| 0 <= i < j && j < s.len() ==> s[i] <= s[j]
}

fn f() {
    let x # (a, b) = foo(1, 2) # { a: b, c: d };
    prove!(1 === 1) by compute;
    using <k> x as z {
        take Alive(k);
    }
}
",
    );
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

/// The inputs of an `asm` block stay on its line where they fit, and the
/// block breaks as any other.
#[test]
fn asm_blocks() {
    golden(
        "fn f(a:u64,b:u64)->u64{asm aarch64{};asm x86_64[rax=a,rcx = b+1,]{mul(rcx);let mut spill:u64;rdx.get()}}",
        r"fn f(a: u64, b: u64) -> u64 {
    asm aarch64 {};
    asm x86_64 [rax = a, rcx = b + 1] {
        mul(rcx);
        let mut spill: u64;
        rdx.get()
    }
}
",
    );
    golden(
        "fn f(){asm x86_64[rax=first_operand_of_the_product,rcx=second_operand_of_the_product,rdx=carry_from_before]{nop();}}",
        r"fn f() {
    asm x86_64 [
        rax = first_operand_of_the_product,
        rcx = second_operand_of_the_product,
        rdx = carry_from_before,
    ] {
        nop();
    }
}
",
    );
}

/// The formatter does not touch a file that still has a `rewrite`, whose
/// proof came after `by` or `using`, and says so first (RFC 0120).
#[test]
fn the_old_rewrite_is_reported() {
    for proof in [" by h", " using h", " using", ""] {
        let input = format!("fn f(){{rewrite a=>b{proof};}}");
        let Err(FormatError::Syntax(diags)) = format_source(&input, SourceKind::Module) else {
            panic!("formatted {input}");
        };
        assert_eq!(
            diags[0].message, "`rewrite` is no longer a statement: use `g.substitute()`",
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
        "fn test(){let a=[x] | y | z;let b=([x]) | y | z;let c=[& x,& mut y,mut z,&Alive<k>]| q | q;let d=[x] <t,u :Id> | | x;}",
        "fn test() {
    let a = [x] |y| z;
    let b = ([x]) | y | z;
    let c = [&x, &mut y, mut z, &Alive<k>] |q| q;
    let d = [x]<t, u: Id> || x;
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
fn declared_variant_tags() {
    golden(
        "#[repr(C, i8)]enum Message<T>{Empty=-1,Data(T)=4,Done}",
        "#[repr(C, i8)]
enum Message<T> {
    Empty = -1,
    Data(T) = 4,
    Done,
}
",
    );
}

#[test]
fn initializer_fragments_preserve_runs_and_computed_labels() {
    golden(
        "fn part(k:Field,v:Expr<u32>,rest:Inits)->Inits{`$k:$v,$rest active:true,`}",
        "fn part(k: Field, v: Expr<u32>, rest: Inits) -> Inits {
    `$k: $v, $rest active: true,`
}
",
    );
}

#[test]
fn check_on_a_proof_field() {
    golden(
        "struct Span{lo:u32,hi:u32,#[check(lo <= hi)]ordered:@(lo<=hi)}",
        "struct Span {
    lo: u32,
    hi: u32,
    #[check(lo <= hi)]
    ordered: @(lo <= hi),
}
",
    );
}

#[test]
fn template_parameter_handles_keep_the_receiver_mode() {
    golden(
        "macro fn attach<S>(s:Struct<S>)->Impl<S>{`impl S{fn eq(&$me,$other:&Self)->bool{$me==$other}}`}",
        "macro fn attach<S>(s: Struct<S>) -> Impl<S> {
    `impl S {
        fn eq(&$me, $other: &Self) -> bool {
            $me == $other
        }
    }`
}
",
    );
}

#[test]
fn a_prefix_star_stands_close() {
    golden(
        "fn f(n: &mut u32, b: &Box<u32, Malloc>) { * n = * n * * * b; g(& * n, &mut * n, (* b).x); h([& * n] |x| x); }",
        "fn f(n: &mut u32, b: &Box<u32, Malloc>) {
    *n = *n * **b;
    g(&*n, &mut *n, (*b).x);
    h([&*n] |x| x);
}
",
    );
}

#[test]
fn named_derive_arguments_keep_nested_commas() {
    golden(
        "#[derive(Model(derive(Eq)),table(slots=width(1,2),enabled=true))]struct T{}",
        "#[derive(Model(derive(Eq)), table(slots = width(1, 2), enabled = true))]\nstruct T {}\n",
    );
}

#[test]
fn constant_function_headers() {
    golden(
        "pub const fn id(n:u32)->u32{n}",
        "pub const fn id(n: u32) -> u32 {\n    n\n}\n",
    );
    golden(
        "pub trusted \"layout\" const fn read<T>(n:T)->T needs(&Globals) gives(@(true)) where T:Copy {n}",
        "pub trusted \"layout\"\nconst fn read<T>(n: T) -> T needs(&Globals) gives(@(true)) where T: Copy {\n    n\n}\n",
    );
}

#[test]
fn field_attributes_preserve_value_tokens() {
    golden(
        "struct Row{#[attr(Tag { n: 1u32 })]x:u32,}",
        "struct Row {\n    #[attr(Tag { n: 1u32 })]\n    x: u32,\n}\n",
    );
}

#[test]
fn complete_arm_splices_supply_their_own_separators() {
    let input = "fn select(arms: Arms) -> Expr<bool> { `match value { $arms }` }";
    let output = format_source(input, SourceKind::Module).unwrap();
    assert!(output.contains("$arms\n"), "{output}");
    assert_eq!(format_source(&output, SourceKind::Module).unwrap(), output);
}
