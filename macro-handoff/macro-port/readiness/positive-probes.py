"""Run external observations against a captured migrated source without altering the replay."""
import hashlib,json,os,pathlib,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
P=pathlib.Path
cases={
"argument-break": "f() == 1u32",
"argument-returns": "f(None) == 0 && f(Some(9)) == 9",
"array-operations": "f() == 1usize",
"assignment-in-braces": "f(); let mut n = 3u32; run!({ n = 9u32; }); n == 9u32",
"attribute-value": "let v = f(); v[0usize] == 1u32 && v[1usize] == 0u32",
"bind-variant": "let a = Shape::Dot; let b = Shape::Circle(8u32); f(&a) == 0usize && f(&b) == 1usize",
"bound-once": "f(Token { id: 3u32 }) == 4",
"bound-written": ("impl Same for u32 { fn same(&self, other: &Self) -> bool { self == other } }", "let a = Wrap { inner: 2u32 }; let b = Wrap { inner: 6u32 }; a.same(&a) && !a.same(&b)"),
"builder": "let b = f(RequestBuilder { url: None, retries: None }); b.url == Some(1u32) && b.retries == Some(3u32)",
"conditional-member": "let p = P { x: 8u32, secret: 2u32 }; f(&p) == 8u32",
"const-param-expression": "f(5u32) == 13u32",
"constant-as-literal": "f() == 2usize",
"definition-site-name": "f() == 13",
"derive-by-macro": ("fn bytes(s: &str) -> usize { s.len() }", 'let p = P { x: 4u32 }; bytes(&f(&p)) == 1usize'),
 "derive-list": "let p = Point { x: 8u32, y: 6u32 }; let q = p.clone(); p == q && q.x == 8u32 && q.y == 6u32",
 "derive-macro-by-name": ("fn bytes(s: &str) -> usize { s.len() }", "let p = P { x: 4u32 }; bytes(&f(&p)) == 2usize"),
 "derived-model-required": "let a = P { x: 2u32, y: 3u32 }; let b = P { x: 2u32, y: 4u32 }; a.same(&a) && !a.same(&b)",
 "empty-sequence": "let EmptyBuilder {} = f(EmptyBuilder {}); true",
 "error-not-returned": "let a = One { x: 3u32 }; a.x == 3u32",
 "expected-type-flows": "match f() { Some(x) => x == 1u8, None => false }",
 "expr-source": "f(0u32); f(1u32); true",
 "expression-macro-names-generated": "let AView {} = f(); true",
 "field-moved-without-requirement": "let v = f(P { x: 3u32, tag: Opaque { raw: 7u64 } }); v.x == 3u32 && v.tag.raw == 7u64",
 "fill-for-in-expression-list": "let v = f(); v[0usize] == 1u32 && v[1usize] == 2u32",
 "fill-for-required-helper": "let a = P { x: 2u32, y: 3u32 }; let b = P { x: 2u32, y: 4u32 }; f(&a, &a) && !f(&a, &b)",
 "fill-for": "let p = P { x: 3u32, y: true }; p.get_x() == 3u32 && p.get_y()",
 "fill-if-else": "f() == 100u64 && start!(false) == 0u64",
 "fill-if-without-else-repeated": "f()",
 "fill-match": "let v = 4u32; observed(7u32, &v) == 7u32",
 "forget-index": "f()",
 "fragment-from-helper": "let p = P { x: 6u32 }; f(&p) == 6u32",
 "function-alias": "check() == 43u32",
 "function-contract": "check(7u32) == 7u32",
 "function-forward": "both() == 6u32",
 "function-generic": "read() == 43u32 && copy_id(true)",
 "function-mut-ref": "let mut x = 5u32; again(&mut x); x == 0u32",
 "function-positional": "another() == 1u32",
 "function-siblings": "sum() == 2u32",
 "generated-names-distinct": "let p = PBuilder { a: None, a_b: None, b: None }.with_a(3u32).with_b(5u32).with_a_b(4u32); p.a == Some(3u32) && p.a_b == Some(4u32) && p.b == Some(5u32)",
 "generated-type-chosen-derive": "let b = RequestBuilder { url: None, retries: None }.with_url(9u32); f(&b) == 2u32 && b.twin().url == Some(9u32)",
 "generated-type-fixed-derive": "let b = RequestBuilder { url: None, retries: None }.with_url(9u32); f(&b).url == Some(9u32)",
 "held-then-unrelated": "f(Token { id: 5u32 }, Token { id: 7u32 }) == 5u32",
 "helper-call": "f(P { x: 9u32 }).x == 1u32",
 "helper-error-handled": "f() == 32u32 && width!(\"wide\") == 64u32",
 "literal-placed": "let l = f(); l.lo == 1u32 && l.hi == 9u32",
 "literal-struct-spliced": "let l = f(); l.lo == 1u32 && l.hi == 9u32",
 "local-does-not-capture": "f(3) == 19",
 "macro-from-another-package": "f() == 3u32 && checked!(10u32) == 9u32",
 "name-as-expression": ("fn bytes(s: &str) -> usize { s.len() }", "bytes(&f()) == 2usize"),
 "names-from-attributes": "let u = User { user_id: 7u64 }; f(&u) == 7u64",
 "no-variadic-arguments": "match f() { None => true, _ => false }",
 "option-constant": "f() == 32usize",
 "option-left-out": "let p = P { x: 6u32 }; f(&p) == 6u32",
 "options-after-variadic": "f() && !within!(1u32, 2u32, cap = 1usize)",
 "options": "let p = P { x: 6u32 }; f(&p) == 6u32",
 "order-of-items": "let a = ABuilder { b: None }; let b = BBuilder { a: None }; match a.b { None => match b.a { None => true, _ => false }, _ => false }",
 "param-mode": "count() == 1usize",
 "plain-fn-in-template": "f() == 1u32",
 "proposition-argument": "f(4u32); true",
 "read-declaration": "let (a,b) = f(); a == 4usize && b == 2usize",
 "requirement-met": "let a = P { x: 2u32, y: 3u32 }; let b = P { x: 2u32, y: 4u32 }; f(&a, &a) && !f(&a, &b)",
 "requirements-in-a-cycle": "let a = A { id: 1u32, b: None }; let b = B { id: 2u32, a: None }; let ok = a.same(&a) && b.same(&b); let A { id: _, b: _ } = a; let B { id: _, a: _ } = b; ok",
 "same-package": "let p = P { x: 6u32 }; f(&p) == 6u32",
 "shared-var": "let a = P { x: 2u32, y: 3u32 }; let b = P { x: 2u32, y: 4u32 }; f(&a, &a) && !f(&a, &b)",
 "shorthand-is-identifier-only": "let a = P { name: 4u32 }; a.cloned().name == 4u32",
 "source-compared": "f(false); f(true); true",
 "square": "area(9) == 81",
 "subject-bound-on-parameter": ("fn bytes(s: &str) -> usize { s.len() }", "bytes(&f()) == 1usize"),
 "successful-use-adds-function": "both() == 2u32",
 "template-in-compile-time-fn": "f() == 2u32",
 "template-named-then-ok": "f(); true",
 "template-own-loop": "f(0u32) == 0u32 && f(6u32) == 6u32",
 "template-with-type": "f(9u32) == 9u32",
 "type-param-passed": "f(P { x: 5u32 }).inner.x == 5u32",
 "used-in-scope": "f() == 8",
 "written-proof": "let a = P { x: 2u32, y: 3u32 }; let b = P { x: 2u32, y: 4u32 }; a.same(&a) && !a.same(&b)",
}
def run(key):
    root=out/key
    src=(base/(key+".accept.json")).read_bytes()
    data=json.loads(src)
    for name,text in data["files"].items():
        p=(root/name).resolve()
        assert p.is_relative_to(root)
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_text(text)
    app=(root/data["entry"]).resolve()
    assert app.is_relative_to(root)
    test=cases[key]
    pre,expr=test if isinstance(test,tuple) else ("",test)
    checks="\n"+pre+"\nfn main() -> u32 { if { "+expr+" } { 43u32 } else { 0u32 } }\n"
    if (app/"Proverb.toml").exists():
        (app/"src/lib.prvb").rename(app/"src/main.prvb")
        app=app/"src"
    with (app/"main.prvb").open("a") as f: f.write(checks)
    cmd=[os.environ["BASELINE_DRIVER"],"run","--threads","1"]
    if app.name=="src": app=app.parent
    else: cmd.append("main.prvb")
    with (root/"log").open("w") as log:
        r=subprocess.run(cmd,cwd=app,stdout=log,stderr=subprocess.STDOUT,timeout=120)
    return key,r.returncode,hashlib.sha256(src).hexdigest()
if __name__=="__main__":
    if not __debug__: raise SystemExit(1)
    base=P(sys.argv[1]).resolve()
    out=P(sys.argv[2]).resolve()
    if not sys.argv[3:]:
        names={f.name.removesuffix(".accept.json") for f in base.glob("*.accept.json")}
        # Keep the blocked positive visible until its language decision lands.
        assert len(names)==77 and names-set(cases)=={"literal-struct"} and not set(cases)-names
    failed=[]
    with ThreadPoolExecutor(2) as pool:
        for key,rc,digest in pool.map(run,sys.argv[3:] or cases):
            print(key,rc,digest,flush=True)
            if rc!=43: failed.append(key)
    if failed: raise SystemExit(str(failed))
