"""Change one choice at a time in a temporary copy of the LLVM backend."""


def install(dest):
    path = dest / "lower/window.rs"
    s = path.read_text()

    def change(anchor, replacement):
        nonlocal s
        if s.count(anchor) != 1:
            raise ValueError(f"expected one occurrence of {anchor}")
        s = s.replace(anchor, replacement)

    change("let direct =", 'let direct = !trial("shuffle") &&')
    change("for &z in keys.iter().rev() {",
           'for &z in keys.iter().rev() { if trial("grouped") {break;}')
    change("let hint = if direct", 'let hint = if !trial("off") && direct')
    # Metadata 9 is used only by the direct byte peak-count loop.
    lib = dest / "lib.rs"
    old = lib.read_text()
    anchor = '    let loops = if avx512 {'
    if old.count(anchor) != 1:
        raise ValueError("expected one loop policy")
    lib.write_text(old.replace(anchor, r'''
    if let Some(n) = std::env::args().nth(7).and_then(|s|
        s.strip_prefix("unroll").and_then(|n| n.parse::<u32>().ok())) {
        ir = ir.replace("!9 = !{!\"llvm.loop.unroll.count\", i32 8}",
                        &format!("!9 = !{{!\"llvm.loop.unroll.count\", i32 {n}}}"));
    }
''' + anchor))
    change("let add = if direct {", """let add = if tail == 0 && !direct && (trial("fullmask") || trial("blend")) {
        let flags=l.expr(format!("bitcast i64 {control} to <{WIDTH} x i1>"));
        let masked=l.expr(format!("select <{WIDTH} x i1> {flags}, {ty} {scaled}, {ty} zeroinitializer"));
        if trial("blend") {
            let valid=indices(|j| if j+1<weights.len() {j} else {WIDTH+j});
            l.expr(format!("shufflevector {ty} {masked}, {ty} {scaled}, {words} {valid}"))
        } else {masked}
    } else if direct {""")
    path.write_text(s + """
fn trial(key: &str) -> bool {
    std::env::args().nth(7).as_deref() == Some(key)
}
""")


def controls(name):
    if name in ("mix", "triad"):
        return ["shuffle", "grouped"]
    return {"ridge": ["shuffle", "off", "unroll2", "unroll4", "unroll16"],
            "taps": ["fullmask", "blend", "grouped"]}.get(name, [])
