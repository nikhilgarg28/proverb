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
    return {"ridge": ["shuffle"],
            "taps": ["fullmask", "blend", "grouped"]}.get(name, [])
