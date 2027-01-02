use proverb_syntax::parse_direct_captures;
fn main() {
    let forms = [
        ("captures and a parameter", "[globals]<t> || enter<t>()"),
        ("captures, parameter, argument", "[n]<k> |x| x.get() < n"),
        ("no captures", "[]<k> |x| x.get()"),
        ("two parameters, bounds", "[a, &mut b]<t: ThreadId, K> |x: Ref<t, u32>, y| f<t>(x, y)"),
        ("needs", "[g]<t> |x| needs(&Current<t>) { draw<t>(x) }"),
        ("nested", "[a]<t> || [a]<k> |x| go<t, k>(a, x)"),
        ("result type", "[a]<t> |x| -> u32 a"),
        ("array < name", "[a] < b"),
        ("array < name, then bool-or", "[a] < b || c"),
        ("array < name > (closure)", "[a] < b > (|c| c)"),
        ("array compared with a call", "[a] < f<u32>(b)"),
        ("array of arrays", "[[a], [b]] < c"),
        ("index then <", "xs[i] < t || y"),
        ("index then < >", "xs[i] < t && u > v"),
        ("array | name", "[a] | b"),
        ("without a list", "<t> |x| x"),
        ("qualified path", "<T as Tr>::f(x)"),
        ("old form", "|<t>, x| x"),
    ];
    for (name, e) in forms {
        let text = format!("fn main() {{ let f = go({e}); }}\n");
        let parsed = parse_direct_captures(&text);
        let tree = parsed.tree.dump(&text);
        let kind = if tree.contains("ClosureExpr") { "closure" } else { "no closure" };
        println!("{:32} {:62} errors {} {}", name, e, parsed.diags.len(), kind);
    }
}
