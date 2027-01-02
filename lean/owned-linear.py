"""Generate paths that consume an explicit linear enum exactly once."""
import random

SEED = 1004

GUARD = """struct G { n: u32 }
impl Drop for G {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
fn release(g: G) {}
"""

SEAT = """#[derive(!Discard)]
enum Seat { Row(u32), Stand }
fn finish(x: Seat) { match x { Seat::Row(n) => {}, Seat::Stand => {}, } }
"""

MIX = """#[derive(!Discard)]
enum Mix { Num(u32), Tok(Seat) }
fn settle(x: Mix) { match x { Mix::Num(n) => {}, Mix::Tok(s) => { finish(s); }, } }
"""


def consume(rng, ty, x):
    if rng.randrange(2):
        x1 = "moved_" + x
        return f"let {x1} = {x}; " + direct(rng, ty, x1)
    return direct(rng, ty, x)


def direct(rng, ty, x):
    if ty == "Seat":
        return rng.choice([f"finish({x});",
                           f"match {x} {{ Seat::Row(n) => {{}}, Seat::Stand => {{}}, }}"])
    if rng.randrange(2):
        return f"settle({x});"
    inner = direct(rng, "Seat", "seat")
    return f"match {x} {{ Mix::Num(n) => {{}}, Mix::Tok(seat) => {{ {inner} }}, }}"


def generate(seed, count):
    rng = random.Random(seed)
    seen = set()
    while len(seen) < count:
        a, b = rng.choices(["Seat", "Mix"], k=2)
        header = GUARD + SEAT + (MIX if "Mix" in (a, b) else "")
        pair = rng.randrange(2)
        args = f"pair: ({a}, {b})" if pair else f"a: {a}, b: {b}"
        setup = "let (a, b) = pair;" if pair else ""
        def path():
            parts = [consume(rng, a, "a"), consume(rng, b, "b")]
            parts.append("release(g);")
            rng.shuffle(parts)
            return " ".join(parts)
        left, right = path(), path()
        if left == right:
            continue
        result = rng.choice(["first", "*shared"])
        src = header + f"""fn f(c: bool, shared: &u32, first: u32, g: G, {args}) -> u32 {{
    {setup}
    if c {{ {left} }} else {{ {right} }}
    {result}
}}
"""
        if src not in seen:
            seen.add(src)
            yield src


def rejection_cases():
    """Keep the unconsumed and double-consumed paths out of the C trial."""
    bodies = {
        "whole": "x: Seat) {}",
        "tuple": "p: (Seat, Seat)) { let (a, _) = p; finish(a); }",
        "branch": "x: Seat, c: bool) { if c { finish(x); } else {} }",
        "ignored": "x: Seat) { match x { Seat::Row(_) => {}, Seat::Stand => {}, } }",
        "twice": "x: Seat) { match x { Seat::Row(n) => {}, Seat::Stand => { finish(x); }, } }",
        "mixed": "x: Mix) { match x { Mix::Num(n) => {}, Mix::Tok(_) => {}, } }",
    }
    return {name + ".prvb": SEAT + MIX + "fn f(" + body + "\n" for name, body in bodies.items()}
