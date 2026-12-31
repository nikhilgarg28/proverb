"""Turns the C backend's output into C with the source's names, in a file for
each module.

    python3 readable.py <program.c> <names.json> <out folder> [<Proverb.toml folder>]

The two inputs come from a compiler with `compiler.patch`. With the package's
folder, comments and contracts are taken from its sources.
"""
import collections, json, os, re, sys

FLOATS = False  # `!(a < b)` is not `a >= b` for a NaN
KEYWORDS = set("""auto break case char const continue default do double else enum extern float for goto if inline int long
register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while bool true false
abort free malloc main NULL""".split())
# names of C's library that a function of ours must not take
LIBRARY = set("""exit log exp y0 y1 yn j0 j1 jn index time read write open close remove rename link select send accept bind
listen connect signal wait pause sleep stdin stdout stderr errno sin cos tan pow sqrt floor ceil round div abs""".split())
WORD = re.compile(r"[A-Za-z_]\w*")


def snake(s):
    return re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", s).lower()


def split_generics(path):
    """`std::vec::Vec::push<u8, std::alloc::Malloc>` as its parts and arguments."""
    depth, parts, args, word = 0, [], [], ""
    for c in path:
        if c in "<(":
            depth += 1
        if depth == 0 and c == ":":
            if word:
                parts.append(word)
            word = ""
        else:
            word += c
        if c in ">)":
            depth -= 1
    parts.append(word)
    plain = []
    for p in parts:
        m = re.match(r"([^<(]*)<(.*)>$", p, re.S)
        plain.append(m.group(1) if m else p)
        if m:
            args += [m.group(2)]
    return [p for p in plain if not p.startswith("impl#")], args


def leaves(args):
    """The names that tell instances apart, without paths and allocators."""
    text = re.sub(r"(\w+::)+", "", ", ".join(args))
    return [w for w in WORD.findall(text) if w not in ("Malloc", "_")]


def module_of(name):
    parts, _ = split_generics(name)
    path = []
    for p in parts[:-1]:
        if not p[:1].islower():
            break
        path.append(p)
    return path


class Names:
    def __init__(self, taken):
        self.taken = set(taken) | KEYWORDS

    def pick(self, *choices):
        for c in choices:
            c = re.sub(r"\W+", "_", c).strip("_") or "x"
            if c[0].isdigit():
                c = "x" + c
            if c not in self.taken:
                self.taken.add(c)
                return c
        n = 2
        while f"{c}_{n}" in self.taken:
            n += 1
        self.taken.add(f"{c}_{n}")
        return f"{c}_{n}"


# --- the statements of one function, as a tree

class Block:
    def __init__(self, head):
        self.head, self.body, self.tail = head, [], "}"


def parse(lines):
    """Lines to nested blocks: a text is a statement, a `Block` one with braces."""
    root = Block("")
    stack = [root]
    for l in lines:
        l = l.strip()
        if not l:
            continue
        if l.startswith("}"):
            stack.pop()
            if l == "} else {":
                b = Block("else {")
                stack[-1].body.append(b)
                stack.append(b)
            continue
        if l.endswith("{") and not l.endswith("= {"):
            b = Block(l)
            stack[-1].body.append(b)
            stack.append(b)
        else:
            stack[-1].body.append(l)
    assert len(stack) == 1, lines[:3]
    return root.body


def each(body):
    for s in body:
        yield s
        if isinstance(s, Block):
            yield from each(s.body)


def text_of(s):
    return s if isinstance(s, str) else s.head


def ends(body):
    """Whether control never leaves the end of these statements."""
    if not body:
        return False
    last = body[-1]
    if isinstance(last, str):
        return bool(re.match(r"(return\b|goto |break;|continue;|pv_abort\(|PV_UNREACHABLE)", last))
    if last.head == "else {":
        return len(body) > 1 and ends(last.body) and ends(body[-2].body)
    if last.head == "for (;;) {":
        return not leaves_loop(last.body)
    if last.head.startswith("switch"):
        cases = segments(last.body)
        return any(c[0].startswith("default") for c in cases) and all(ends([s for s in c[1:] if s != "break;"] or [re.sub(r"^default: ", "", c[0])]) for c in cases)
    return last.head == "{" and ends(last.body)


def segments(body):
    out = []
    for s in body:
        if isinstance(s, str) and re.match(r"(case \d+|default):", s):
            out.append([s])
        elif out:
            out[-1].append(s)
    return out


def flatten(body):
    """No bare blocks, no `else` after what doesn't go on, nothing after a jump."""
    out = []
    for s in body:
        if isinstance(s, Block):
            s.body = flatten(s.body)
            if s.head == "{" or s.head == "else {" and out and isinstance(out[-1], Block) and ends(out[-1].body):
                out += s.body
                continue
        elif s == "break;" and out and not (isinstance(out[-1], str) and re.match(r"case \d+:$", out[-1])) and ends(out[-1:] if not isinstance(out[-1], Block) or out[-1].head != "else {" else out[-2:]):
            continue
        out.append(s)
    return out


def copies(body, count, escaped, params, name):
    """A second name for a local that never changes is that local."""
    given = collections.Counter(m.group(1) for s in each(body) if isinstance(s, str) for m in [ASSIGN.match(s)] if m)
    given.update(re.findall(r"\bpv_l\d+(?=[.\w()]* = )", "\n".join(s for s in each(body) if isinstance(s, str) and not ASSIGN.match(s))))
    given.update(params)
    same = {}

    def find(body):
        for s in list(body):
            if isinstance(s, Block):
                find(s.body)
                continue
            m = ASSIGN.match(s)
            if not m:
                continue
            to, of = m.groups()
            if re.fullmatch(r"pv_l\d+", of) and to not in escaped and of not in escaped and given[to] == 1 and given[of] == 1:
                same[to] = same.get(of, of)
                if name(of).startswith("$"):
                    name(of, name(to))
                body.remove(s)
    find(body)

    def put(t):
        for _ in range(len(same)):
            new = re.sub(r"pv_l\d+", lambda m: same.get(m.group(0), m.group(0)), t)
            if new == t:
                break
            t = new
        return t

    for s in each(body):
        if isinstance(s, Block):
            s.body = [put(t) if isinstance(t, str) else t for t in s.body]
            s.head = put(s.head)
    return [put(s) if isinstance(s, str) else s for s in body]


def leaves_loop(body):
    for s in body:
        if s == "break;":
            return True
        if isinstance(s, Block) and not s.head.startswith(("for", "while", "switch")) and leaves_loop(s.body):
            return True
        if isinstance(s, Block) and any(isinstance(t, str) and t.startswith("goto pv_break") for t in each(s.body)):
            return True
    return False


def loops(body):
    """`pv_continue0:; .. goto pv_continue0; pv_break0:;` as a loop, or as
    plain statements where it never comes round."""
    out, i = [], 0
    while i < len(body):
        s = body[i]
        if isinstance(s, Block):
            s.body = loops(s.body)
        m = isinstance(s, str) and re.match(r"pv_continue(\d+):;$", s)
        if not m:
            out.append(s)
            i += 1
            continue
        n = m.group(1)
        end = next((j for j in range(i + 1, len(body)) if body[j] == f"goto pv_continue{n};"), None)
        # the last one at this level closes the loop
        for j in range(i + 1, len(body)):
            if body[j] == f"goto pv_continue{n};":
                end = j
        inside = loops(body[i + 1:end])
        i = end + 1
        after = i < len(body) and body[i] == f"pv_break{n}:;"
        if after:
            i += 1
        again = any(t == f"goto pv_continue{n};" for t in each(inside))
        if not again and ends(inside) or not again and quits(inside, n):
            done = drop_tail(inside, f"goto pv_break{n};")
            left = any(t == f"goto pv_break{n};" for t in each(done))
            out += done + ([f"pv_break{n}:;"] if left else [])
            continue
        inside = drop_tail(inside, f"goto pv_continue{n};")
        inside, left = jumps(inside, n, False)
        loop = Block("for (;;) {")
        loop.body = inside
        first = inside[0] if inside else None
        if isinstance(first, Block) and first.head.startswith("if (") and len(inside) == 2 \
                and isinstance(inside[1], Block) and inside[1].head == "else {" and inside[1].body == ["break;"]:
            loop.head = "while " + first.head[3:]
            loop.body = first.body
        out.append(loop)
        if left:
            out.append(f"pv_break{n}:;")
    return out


def quits(body, n):
    """Whether every way through the end of the statements jumps out."""
    return ends(body)


def drop_tail(body, jump):
    """Leaves out a jump to where control goes anyway."""
    body = list(body)
    if body and body[-1] == jump:
        return body[:-1]
    if body and isinstance(body[-1], Block):
        last = body[-1]
        if last.head == "else {":
            last.body = drop_tail(last.body, jump)
            body[-2].body = drop_tail(body[-2].body, jump)
            if not last.body:
                body.pop()
        elif last.head == "{" or last.head.startswith("if"):
            last.body = drop_tail(last.body, jump)
        elif last.head.startswith("switch"):
            cases, new = [], []
            for k, s in enumerate(last.body):
                if s == jump and k + 1 < len(last.body) and last.body[k + 1] == "break;":
                    continue
                new.append(s)
            last.body = new
    return body


def jumps(body, n, inner):
    """`goto` to `break` and `continue`, where they mean the same."""
    out, left = [], False
    for s in body:
        if isinstance(s, Block):
            nested = inner or s.head.startswith(("for", "while"))
            switch = s.head.startswith("switch")
            s.body, more = jumps(s.body, n, nested or ("switch" if switch else False))
            left |= more
            out.append(s)
        elif s == f"goto pv_break{n};":
            left |= bool(inner)
            out.append(s if inner else "break;")
        elif s == f"goto pv_continue{n};" and inner in (False, "switch"):
            out.append("continue;")
        else:
            assert s != f"goto pv_continue{n};", "a jump to an outer loop"
            out.append(s)
    return out, left


ASSIGN = re.compile(r"(pv_(?:l|case|arg)\d+) = (.*);$", re.S)
CALL = re.compile(r"\b(pv_[fx]\d+|pv_foreign\w*)\(|\(\*\w+\)\(")
PURE = re.compile(r"\b(pv_(add|sub|mul|div|mod|shl|shr|band|bor|bxor|eq|ne|lt|not|neg|count|decode|cast|conv|to)\w*)\(")


def still(value, escaped):
    """A value that no call can change: made of locals that nothing points to."""
    return "*" not in value and "&" not in value and not any(w in escaped for w in WORD.findall(value)) and not re.search(r"\bpv_static|\w\(", re.sub(r"\bU?INT\d+_C\(", "", value)) and "->" not in value


def addresses(text, escaped):
    """Leaves out `&p->f` and `&x`: they read only where `p` points."""
    out, i = "", 0
    while i < len(text):
        if text[i] == "&" and text[i + 1:i + 2] == "(":
            end = i + 1 + closes(text[i + 1:])
            of = text[i + 2:end]
            if of.count("*") <= 1 and "[" not in of and (("*" not in of) or not any(w in escaped for w in WORD.findall(of))) and not re.search(r"\w\(", of):
                i = end + 1
                continue
        out += text[i]
        i += 1
    return out


def fold(body, count, escaped, types, small):
    """Puts a value that is used once, by the next statement, into it."""
    changed = True
    while changed:
        changed = False
        for i in range(len(body) - 1):
            m = isinstance(body[i], str) and ASSIGN.match(body[i])
            if not m or m.group(1) in escaped or count[m.group(1)] != 2:
                continue
            name, value = m.groups()
            after = body[i + 1]
            text = text_of(after)
            if text.startswith(("for", "while", "case", "else")) or len(re.findall(rf"\b{name}\b", text)) != 1:
                continue
            if isinstance(after, Block) and not after.head.startswith(("if", "switch")):
                continue
            rest = re.sub(rf"\b{name}\b", "", text)
            to = re.match(r"(.*?) = (?!=)", rest)
            if to and name in WORD.findall(text.split(" = ")[0]) and f"(*{name})" not in text.split(" = ")[0]:
                continue
            acts = lambda t: any(h not in ("sizeof", "if", "switch", "return") and not PURE.match(h + "(") for h in re.findall(r"\b(\w+)\(", re.sub(r"\b(U?INT\d+_C)\(", "", t)))
            reads = lambda t: "(*" in t or "." in t or any(w in escaped for w in WORD.findall(t))
            # a call goes last: what the statement reads besides must not
            # change by it, nor a second effect stand beside it
            outer = re.sub(r"^(return |if \(|switch \()", "", rest)
            called = re.match(r"(?:.*? = )?(\w+)\((.*)\);$", outer)
            if acts(value):
                others = called.group(2) if called else (outer.split(" = ", 1)[1] if to else outer)
                lhs = to.group(1) if to else ""
                if acts(others) or reads(addresses(others, escaped)) or not re.fullmatch(r"\w*", lhs):
                    continue
                # what the call reads of locals that only this function sees is safe
            else:
                args = called.group(2) if called else outer
                if acts(args) and not still(value, escaped):
                    continue
            if value.startswith("{") or not simple(value) and re.search(rf"&\(*{name}\b", text):
                continue
            narrow = small(types.get(name, "")) and not re.fullmatch(r"\w+|\(\w+\)\w+\(.*\)|U?INT\d+_C\(\d+\)", value)
            narrow = narrow or name in types and "(void *)(" in value
            into = f"(({types[name]}){wrapped(value)})" if narrow else wrapped(value)
            new = re.sub(rf"\b{name}\b", lambda _: into, text, count=1)
            if isinstance(after, Block):
                after.head = new
            else:
                body[i + 1] = new
            del body[i]
            del count[name]
            changed = True
            break
    for s in body:
        if isinstance(s, Block):
            fold(s.body, count, escaped, types, small)
    return body


def unused(body, count):
    """Leaves out a copy that nothing reads."""
    for s in body:
        if isinstance(s, Block):
            unused(s.body, count)
    while True:
        for i, s in enumerate(body):
            m = isinstance(s, str) and ASSIGN.match(s)
            if m and count[m.group(1)] == 1 and re.fullmatch(r"[\w.()*]+", m.group(2)) and not re.search(r"\w\(", m.group(2)):
                count.update({w: -1 for w in WORD.findall(s) if w.startswith("pv_l")})
                del body[i]
                break
        else:
            return


def labels(body):
    """Leaves out a jump to a label that comes next anyway."""
    for s in body:
        if isinstance(s, Block):
            s.body = labels(s.body)
    k = 0
    while k < len(body):
        m = isinstance(body[k], str) and re.match(r"(pv_break\d+):;$", body[k])
        if m:
            before = drop_tail(body[:k], f"goto {m.group(1)};")
            left = any(t == f"goto {m.group(1)};" for t in each(before))
            body = before + ([body[k]] if left else []) + body[k + 1:]
            k = len(before)
            if not left:
                continue
        k += 1
    return body


def follows(body, i):
    return i + 1 < len(body) and isinstance(body[i + 1], Block) and body[i + 1].head == "else {"


def merge(body):
    """`if (a) { if (b) { .. } }` as one test, and no empty branches."""
    out = []
    for i, s in enumerate(body):
        if isinstance(s, Block):
            s.body = merge(s.body)
            if s.head == "else {" and not s.body:
                continue
            m = re.match(r"if \((.*)\) \{$", s.head)
            if m and not s.body and follows(body, i) and body[i + 1].body:
                s.head, s.body = f"if (!({m.group(1)})) {{", body[i + 1].body
                body[i + 1].body = []
            inner = s.body[0] if len(s.body) == 1 and isinstance(s.body[0], Block) else None
            deep = inner and re.match(r"if \((.*)\) \{$", inner.head)
            if m and deep and not (follows(body, i) and body[i + 1].body):
                s.head = f"if ({both(m.group(1))} && {both(deep.group(1))}) {{"
                s.body = inner.body
        out.append(s)
    return out


def both(t):
    return t if closes(f"({t})") == len(t) + 1 and "||" not in t and " = " not in t else f"({t})"


def whiles(body):
    for s in body:
        if not isinstance(s, Block):
            continue
        s.body = whiles(s.body)
        if s.head != "for (;;) {" or not s.body or not isinstance(s.body[0], Block) or not s.body[0].head.startswith("if ("):
            continue
        first, rest = s.body[0], s.body[1:]
        if first.body == ["break;"] and rest and not (isinstance(rest[0], Block) and rest[0].head == "else {"):
            test = first.head[4:-3]
            s.head, s.body = f"while (!({test})) {{", rest
        elif len(rest) == 1 and (rest[0] == "break;" and ends(first.body) or isinstance(rest[0], Block) and rest[0].head == "else {" and rest[0].body == ["break;"]):
            s.head = "while " + first.head[3:]
            s.body = first.body[:-1] if first.body and first.body[-1] == "continue;" else first.body
    return body


def simple(v):
    return re.fullmatch(r"\w+", v)


def wrapped(v):
    return v if re.fullmatch(r"\w+(\([^()]*\))?", v) or v.startswith("(") and closes(v) == len(v) - 1 else f"({v})"


def closes(v):
    depth = 0
    for i, c in enumerate(v):
        depth += (c in "([{") - (c in ")]}")
        if depth == 0:
            return i
    return -1


def declare(body, types, escaped, top=True):
    """Declares a local where it gets its first value, if nothing outside
    that block names it."""
    order = []
    everywhere = collections.Counter(w for s in each(body) for w in WORD.findall(text_of(s)))

    def go(body, top):
        for i, s in enumerate(body):
            if isinstance(s, Block):
                go(s.body, False)
                continue
            m = ASSIGN.match(s)
            if not m or m.group(1) not in types:
                continue
            name = m.group(1)
            here = sum(WORD.findall(text_of(t)).count(name) for t in each(body[i:]))
            jumped = any(isinstance(t, str) and re.match(r"pv_break\d+:;", t) for t in body[i:]) or in_switch(body)
            if here == everywhere[name] and name not in re.findall(r"\w+", m.group(2)) and not jumped and (top or name not in escaped):
                body[i] = f"{types.pop(name)} {s}"

    go(body, top)
    return body


def in_switch(body):
    return any(isinstance(s, str) and re.match(r"(case \d+|default):", s) for s in body)


def tidy(s):
    """Small rewrites of one statement."""
    was = None
    while was != s:
        was = s
        s = re.sub(r"\(\*\((\w+)\)\)", r"(*\1)", s)
        s = re.sub(r"\(\((\*?&?[\w.>-]+)\)\)", r"(\1)", s)
        s = re.sub(r"&\((\(\*\w+\)[\w.\[\]]*)\)", r"&\1", s)
        s = re.sub(r"&\((\w+)\)", r"&\1", s)
        s = re.sub(r"&\(\*(\w+)\)(?![\w.\[])", r"\1", s)
        s = re.sub(r"\(\*(\w+)\)\.", r"\1->", s)
        s = re.sub(r"\((\w+)\)\.(payload|tag|data|len)", r"\1.\2", s)
        s = re.sub(r"\bU?INT(?:32|64|8|16)_C\((\d{1,9})\)", r"\1", s)
        s = re.sub(r"pv_count_u\d+\((\d+)\)", r"\1", s)
        s = operators(s)
        s = parens(s)
        s = re.sub(r"\b0 == 0 \? ([\w.>\[\]-]+) : \1 \+ 0\b", r"\1", s)
        s = re.sub(r"\(uint64_t\)\((\w+) - 0\)", r"\1", s)
        if not FLOATS:
            s = re.sub(r"!\(([\w.>-]+) < ([\w.>-]+)\)", r"\1 >= \2", s)
        s = re.sub(r"\bpv_conv_[wp]_u\d+_u(\d+)\(", r"(uint\1_t)(", s)
        s = re.sub(r"\((uint\d+_t)\)\(\1\)", r"(\1)", s)
        s = re.sub(r"\((uint\d+_t)\)\(\(\1\)(\w+|\([^()]*\))\)", r"(\1)\2", s)
        s = re.sub(r"^\(\*(\w+)\) = ", r"*\1 = ", s)
        s = re.sub(r"^(\w+) \* (?=\w+ = )", r"\1 *", s)
        s = re.sub(r"\((uint\d+_t)\)\((\w+)\)", r"(\1)\2", s)
    m = re.match(r"((?:[\w*]+ )?[\w*>.()\[\]-]+ = |return )\((.*)\);$", s)
    if m and closes(f"({m.group(2)})") == len(m.group(2)) + 1 and not re.match(r"\w+( \*)?$", m.group(2)):
        s = f"{m.group(1)}{m.group(2)};"
    s = re.sub(r"^(if|while|switch) \(\((.*)\)\) \{$", lambda m: f"{m.group(1)} ({m.group(2)}) {{" if closes(f"({m.group(2)})") == len(m.group(2)) + 1 else m.group(0), s)
    return s


def parens(s):
    """Leaves out a pair around a whole argument, value or place."""
    for i, c in enumerate(s):
        if c != "(" or i and (s[i - 1].isalnum() or s[i - 1] == "_") or re.search(r"\b(if|while|switch|sizeof) $", s[:i]):
            continue
        end = i + closes(s[i:])
        if end < i:
            continue
        inside, before, after = s[i + 1:end], s[:i].rstrip(), s[end + 1:].lstrip()
        whole = before.endswith(("(", ",", " =", "return")) and after[:1] in (")", ",", ";")
        place = re.fullmatch(r"[A-Za-z_]\w*(->|\.)[\w.>\[\]-]+", inside)
        if (whole or place) and len(split_args(inside)) == 1 and " = " not in re.sub(r"\{.*\}", "", inside):
            return s[:i] + inside + s[end + 1:]
    return s


OPS = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%", "band": "&", "bor": "|", "bxor": "^", "shr": ">>", "shl": "<<"}


def operators(s):
    """Helpers that are one operator of C for these widths, whose operands C
    doesn't widen: wrapping and proved ones, and bits. A shift by a written
    amount under the width."""
    for m in re.finditer(r"\bpv_(add|sub|mul|div|mod|band|bor|bxor|shr|shl)(_[pw])?_u(32|64)\(", s):
        op, mode, width = m.groups()
        end = m.end() - 1 + closes(s[m.end() - 1:])
        args = split_args(s[m.end():end])
        if op in ("add", "sub", "mul", "div", "mod") and (not mode or op in ("div", "mod") and mode != "_p"):
            continue
        if op in ("shr", "shl") and not (args[1].isdigit() and int(args[1]) < int(width)):
            continue
        a, b = (x if re.fullmatch(r"[\w.>-]+", x) or closes(x) == len(x) - 1 and x[0] == "(" and not re.match(r"\(\w+( \*)?\)", x) else f"({x})" if not re.fullmatch(r"\w+\(.*\)", x) else x for x in args)
        if a.isdigit() and b.isdigit():
            continue
        # a literal alone would be an `int`
        if a.isdigit():
            a = f"UINT{width}_C({a})" if op in ("shl", "shr") else a
        return f"{s[:m.start()]}({a} {OPS[op]} {b}){s[end + 1:]}"
    return s


def split_args(s):
    out, depth, word = [], 0, ""
    for c in s:
        depth += (c in "([{") - (c in ")]}")
        if c == "," and depth == 0:
            out.append(word.strip())
            word = ""
        else:
            word += c
    return out + [word.strip()]


def show(body, depth=1):
    out = []
    for i, s in enumerate(body):
        pad = "    " * depth
        if isinstance(s, Block):
            if s.head == "else {" and out:
                nested = s.body
                if len(nested) in (1, 2) and isinstance(nested[0], Block) and nested[0].head.startswith("if") and (len(nested) == 1 or isinstance(nested[1], Block) and nested[1].head == "else {"):
                    inner = show(nested, depth)
                    out[-1] += " else " + inner[0].strip()
                    out += inner[1:]
                    continue
                out[-1] += " else {"
            else:
                out.append(pad + s.head)
            if s.head.startswith("switch"):
                for l in show(s.body, depth + 1):
                    out.append(l if re.match(r"\s*(case \w+|default):", l) and l.startswith(pad + "    ") and l[len(pad) + 4] != " " else "    " + l)
            else:
                out += show(s.body, depth + 1)
            out.append(pad + "}")
        else:
            out.append(pad + s)
    return out


# --- the program

class Program:
    def __init__(self, text, names):
        self.names = names
        lines = text.split("\n")
        first = next((i for i, l in enumerate(lines) if re.match(r"(typedef .*pv_[set]\d+;|typedef .* pv_t\d+)", l)), 0)
        self.prologue = lines[:first]
        self.callbacks, self.imports = [], {}
        self.types, self.statics, self.bodies, self.foreign = [], [], {}, []
        i, seen = first, False
        while i < len(lines):
            l = lines[i]
            m = re.match(r"extern .*\b(pv_x\d+)\(.*PV_SYMBOL\((\w+)\);$", l)
            if m:
                self.callbacks.append(l)
                self.imports[m.group(1)] = m.group(2)
                i += 1
                continue
            if re.match(r"static inline .*\bpv_c\d+\(", l):
                # what C calls back: any file may give its address
                l = l[len("static inline "):]
                if l.endswith(";"):
                    self.callbacks.append(l)
                    i += 1
                    continue
            m = re.match(r"static inline (.*?)\b(pv_f(\d+))\((.*)\) \{$", l)
            if m:
                j = lines.index("}", i)
                self.bodies[int(m.group(3))] = (m.group(1).strip(), m.group(4), lines[i + 1:j])
                i, seen = j + 1, True
                continue
            if re.match(r"static inline .*\bpv_f\d+\(.*\);$", l):
                seen = True
            elif l.startswith(("static const pv_t", "static pv_t")) or re.match(r"static (const )?\w+ pv_static", l):
                self.statics.append(l)
            else:
                (self.foreign if seen else self.types).append(l)
            i += 1
        self.choose()

    def choose(self):
        foreign = "\n".join(self.foreign + self.types)
        taken = Names(LIBRARY | {w for w in WORD.findall(foreign + "\n".join(self.prologue)) if not re.match(r"pv_[a-z]+\d", w)})
        global FLOATS
        FLOATS = bool(re.search(r"typedef (float|double) ", foreign))
        self.map = {}
        self.home = {}
        for x, name in self.imports.items():
            self.map[x] = taken.pick("c_" + name)
        for letter, kind in (("s", "structs"), ("e", "enums")):
            for i, d in enumerate(self.names[kind]):
                parts, args = split_generics(d["name"])
                leaf = [w for w in leaves(args)]
                if parts[-1].startswith("("):
                    base = "Tuple_" + "_".join(leaves([d["name"]]) or ["unit"])
                else:
                    base = "_".join([parts[-1]] + leaf)
                alias = re.search(rf"typedef pv_{letter}{i} (?!pv_)(\w+);", foreign)
                self.map[f"pv_{letter}{i}"] = alias.group(1) if alias else taken.pick(base, "_".join(module_of(d["name"])[-1:] + [base]))
                if kind == "structs":
                    fields = Names([])
                    for j, f in enumerate(d["fields"]):
                        self.map[f"pv_m{i}_{j}"] = fields.pick("f" + f if f.isdigit() else f.split("'")[0].lstrip("$"))
        self.links = {}
        for l in self.types:
            m = re.match(r"typedef (?:struct )?(pv_[set]\d+) ?\*? ?(pv_t\d+);$", l)
            if m:
                self.links[m.group(2)] = m.group(1)
        # types: the ones C has a name for by that name
        for l in self.types:
            m = re.match(r"typedef (.*?) ?(pv_t(\d+));$", l)
            if m:
                self.map[m.group(2)] = m.group(1).strip()
        for l in self.types:
            m = re.match(r"struct (pv_a(\d+)) \{ (\S+) \*?data(?:\[(\d+)\])?;", l)
            if m:
                of = re.sub(r"\W+", "_", self.type(m.group(3)).replace("uint", "u").replace("int", "i").replace("_t", "").replace("*", "ptr")).strip("_")
                self.map[m.group(1)] = taken.pick(f"array_{of}_{m.group(4)}" if m.group(4) else f"slice_{of}")
                self.map[f"pv_t{m.group(2)}"] = f"struct {m.group(1)}"
        # functions
        order = sorted(self.bodies)
        for i in order:
            f = self.names["functions"][i]
            parts, args = split_generics(f["name"])
            home = module_of(f["name"])
            self.home[i] = tuple(home)
            of = [snake(p) for p in parts[len(home):-1]]
            last = parts[-1]
            words = [home[-1]] if home and not last.startswith(home[-1]) else []
            words = [w for k, w in enumerate(words + of) if k == 0 or w != (words + of)[k - 1]] + [last]
            leaf = leaves(args)
            ret, params, _ = self.bodies[i]
            first = re.sub(r"\W+", "_", self.type(params.split(" ")[0])).strip("_").replace("uint", "u").replace("int", "i").replace("_t", "")
            base = "_".join(words + leaf)
            self.map[f"pv_f{i}"] = taken.pick(base + ("_inner" if f["export"] else ""), base + "_" + first, "_".join(home[-2:-1] + [base]), "_".join(home[-2:-1] + [base, first]))
        for i in range(len(self.names["functions"])):
            if f"pv_f{i}" in self.map:
                self.map[f"pv_c{i}"] = taken.pick(self.map[f"pv_f{i}"] + "_for_c")
        for i, name in enumerate(self.names["statics"]):
            parts, args = split_generics(name)
            self.map[f"pv_static{i}"] = taken.pick("_".join(snake(p) for p in parts[-2:]))
        # what a local must not hide; a field's name is no such thing
        public = set(re.findall(r"\b(\w+)\(", foreign)) | set(re.findall(r"typedef [^;{]*?(\w+);", foreign))
        self.globals = KEYWORDS | public | {v for k, v in self.map.items() if not k.startswith("pv_m")} | set(re.findall(r"#define (\w+)|^typedef .*?(\w+);", "\n".join(self.prologue), re.M) and [a or b for a, b in re.findall(r"#define (\w+)|^typedef .*?(\w+);", "\n".join(self.prologue), re.M)])
        self.short = {}
        for i in sorted(self.bodies):
            if self.names["functions"][i]["name"].startswith("std::prim::"):
                _, _, body = self.raw(i)
                m = len(body) == 1 and isinstance(body[0], str) and re.match(r"return (.*);$", body[0])
                numbers = re.findall(r"(pv_l\d+)(?:,|$)", self.bodies[i][1])
                if m and all(m.group(1).count(n) and len(re.findall(rf"\b{n}\b", m.group(1))) == 1 for n in numbers):
                    self.short[i] = (m.group(1), numbers, self.bodies[i][0])

    def type(self, t):
        for _ in range(40):
            new = WORD.sub(lambda m: self.map.get(m.group(0), m.group(0)), t)
            if new == t:
                break
            t = new
        return re.sub(r"\bstruct (?=slice_|array_)", "", t).replace("* *", "**")

    def rename(self, s, local={}):
        # `const T` of a pointer type is a pointer that doesn't change
        s = re.sub(r"\bconst (pv_t\d+)\b", lambda m: self.type(m.group(1)) + " const" if self.type(m.group(1)).endswith("*") else "const " + m.group(1), s)
        s = WORD.sub(lambda m: local.get(m.group(0)) or (self.type(m.group(0)) if m.group(0) in self.map else m.group(0)), s)
        return s

    def tagged(self, m):
        t = m.group(1)
        while t in self.links:
            t = self.links[t]
        return f"({m.group(1)}){{.tag = {self.variant(t, m.group(2))}" if t.startswith("pv_e") else m.group(0)

    def inline(self, s):
        """A primitive's own function, such as `wrapping_add`, by what it does."""
        while True:
            for m in re.finditer(r"\bpv_f(\d+)\(", s):
                known = self.short.get(int(m.group(1)))
                if known:
                    break
            else:
                return s
            value, names, ret = known
            end = m.end() - 1 + closes(s[m.end() - 1:])
            args = dict(zip(names, split_args(s[m.end():end])))
            value = re.sub(r"\bpv_l\d+\b", lambda w: wrapped(args[w.group(0)]), value)
            small = re.match(r"u?int(8|16)_t", self.type(ret))
            s = f"{s[:m.start()]}({'(' + ret + ')' if small and not value.startswith('(' + ret + ')') else ''}{wrapped(value)}){s[end + 1:]}"

    def cases(self, body, types):
        """`case 0:` as `case Option_u8_None:`."""
        for s in body:
            if not isinstance(s, Block):
                continue
            self.cases(s.body, types)
            m = re.match(r"switch \(\(*(\*?)(pv_l\d+)\)*\.tag\) \{$", s.head)
            t = m and (types.get(m.group(2)) or self.param.get(m.group(2)))
            while t in self.links:
                t = self.links[t]
            if t and t.startswith("pv_e"):
                s.body = [re.sub(r"^case (\d+):", lambda k: f"case {self.variant(t, k.group(1))}:", b) if isinstance(b, str) else b for b in s.body]

    def variant(self, e, v):
        return f"{self.map[e]}_{self.names['enums'][int(e[4:])]['variants'][int(v)]}"

    def raw(self, i):
        ret, params, lines = self.bodies[i]
        self.param = {b: a for a, b in re.findall(r"(pv_t\d+)[ *]*(pv_l\d+)", params)}
        lines = [re.sub(r"\((pv_t\d+|pv_e\d+)\)\{\.tag = UINT32_C\((\d+)\)", self.tagged, l) for l in lines]
        types, code = {}, []
        scopes, seen = [{}], collections.Counter()
        for l in lines:
            # the backend's own names, which it gives again in another block
            if l.strip().startswith("}"):
                scopes.pop()
            m = re.match(r"\s*(?:pv_t\d+) (pv_(?:arg|case)\d+) = ", l)
            if m:
                seen[m.group(1)] += 1
                scopes[-1][m.group(1)] = f"{m.group(1)}{'7' * seen[m.group(1)]}" if seen[m.group(1)] > 1 else m.group(1)
            l = re.sub(r"\bpv_(arg|case)\d+\b", lambda k: next(s[k.group(0)] for s in reversed(scopes) if k.group(0) in s), l)
            if l.endswith("{"):
                scopes.append({})
            m = re.match(r"\s*(pv_t\d+) (pv_l\d+);$", l)
            if m:
                types[m.group(2)] = m.group(1)
            elif "(void)sizeof(" not in l:
                # what the backend names itself is a local like the others
                l = re.sub(r"\bpv_case(\d+)\b", r"pv_l9\g<1>0009", re.sub(r"\bpv_arg(\d+)\b", r"pv_l9\g<1>0008", l))
                m = re.match(r"\s*(pv_t\d+) (pv_l\d+) = ", l)
                if m:
                    assert m.group(2) not in types, "a name twice"
                    types[m.group(2)] = m.group(1)
                    l = l[m.start(2):]
                code.append(l)
        if len(code) > 1 and "core function reached its end" in code[-1]:
            code.pop() if ends(loops(parse(code[:-1]))) else None
        body = parse([self.inline(l) for l in code])
        joined = "\n".join(code)
        escaped = set(re.findall(r"&\(*(pv_l\d+)\b", joined))
        count = collections.Counter(re.findall(r"pv_l\d+", joined))
        body = loops(body)
        listed = list(self.names["functions"][i]["locals"])
        made = {}

        def name(local, new=None):
            n = int(local[4:])
            if new:
                made[n] = new
            return made.get(n) or (listed[n] if n < len(listed) else "$")

        self.called = name
        small = lambda t: re.match(r"u?int(8|16)_t$", self.type(t))
        for _ in range(4):
            body = flatten(labels(body))
            body = copies(body, count, escaped, re.findall(r"pv_l\d+", params), name)
            count = collections.Counter(re.findall(r"pv_l\d+", "\n".join(text_of(s) for s in each(body))))
            unused(body, count)
            fold(body, count, escaped, types, small)
            body = whiles(merge(labels(body)))
        self.cases(body, types)
        if body and body[-1] == "return;":
            body.pop()
        named = set(WORD.findall("\n".join(text_of(s) for s in each(body))))
        types = {k: v for k, v in types.items() if k in named}
        declare(body, types, escaped)
        return ret, params, [f"{v} {k};" for k, v in types.items()] + body

    def function(self, i):
        ret, params, body = self.raw(i)
        # names
        local, used = {}, Names(self.globals)
        listed = {n: self.called(f"pv_l{n}") for n in {int(n) for n in re.findall(r"pv_l(\d+)", params + "\n".join(text_of(s) for s in each(body)))}}
        numbers = sorted({int(n) for n in re.findall(r"pv_l(\d+)", params + "\n".join(text_of(s) for s in each(body)))})
        source = [n for n in numbers if not listed[n].startswith("$")]
        for n in source + [n for n in numbers if n not in source]:
            name = listed[n].split("'")[0]
            local[f"pv_l{n}"] = used.pick("t" if name.startswith("$") else name)

        def finish(body):
            for k, s in enumerate(body):
                if isinstance(s, Block):
                    s.head = tidy(self.rename(s.head, local))
                    finish(s.body)
                else:
                    body[k] = tidy(self.rename(s, local))

        finish(body)
        params = re.sub(r" \* ", " *", self.rename(params, local))
        head = f"{self.rename(ret)} {self.map[f'pv_f{i}']}({params})"
        return re.sub(r"\* (?=\w)", "*", head), show(body)


def comments(folder, names):
    """What stands above each function in the sources: `path::name` to lines."""
    out = {}
    for d, _, files in os.walk(folder):
        for f in files:
            if not f.endswith(".prvb"):
                continue
            lines = open(f"{d}/{f}").read().split("\n")
            for i, l in enumerate(lines):
                m = re.match(r"\s*(?:pub(?:\([a-z]+\))? )?(?:extern )?fn (\w+)", l)
                if not m:
                    continue
                j = i
                while j and re.match(r"\s*(//|#\[)", lines[j - 1]):
                    j -= 1
                text = [re.sub(r"^\s*///? ?", "", x) for x in lines[j:i] if "//" in x]
                head, k = l, i
                while "{" not in lines[k] and k + 1 < len(lines):
                    k += 1
                    head += " " + lines[k].strip()
                for word, title in (("needs", "Needs"), ("gives", "Gives")):
                    at = re.search(rf"\b{word}\(", head)
                    if at:
                        clause = split_args(head[at.end():at.end() - 1 + closes(head[at.end() - 1:])])
                        text += [f"{title}: {c[2:-1]}" for c in clause if c.startswith("@(")]
                module = os.path.splitext(f)[0]
                out[(module, m.group(1))] = text
    return out


def spelled(l):
    """The text that a list of bytes is, as a comment."""
    m = re.search(r"\{ \.data = \{((?:UINT8_C\(\d+\)(?:, )?)+)\} \}", l)
    text = m and bytes(int(n) for n in re.findall(r"\((\d+)\)", m.group(1)))
    return f' /* "{text.decode()}" */' if text and all(32 <= b < 127 for b in text) and b"*/" not in text else ""


def write(program, out, package=None):
    docs = comments(package, program.names) if package else {}
    files = collections.defaultdict(list)
    protos = collections.defaultdict(list)
    used = collections.defaultdict(set)
    for i in sorted(program.bodies):
        for l in program.bodies[i][2]:
            for m in re.findall(r"pv_f(\d+)", l):
                used[int(m)].add(program.home[i])
    foreign = "\n".join(program.foreign)
    for m in re.findall(r"pv_f(\d+)", foreign + "\n".join(program.statics)):
        used[int(m)].add("foreign")
    own = lambda home: bool(home) and home[0] not in ("std", "foundation")
    for i in sorted(program.bodies):
        head, body = program.function(i)
        home = program.home[i]
        parts, _ = split_generics(program.names["functions"][i]["name"])
        doc = docs.get((home[-1] if home else "", parts[-1]), []) if own(home) else []
        exported = program.names["functions"][i]["export"]
        above = ["/* " + "\n   ".join(x.replace("*/", "* /") for x in doc) + " */"] if doc else []
        if own(home):
            shared = exported or parts[-1] == "main" or used[i] - {home}
            files[home] += above + [("" if shared else "static ") + head + " {"] + body + ["}", ""]
            protos[home if shared else (home, "own")].append(("" if shared else "static ") + head + ";")
        else:
            files["std"] += [f"/* {program.names['functions'][i]['name'].split('#')[0]} */"] if "impl#" not in program.names["functions"][i]["name"] else []
            files["std"] += ["static inline " + head + " {"] + body + ["}", ""]
            protos["std"].append("static inline " + head + ";")
    os.makedirs(out, exist_ok=True)

    def put(name, text):
        path = f"{out}/{name}"
        os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w").write(re.sub(r"\n{3,}", "\n\n", text) + "\n")

    guard = lambda name, text: f"#pragma once\n{text}"
    put("proverb.h", guard("proverb", "\n".join(program.prologue)))
    types = []
    for l in program.types:
        if re.match(r"typedef .*?pv_t\d+;$", l) or re.search(r"\b(SizeOf|void)\b.*_Static", l):
            continue
        m = re.match(r"struct (pv_a\d+) (\{.*\});$", l)
        if m:
            types.append(program.rename(f"struct {m.group(1)} {m.group(2)};"))
            continue
        m = re.match(r"typedef pv_[se]\d+ (\w+);$", l)
        if m and m.group(1) in program.map.values():
            continue
        types.append(re.sub(r"\* (?=\w)", "*", program.rename(l)))
    forward = []
    tags = [f"enum {{ {', '.join(program.variant(f'pv_e{i}', v) for v in range(len(e['variants'])))} }};" for i, e in enumerate(program.names["enums"]) if e["internal"] and e["variants"]]
    for l in program.types:
        m = re.match(r"struct (pv_a\d+) ", l)
        if m:
            n = program.map[m.group(1)]
            forward.append(f"typedef struct {n} {n};")
    put("types.h", guard("types", '#include "proverb.h"\n' + "\n".join(forward + types + tags)))
    # a static lives in one file, and the others see it from `std.h`
    defined = {re.search(r"pv_static\d+", l).group(0) for l in program.statics if " = " in l}
    declared, values = [], []
    for l in program.statics:
        l, name = l[len("static "):], re.search(r"pv_static\d+", l).group(0)
        if " = " not in l:
            declared.append("extern " + program.rename(l))
        if " = " in l or name not in defined:
            values.append(tidy(program.rename(l)) + spelled(l))
    outside = [p for i in sorted(program.bodies) if own(program.home[i]) and used[i] - {program.home[i]} for p in protos[program.home[i]] if f" *{program.map[f'pv_f{i}']}(".replace(' *', '') in p]
    std = ['#include "types.h"'] + [program.rename(l, {f'pv_l{k}': f'a{k}' for k in range(99)}) for l in program.callbacks] + sorted(set(outside)) + protos["std"] + [""] + files.pop("std", [])
    shared = [h for h in protos if isinstance(h, tuple) and h and h[1:] != ("own",) and own(h)]
    names = {h: "/".join(h[1:] or h) for h in list(files) if own(h)}
    std[1:1] = declared
    put("std.h", guard("std", "\n".join(std)))
    for h, name in names.items():
        put(name + ".h", guard(name, f'#include "{"../" * name.count("/")}std.h"\n\n' + "\n".join(protos[h])))
        text = "\n".join(files[h])
        needs = [o for o in names.values() if o != name and any(re.search(rf"\b{re.escape(p.split('(')[0].split(' ')[-1].lstrip('*'))}\b", text) for p in protos[[k for k, v in names.items() if v == o][0]])]
        up = "../" * name.count("/")
        put(name + ".c", f'#include "{name.split("/")[-1]}.h"\n' + "".join(f'#include "{up}{n}.h"\n' for n in needs) + "\n" + "\n".join(protos.get((h, "own"), [])) + "\n\n" + text)
    export = "\n".join(re.sub(r"\* (?=\w)", "*", program.rename(l, {f"pv_l{k}": f"a{k}" for k in range(99)})) for l in program.foreign)
    export = re.sub(r"\bpv_l(\d+)_(\w+)", r"a\1_\2", export)
    put("exports.c", '#include "std.h"\n' + "".join(f'#include "{n}.h"\n' for n in names.values()) + "\n".join(values) + "\n" + export)
    return names


if __name__ == "__main__":
    program = Program(open(sys.argv[1]).read(), json.load(open(sys.argv[2])))
    write(program, sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else None)
