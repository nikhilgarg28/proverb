#!/usr/bin/env python3
"""Turn `let r = x.lend();` into `using x.lend() as r { the rest of the block }`.

The spike's stand-in for a parser change. A `.lend()` or `.lend_mut()` in any
other place is given a name in a `let` before its statement, as `&x` in a call
would be. Usage: desugar.py IN > OUT
"""
import re
import sys

LEND = re.compile(r"\.lend(_mut)?\(\)")
# what comes before the brace of a struct literal
LITERAL = re.compile(r"[=(,]\s*[A-Z]\w*\s*\Z")
OPEN, CLOSE = "([{", ")]}"


def statement_start(s, at):
    """Where the statement around `at` starts, in its innermost block."""
    depth, i = 0, at
    while i > 0:
        c = s[i - 1]
        if c in ")]":
            depth += 1
        elif c in "([":
            depth -= 1
        elif c == "}" and depth <= 0:
            return i
        elif c == "{" and LITERAL.search(s, 0, i - 1):
            depth = 0
        elif c in "{;" and depth <= 0:
            return i
        i -= 1
    return 0


def block_end(s, at):
    """The closing brace of the block that `at` is in."""
    depth = 0
    for i in range(at, len(s)):
        if s[i] in OPEN:
            depth += 1
        elif s[i] in CLOSE:
            if depth == 0:
                return i
            depth -= 1
    raise SystemExit("unclosed block")


def receiver_start(s, at):
    """Where the place before `.lend()` starts."""
    i, depth = at, 0
    while i > 0:
        c = s[i - 1]
        if c in ")]":
            depth += 1
        elif c in "([":
            if depth == 0:
                return i
            depth -= 1
        elif depth == 0 and not (c.isalnum() or c in "_.*:"):
            return i
        i -= 1
    return 0


def desugar(s):
    made = 0
    at = 0
    while m := LEND.search(s, at):
        start = statement_start(s, m.start())
        head = s[start : m.end()]
        if re.match(r"\s*using\b", head):
            at = m.end()
            continue
        let = re.match(r"\s*let\s+((?:mut\s+)?\w+)\s*=\s*", head)
        first = receiver_start(s, m.start())
        if let and start + let.end() == first and s[m.end()] == ";":
            name, rest = let.group(1), m.end() + 1
            end = block_end(s, rest)
            new = f"\nusing {s[first:m.end()]} as {name} {{"
            s = s[:start] + new + s[rest:end] + "}" + s[end:]
            at = start + len(new)
        else:
            made += 1
            name = f"lent{made}"
            new = f"\nlet {name} = {s[first:m.end()]};"
            s = s[:start] + new + s[start:first] + name + s[m.end() :]
            at = start
    return s


if __name__ == "__main__":
    print(desugar(open(sys.argv[1]).read()), end="")
