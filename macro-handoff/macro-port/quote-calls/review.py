"""Reviewed expectations. Never learn a reason or location from a new build.
The ordinals are over the immutable, hash-checked RFC manifest. Each row fixes
a diagnostic, a source position, a token and the relevant title or primary label.
Unlisted rejections are *not* counted until somebody reviews a proper repair.
"""
from migrate import corpus
table = """0 P0206 2 87 + `+` is not defined for `Expr<u32>`
2 P0100 4 27 tmp nothing named `tmp` is in scope
4 P0200 4 25 true expected `i64`, found `bool`
5 P0271 2 23 ConstArray `ConstArray` is a sequence available during macro evaluation
7 P0100 3 5 f.name cannot change the input function
9 P0272 8 33 x this macro has no options parameter
10 P0200 4 47 e expected `Expr<i64>`, found `Expr<OpaqueIndex>`
14 P0020 9 3 traced unknown attribute `traced`
16 P0100 3 16 f.body.source a function generator cannot inspect the implementation
26 P0271 4 29 slot a macro helper can only run while computing code
29 P0271 4 27 with a macro helper can only run while computing code
30 P0271 4 39 with a macro helper can only run while computing code
35 P0203 2 43 typed has no method `typed`
36 P0271 4 77 one a template of a declaring macro contains no use of a macro
42 P0271 6 8 Describe only the package of `Describe` may register its derive macro
55 P0272 8 28 leak! variable t is outside the scope of its declaration
58 P0203 2 46 operands `Expr<i64>` has no field `operands`
59 P0203 2 51 ty has no field `ty`
61 P0271 4 47 impl an expression macro declares no implementation
62 P0100 8 15 one generation refused
73 P0200 2 71 true expected `u64`, found `bool`
75 P0010 2 63 ` an expression `$if` needs an else branch
76 P0214 2 39 `$match `2` is not matched by the `match` on `u32`
83 P0100 3 34 f.body a function generator cannot inspect the implementation
84 P0100 6 19 one() @expected a function path
89 P0100 2 47 f cannot return the input function
90 P0100 6 19 ident @expected a runtime function
92 P0100 2 30 f: @function declarations are read-only
93 P0101 6 1 forward! `one` is already declared
94 P0100 7 19 other @this function is generated in the same package
96 P0100 3 38 f.arguments @arguments used outside the matching signature
102 P0310 12 44 spend(t) this value is no longer available on every path
106 P0100 9 35 n nothing named `n` is in scope
111 P0274 4 31 square `square` is a macro and cannot be used as a value
112 P0271 4 53 count `count` runs code
118 P0103 1 10 checked cannot resolve `checked` in this import
120 P0219 9 10 accessors @with_a_b is generated twice
121 P0200 9 36 true expected `u8`, found `bool`
123 P0271 8 10 dashed @get-x is not an identifier
128 P0200 3 26 false expected `u32`, found `bool`
142 P0200 4 47 _ a hole can only stand for a proof
143 P0310 9 32 spend(t) this value is no longer available on every path
156 P0271 2 26 Expr the result of a macro needs a named expression type
163 P0271 2 57 n `n` stands for code
164 P0271 2 60 $v write `v`
150 P0271 5 33 f.require() give `require` a static FieldOf target
154 P0271 22 20 tag field `tag` requires `Same`
168 P0271 4 10 `$e bind the template with a `let` that states its type
169 P0273 3 14 break `break` would leave the template
170 P0010 2 32 struct expected an expression, found `struct`
173 P0271 1 34 `1u32` a template produces code
176 P0273 3 25 return `return` would leave the template
177 P0273 3 6 $a? `?` would leave the template
178 P0103 1 26 Code a template category is not renamed in an import
180 P0272 3 13 `u32` this template needs a type
182 P0271 4 41 clock a macro cannot call the trusted function `clock`
183 P0271 8 1 derive `Describe` already has a derive macro
184 P0101 5 18 view_b `PView` is already declared
191 P0272 6 17 forever! the macro exceeded its call depth limit
197 P0272 2 14 ..xs expected a final positional macro parameter
201 P0272 4 9 square! expected a type macro"""
def reviewed():
    rows={}
    for row in table.splitlines():
        i,code,line,col,anchor,message=row.split(' ',5)
        key=corpus[int(i)].name
        assert key.endswith(".reject.json") and key not in rows
        rows[key]=dict(code=code,line=int(line),col=int(col),token=anchor,
                       field="label" if message.startswith("@") else "title",
                       contains=message.removeprefix("@"))
    rows["requirement-unmet.reject.json"].update(producer="same",request="21 | #[derive(Same)]\n   |          ---- requested here")
    return rows

