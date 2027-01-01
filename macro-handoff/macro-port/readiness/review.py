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
44 P0271 7 18 true arguments of a macro in a derive list are written key = value
52 P0271 16 55 x a skipped field is not renamed
161 P0203 16 25 get_secret P has no method get_secret
54 P0271 9 8 Unit nonempty needs at least one field
55 P0272 8 28 leak! variable t is outside the scope of its declaration
58 P0203 2 46 operands `Expr<i64>` has no field `operands`
59 P0203 2 51 ty has no field `ty`
61 P0271 4 47 impl an expression macro declares no implementation
62 P0100 8 15 one generation refused
65 P0271 5 44 $me.$f is moved twice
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
152 P0272 16 31 true join shows each argument
154 P0271 22 20 tag field `tag` requires `Same`
51 P0200 3 37 Err expected Impl<S>, found Result
172 P0271 3 8 `impl @name the template with a typed `let`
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
133 P0271 7 10 getters option upper is not given
134 P0271 12 24 header_slots() an argument of a macro does not use size_of
135 P0271 10 24 size_of<Header>() an argument of a macro does not use size_of
43 P0271 6 23 describe describe does not give Impl<S: Describe>
45 P0271 10 10 Describe Describe is derived for a struct
193 P0100 4 49 other other is not in scope
195 P0272 4 38 $n n is placed where it is not declared
196 P0200 4 29 $other other has type u32 and is declared as P
130 P0271 3 10 Describe Describe cannot be derived
138 P0271 4 35 o Opts is not Literal
145 P0271 7 17 Limits the options of limits are given by name
191 P0272 6 17 forever! the macro exceeded its call depth limit
192 P0271 7 18 prefx Opts has no field prefx
197 P0272 2 14 ..xs expected a final positional macro parameter
201 P0272 4 9 square! expected a type macro
82 P0020 9 3 wrap use a function generator at module scope
115 P0010 3 5 macro a macro is declared at the top level of a module
116 P0010 2 27 macro a template cannot declare a macro
12 P0101 4 51 Rename user_id already has a Rename
67 P0010 2 61 $for $for stands only where code repeats
113 P0272 2 32 Name no use form takes
158 P0271 5 26 $fs Fields cannot be placed where statements are expected
198 P0272 2 18 Vec<u32, a macro parameter cannot have type Vec<u32>
199 P0210 3 5 s.name name of a declaration cannot be assigned
117 P0020 3 14 builder @an attribute on a field is #[attr(..)]"""
def reviewed():
    rows={}
    for row in table.splitlines():
        i,code,line,col,anchor,message=row.split(' ',5)
        key=corpus[int(i)].name
        assert key.endswith(".reject.json") and key not in rows
        rows[key]=dict(code=code,line=int(line),col=int(col),token=anchor,
                       field="label" if message.startswith("@") else "title",
                       contains=message.removeprefix("@"))
    # A plain loop discards this expression. Its opening delimiter is
    # the first token without a category, before any quoted item.
    rows["fill-plain-for-places-nothing.reject.json"]=dict(
        code="P0010",line=3,col=25,token=chr(96),field="title",
        contains="a template here needs a written type",
        exact_title="a template here needs a written type")
    # A generic parameter cannot provide an explicit witness target.
    # A nested witness is invalid at the inner type itself.
    rows["require-generic-target.reject.json"]=dict(
        code="P0271",line=7,col=38,token="f.require()",field="title",
        contains="no type says what is required",exact_title="no type says what is required")
    rows["requirement-as-test.reject.json"]=dict(
        code="P0271",line=7,col=23,token="Some<",field="label",
        contains="require gives a field",required_title="a static witness cannot be nested in a type argument")
    rows["type-as-expression.reject.json"]=dict(
        code="P0271",line=2,col=72,token="s.ty",field="title",
        contains="a Type cannot be placed where an expression is expected",
        exact_title="a Type cannot be placed where an expression is expected")
    # macro.error locates Error::at(subject, ...) on the subject and
    # supplies the producer and request separately.
    rows["error-at-field.reject.json"].update(producer="serial",action="rejected",exact_title="a skipped field is not renamed",request="15 | #[derive(serial)]\n   |          ------ requested here")
    rows["skipped-member-absent.reject.json"].update(exact_title="`P` has no method `get_secret`")
    rows["error-returned.reject.json"].update(producer="nonempty",action="rejected",exact_title="nonempty needs at least one field",request="8 | #[derive(nonempty)]\n  |          -------- requested here")
    rows["field-used-twice.reject.json"].update(exact_title="field `$me.$f` is moved twice")
    rows["requirement-message.reject.json"].update(exact_title="argument requires `Show`: join shows each argument")
    rows["requirement-unmet.reject.json"].update(producer="same",request="21 | #[derive(Same)]\n   |          ---- requested here")
    rows["function-attribute.reject.json"].update(field="help",title="unknown attribute `wrap`")
    # The migrated source uses the allocator argument required by current Proverb.
    # Keep the paper reason pinned as well and require the entire current title.
    rows["vec-parameter.reject.json"].update(exact_title="a macro parameter cannot have type Vec<u32, Malloc>")
    # Ordinary mismatch formatting quotes both types and prints the
    # complete inferred Result, including the unconstrained success slot.
    rows["err-without-result.reject.json"].update(exact_title="expected `Impl<S>`, found `Result<_, Error>`")
    # Keep the exact current diagnostics for ordinary name resolution,
    # lexical scope and type checking. The fixed method is checked once
    # under abstract S at $other, before the subject P is substituted.
    rows["derive-macro-wrong-result.reject.json"].update(exact_title="`describe` does not give `Impl<S: Describe>`")
    rows["unshared-name.reject.json"].update(exact_title="nothing named `other` is in scope")
    rows["var-never-declared.reject.json"].update(exact_title="variable n is outside the scope of its declaration")
    rows["var-wrong-type.reject.json"].update(exact_title="expected `S`, found `u32`")
    # Derive sites point to the macro identifier, not the subject or
    # the written declaration. Require the entire diagnostic title.
    rows["collides-with-written.reject.json"]=dict(
        code="P0101",line=16,col=10,token="builder",field="title",
        contains="PBuilder is already declared",exact_title="`PBuilder` is already declared")
    rows["wrong-subject.reject.json"]=dict(
        code="P0100",line=14,col=10,token="builder",field="title",
        contains="builder applies to a struct",exact_title="builder applies to a struct")
    rows["generated-not-returned.reject.json"]=dict(
        code="P0100",line=10,col=9,token="PView",field="title",
        contains="nothing named `PView`",exact_title="nothing named `PView` is in scope")
    # Only Self's declared evidence is available when a template is checked.
    # Keep the paper wording in the label and require the generic method error.
    rows["chosen-trait-member.reject.json"]=dict(
        code="P0203",line=4,col=54,token="tag",field="label",
        contains="nothing the macro names gives tag",
        required_title="no declared bound of `Self` supplies the method `tag`")
    rows["chosen-derive-no-parameter.reject.json"]=dict(
        code="P0100",line=4,col=15,token="derive(Clone)",field="title",
        contains="view takes no derives",exact_title="view takes no derives")
    rows["wrong-sequence.reject.json"]=dict(
        code="P0010",line=4,col=14,token="let",field="title",
        contains="expected a match arm in this template",
        exact_title="expected a match arm in this template, found `let`")
    rows["derived-model-by-hand.reject.json"]=dict(
        code="P0223",line=9,col=6,token="DerivedModel",field="title",
        contains="DerivedModel",exact_title="`DerivedModel` is derived, not implemented")
    rows["derived-model-not-required.reject.json"]=dict(
        code="P0271",line=51,col=44,token="unfold!",field="title",
        contains="DerivedModel",exact_title="opening the subject's model requires `DerivedModel`")
    rows["derived-model-written.reject.json"]=dict(
        code="P0271",line=64,col=10,token="Same",field="title",
        contains="Meters does not have the derived model",exact_title="Meters does not have the derived model")
    rows["proof-left-to-search.reject.json"]=dict(
        code="P0271",line=51,col=13,token="$value",field="title",
        contains="the template leaves this proof to be found",exact_title="the template leaves this proof to be found")
    # Landed diagnostics distinguish a missing bound from a missing
    # method on a concrete type, and point to the out-of-scope use.
    rows["fill-for-member-unrequired.reject.json"]=dict(
        code="P0203",line=3,col=110,token="len",field="title",
        contains="no method named `len`",exact_title="no declared bound of `field type of f` supplies the method `len`")
    rows["fill-for-name-after.reject.json"]=dict(
        code="P0100",line=3,col=88,token="seen",field="title",
        contains="no variable named `seen`",exact_title="nothing named `seen` is in scope")
    rows["member-without-requirement.reject.json"]=dict(
        code="P0203",line=6,col=70,token="len",field="title",
        contains="nothing required of the field's type gives len",
        exact_title="no declared bound of `field type of f` supplies the method `len`")
    rows["text-looks-up-member.reject.json"]=dict(
        code="P0271",line=5,col=52,token="$(f.name)",field="title",
        contains="text introduces a name and does not look one up",
        exact_title="text introduces a name and does not look one up")
    for case,producer,name in [("needs-own-output","selfish","PExtra"),("needs-each-other","first","BSecond")]:
        reason=f"names {name}, which a macro generates"
        rows[case+".reject.json"]=dict(
            code="P0100",line=3,col=16,token=name,field="title",
            contains=reason,exact_title=producer+" "+reason)
    rows["function-contract-broken.reject.json"]=dict(
        code="P0312",line=7,col=1,token='forward!("other", id);',field="title",
        contains="postcondition",exact_title="cannot prove the function's guarantee at this return")
    rows["bound-missing.reject.json"]=dict(
        code="P0271",line=21,col=18,token="inner",field="title",
        contains="T does not implement Same",exact_title="T does not implement Same",
        producer="same",request="20 | #[derive(Same)]\n   |          ---- requested here")
    rows["composed-error-propagated.reject.json"]=dict(
        code="P0271",line=14,col=8,token="Unit",field="title",
        contains="nonempty needs at least one field",exact_title="nonempty needs at least one field",
        producer="both",action="rejected",request="13 | #[derive(both)]\n   |          ---- requested here")
    rows["type-compared.reject.json"]=dict(
        code="P0206",line=5,col=14,token="==",field="title",
        contains="types cannot be compared",exact_title="types cannot be compared")
    rows["type-decides-member.reject.json"]=dict(
        code="P0206",line=6,col=17,token="==",field="title",
        contains="types cannot be compared",exact_title="types cannot be compared")
    # These arguments denote the macro's own type binder. The repair
    # replaces only the call with 1usize and keeps the generated constant.
    for name,line,col in [("computed",4,21),("through-generic-helper",6,16)]:
        rows[f"type-param-{name}.reject.json"]=dict(
            code="P0271",line=line,col=col,token="S",field="title",
            contains="computes with the type parameter `S`",
            exact_title="this call computes with the type parameter `S`")
    # RFC 0016 macro.derive.generated. Both errors belong on the
    # caller's nested trait. Each repair removes just the extra choice.
    rows["chosen-derive-duplicate.reject.json"]=dict(
        code="P0100",line=14,col=25,token="Clone",field="title",
        contains="builder already derives Clone for RequestBuilder",
        exact_title="builder already derives Clone for RequestBuilder")
    rows["chosen-derive-unmet.reject.json"]=dict(
        code="P0271",line=31,col=25,token="Same",field="title",
        contains="Option<u32> does not implement Same",
        exact_title="Option<u32> does not implement Same")
    # The owner mismatch is known only when copy_view is applied to P.
    # The repaired parameter uses the input type, preserving the same field.
    rows["field-of-other-type.reject.json"]=dict(
        code="P0271",line=11,col=10,token="copy_view",field="title",
        contains="x is a field of P, not of PView",
        exact_title="x is a field of P, not of PView")
    # macro.fn.tier forbids reading the generated type in fresh's
    # signature. Report the dependency at that type, independent of
    # how many producers reach the helper.
    rows["needs-generated-name.reject.json"]=dict(
        code="P0271",line=17,col=15,token="OptsBuilder",field="label",
        contains="names OptsBuilder, which a macro generates",
        required_title="a declaring macro depends on a generated name in this package")
    # The generated field has no source token in the caller. Require the
    # invocation together with its actual generated owner and field.
    rows["composed-requirement-unmet.reject.json"]=dict(
        code="P0271",line=30,col=10,token="mirror",field="title",
        contains="Opaque does not implement Same",
        exact_title="Opaque does not implement Same",
        required_label="field `tag` of `PMirror` requires `Same`")
    return rows

def pending_controls():
    return {"const-param-names-generic.reject.json": dict(
        code="P0271",line=2,col=42,token="S",field="title",
        contains="names a generic parameter",
        exact_title="this constant parameter type names a generic parameter")}

