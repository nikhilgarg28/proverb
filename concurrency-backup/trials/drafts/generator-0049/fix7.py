import textwrap,re
P='/home/user/rfc0049/spec/49-proposed-drop-contracts.md'
s=open(P).read()
def norm(x): return re.sub(r'\s+',' ',x).strip()
def sub(old,new):
    """replace inside one paragraph or list item, rewrapping it"""
    global s
    blocks=re.split(r'(\n\n|\n(?=- |\| |r\[))',s)
    hit=[i for i,b in enumerate(blocks) if norm(old) in norm(b)]
    assert len(hit)==1,(len(hit),old)
    i=hit[0]; b=blocks[i]; lead=''
    if b.startswith('| '): blocks[i]=norm(b).replace(norm(old),norm(new)); s=''.join(blocks); return
    m=re.match(r'(r\[[^\]]*\]\n)',b)
    if m: lead=m.group(1); b=b[len(lead):]
    t=norm(b).replace(norm(old),norm(new))
    item=t.startswith('- ')
    blocks[i]=lead+textwrap.fill(t,79,subsequent_indent='  ' if item else '',break_long_words=False,break_on_hyphens=False)
    s=''.join(blocks)
def after(anchor,new):
    global s
    assert s.count(anchor)==1,anchor; s=s.replace(anchor,anchor+new)

# 1 what a function gives is kept
i=s.index('r[values.drop.before-gives]'); j=s.index('r[values.drop.discard]')
def fill(t): return '\n\n'.join(textwrap.fill(norm(p),79,break_long_words=False,break_on_hyphens=False) for p in t.strip().split('\n\n'))+'\n\n'
s=s[:i]+'r[values.drop.before-gives]\n'+fill("""
Where a function returns, at the end of its body or at a `return`, the entries of its `gives` block that
are not written out are looked for first, among what is in scope there. What an entry finds is *kept*: it is
not dropped, the drops may still borrow it, and the function gives it in the state in which they leave it.
Then the function's parameters and locals are dropped, as `values.drop.order` says. An entry that has found
nothing takes a permission of its type that one of these drops gives, the one given last if there are more. That
one is kept from then on too. The proofs of the block are found last, and the remaining permissions are let go.

An entry that is written out is a value that has been moved before the drops, like the function's result. So
they do not find it. This rule holds of a written `drop` too: the fields that it leaves are dropped before
its own `gives` is complete.
""")+s[j:]
sub("At the end of a scope everything else in it is dropped first.","At the end of a scope everything else in it is dropped first, but for what the function gives (`values.drop.before-gives`).")
# 2 own drop in generic code
sub("says what it takes to drop the fields one by one, and adds nothing to that.","says what it takes to drop the fields one by one, and adds nothing to that.")
after("""means its own `drop`. The exceptions are the bound `Drop` and the question
whether a value may be let go.
""","""
Whether a type has a `drop` of its own is asked at the types as they are where
the code is checked. Under a parameter marked `T: ?Discard` without a bound
`Drop`, the `drop` of `Vec<T, A>` does not apply. There a function of `Vec`'s
module may take the vector apart, and it may do so whatever `T` is at a call.
That is how `deinit` and `into_parts` end a container without its `drop`.
""")
sub("So no value is let go without the `drop` that its declaration writes.","So wherever a value is let go implicitly, the `drop` that its declaration writes is called. Only code that takes the value apart ends it without (`values.drop.contract`).")
# 3 Merged is unsized
sub("""No value of the type `Merged<A, B>` is ever made. A parameter may borrow it, as an entry may ([fn.contract.sugar](135-proposed-contracts-as-parameters.md)), and it may be given for a type parameter. It is not the type of a field, a local or a result, or of a parameter or an entry taken by value.""",
"""No value of the type `Merged<A, B>` is ever made. It is an unsized type, as `str` is, and so is a tuple with a component of an unsized type. A parameter may borrow it, as an entry may ([fn.contract.sugar](135-proposed-contracts-as-parameters.md)). It is not the type of a field, a local or a result, or of a parameter or an entry taken by value. It is not given for a type parameter ([types.static](52-proposed-static-data.md), P0263), except for one of `Merged` itself.""")
sub("In its body the parts of each are separate permissions (`perm.tuple.parts`).","In its body the parts of each are separate permissions (`perm.tuple.parts`). Either type may be unsized, as the `Target` of `Deref` may ([mem.deref](148-proposed-deref.md)). So where generic code does not know which type `T::NeedsMut` is, it may lend a permission of it, name it in an entry, a tuple or a `Merged`, and nothing else. It is an error to move one, to take or give one by value, or to give the type for a type parameter (P0263).")
# lookup order
sub("""- *In a body*, a permission `m` that was borrowed as `&mut Merged<A, B>` is found where one of its sides has what is looked for. All that one call takes from `m` comes from one side, the first that has all of it.""",
"""- *In a body*, an entry of a call is looked for outside every `Merged` first. If it is not there, it is looked for in the permission `m` that came into scope last among those that were borrowed as a `&mut Merged<A, B>` and have it in one of their sides. All that one call takes from `m` comes from one side, the first that has all of it.""")
# 4 one call; derive lists
sub("The error names the value, the point and the need, and where the permission went if it was moved.","The error names the value, the point and the need, and where the permission went if it was moved. A whole value with a supplied `drop` is checked as one call too, and not as one for each field.")
sub("- `Needs` is the tuple of the fields' `Needs`.","- `Needs` is made from the parts of the fields' `Needs` (`perm.tuple.parts`), without those that are a side of `NeedsMut` or a part of one, since the field's `drop` finds them there. With no part it is `()`, with one it is that type, and with more it is their tuple.")
sub("- Where a field leads to a type that this working out has met before, as in a recursive type, that type adds nothing. What it needs is in the lists already.","- Where a field leads to a type that this working out has met before, as in a recursive type, that type adds nothing. What it needs is in the lists already, unless a type on the way puts it in a tuple with other permissions. Then the check of the derive finds that something is missing and refuses it.")
sub("where what a field needs mentions another field, and for a type that contains itself with other arguments. Such a type writes its own.","where what a field needs mentions another field, and for a type that contains itself with other arguments. Such a type writes its own `drop` or is declared `!Discard`.")
# 5, 7, tuples
sub("An instance to which the implementation does not apply (`values.drop.param`) is linear, as if it were declared `!Discard`, whatever its fields are;","An instance that its own `drop` does not apply to (`values.drop.param`) is linear, as if it were declared `!Discard`, whatever its fields are. One that a derived `drop` does not apply to is linear because of a field, and moving that field out ends it;")
sub("If it is not, but each of them is `Discard` or implements `Drop<Gives = ()>`, the compiler supplies","If it is not, but each of them is `Discard` or implements `Drop`, the compiler supplies")
sub("provided that its three types name no hidden type.","provided that its three types name nothing that the trait value type binds, neither a hidden type nor a hidden logical value such as a lifetime.")
# 9 enum
sub("So the implementation's needs cover what its fields' drops need, and a linear field is consumed in the body as today.","So the implementation's needs cover what its fields' drops need, and a linear field is consumed in the body as today. A payload of an enum is taken out by a `match` on `self` by value, which only the type's own `drop` may do to it. After that nothing of `self` is left to drop.")
sub("A `case` that takes the value apart needs a type without a `drop` of its own ([the issue](../issues/core-case-on-enum-with-drop.md)). An enum may then have one","A `case` that takes the value apart needs a type without a `drop` of its own ([the issue](../issues/core-case-on-enum-with-drop.md)), but for `self` in that `drop`. An enum may then have one")
# 6 using
sub("At the end of a `using` block the drops of its locals come before its `exit`, and find the permission that the block holds. What the `exit` consumes is taken from the block's place","At the end of a `using` block the drops of its locals come before anything that ends the block, its `exit` and the `end` of a period ([ops.using.period.one](145-proposed-block-lifetimes.md)), and find the permission that the block holds. What ends the block takes that permission from the block's place")
sub("| `ops.using.deed`, `elab.hold` | What an `exit` consumes is taken from the block's place after the block's locals are dropped, as `values.drop.order` says |","| `ops.using.deed`, `ops.using.period.one`, `elab.hold` | What an `exit`, or the `end` of a period, consumes is taken from the block's place after the block's locals are dropped, as `values.drop.order` says |")
# tables
sub("A derived or supplied one is the drops of the fields.","A derived or supplied one is the drops of the fields, checked as one call.")
sub("| `gen.any.class`, `gen.any.no-impl` | A trait value type implements `Drop` too, by `values.drop.discard` |","| `gen.any.class`, `gen.any.no-impl` | A trait value type implements `Drop` too, by `values.drop.discard` |\n@@LAYOUT@@")
s=s.replace("@@LAYOUT@@","| `gen.any.layout`, `gen.any.compile` | Only the size and alignment of a type depend on the types it holds inline alone. Its drop may depend on others: the `drop` of a `Box<S, Malloc>` calls that of `S`. A trait value therefore reaches, in the record of each hidden type, the drop of that type, beside its size and alignment |")
s=s.replace(" @@LAYOUT@@","")
sub("`values.drop`, `values.open.assign`, `ops.try.linear`, `ops.pat.linear`, `ops.matches`, `types.logical.held` |","`values.drop`, `values.open.assign`, `ops.try.linear`, `ops.pat.linear`, `ops.matches` |")
sub("| `values.drop.fields-out` |","| `types.logical.held`, `types.remains` | `Held<T>` is linear if `T` is not `Discard`. `Remains<T>` of a type with a `drop` of its own that is not `Discard` is `T` itself, so no function lets such a value go without its `drop` |\n| `values.drop.fields-out` |") if False else None
k=s.index("| `values.drop.fields-out` |")
s=s[:k]+"| `types.logical.held`, `types.remains` | `Held<T>` is linear if `T` is not `Discard`. For a type that has a `drop` of its own and is not `Discard`, `Remains<T>` is `T` itself, so that no function lets such a value go without its `drop` |\n"+s[k:]
sub("`types.class.literal`, `fn.contract.ambient`, `fn.erase` |","`types.class.literal`, `fn.erase` |")
k=s.index("| `fn.contract.unit` |")
s=s[:k]+"| `fn.contract.ambient` | An ambient type has no `drop` of its own. A part of an entry and a side of a `Merged` are filled as an entry is |\n| `types.static`, `types.param.type` | `Merged` is an unsized type (`perm.merged`). `Merged` is a third declaration whose own parameters may stand for one |\n"+s[k:]
open(P,'w').write(s)
