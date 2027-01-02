import re
P='/home/user/rfc0049/spec/49-proposed-drop-contracts.md'
s=open(P).read()
def rule(name,text):
    global s
    m=re.search(r'^r\['+re.escape(name)+r'\]\n.*?(?=^r\[|^## )',s,re.M|re.S); assert m,name
    s=s[:m.start()]+f'r[{name}]\n'+text.strip('\n')+'\n\n'+s[m.end():]
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:70]); s=s.replace(a,b)
rule('perm.tuple.parts','''
A `needs` entry whose type is a tuple stands for the *parts* of the tuple.
A tuple inside a tuple is its components in place, and `()` is no part. The
parts are those that the type has once associated types of known
implementations are reduced ([perm.lookup.normalize](08-permissions.md)).

A type *has no parts* if it is `()`, or a tuple or a `Merged` (`perm.merged`)
of types that have none. The `Needs` and `NeedsMut` that a type parameter or
an associated type has for `Drop` have none unless it is marked `?Discard`
(`values.drop.discard`). This is about what an entry asks for and not about
which types are the same: `((), ())` and `()` stay two types, and so do
`(A, (B, C))` and `(A, B, C)`.

An entry `&mut (A, B)` is discharged part by part. Each part is found by its
type, as a `&mut` entry written at that place would be
([fn.contract.find](18-proposed-fungible-contracts.md)). An entry without
parts asks for nothing. Over all the entries of one call, shared ones
included, a permission that discharges a `&mut` part discharges nothing else.
The one exception is the sides of a `Merged`; a part of that type is
discharged as `perm.merged` says. A part whose type is not known, such as
`T::NeedsMut` of a type parameter marked `?Discard`, is found like any other:
by exactly that type.

The entry stays one entry of the block and one position of a positional `#`
list. Its argument there is a group of places in parentheses, one for each
part in order, or one place of the tuple type
([values.place.tuple](03-values-and-places.md)). For an entry without parts
the group is `()`. A place of the tuple type is lent whole only by such a
written argument; lookup finds parts. In the body of the function the parts
are separate permissions.
''')
rule('perm.merged','''
`foundation::perm::Merged<A, B>`, which `std::perm` gives too, is the type of
a borrowed entry that asks for `A` and for `B`, though not for both at once.
Its *sides* are `A` and `B`. A side that is a `Merged` itself is its own sides
in place. Each side is a type that an entry may have.

- *At a call*, an entry `&mut Merged<A, B>` is discharged once for each side,
  each time as if the other sides were not there. So one permission may serve
  a part of several sides. It serves at most one part of each, and no other
  entry of the call. A side without parts asks for nothing.
- *In a body*, a permission `m` that was borrowed as `&mut Merged<A, B>` is
  found where one of its sides has what is looked for. All that one call takes
  from `m` comes from one side, the first that has all of it. A call for which
  no side has all of it is rejected. One case is different: if all that the call
  takes from `m` is for one `Merged` entry, each side of that entry is looked
  up by itself, and two of them may come from different sides of `m`.
- *Written out*, the sides are the places `m.left`, of type `A`, and
  `m.right`, of type `B`. To write to one side, or to lend it with `&mut`, is
  to write to all of `m`, or to lend all of it. Nothing is then known of the
  state of the other side, and at a join or a loop all of `m` counts as
  written.
- *Borrowed shared*, an entry `&Merged<A, B>` asks for what `&(A, B)` asks
  for, and its body may read both sides at once.

No value of the type `Merged<A, B>` is ever made. A parameter may borrow it,
as an entry may ([fn.contract.sugar](135-proposed-contracts-as-parameters.md)),
and it may be given for a type parameter. It is not the type of a field, a
local or a result, or of a parameter or an entry taken by value. It is
`Fungible` if `A` and `B` are, and has no other class. Its argument, in
parentheses or in a `#` list, is `Merged(a, b)`, with an argument for `A` and
one for `B`, or one place that the body holds as a `Merged` of that type.

At run time the sides are lent as a tuple of places is, first those of `A`,
then those of `B`. So the same address may be passed twice, and the backends
do not promise that these addresses differ.

```
fn both(..) needs(&mut (Journal, Journal))       // two journals
fn either(..) needs(&mut Merged<Journal, Journal>)   // one is enough
```
''')
rule('core.check.merged','''
`Merged<A, B>` is a type of the core. The content of a place of that type is a
pair of a content of `A` and one of `B`. A place `m` of it has the places
`m.left`, of type `A`, and `m.right`, of type `B`. They are not apart, whatever
`A` and `B` are. A step that gives a place in one of them a new content, by an
assignment, a `replace` or the end of a `&mut` access, gives the other one a
content of which nothing is known. Where a rule asks which places a join point
or a loop lists, or which place a call changes, a place in `m` counts as `m`.
`m` is never moved, opened, replaced or taken apart.

In an argument for a parameter `&mut Merged<A, B>`, `merged(a, b)` is a place
if `a` is an argument for `&mut A` and `b` one for `&mut B`. `a` and `b` need
not be apart from each other. Both are apart from the call's other arguments.
When the call returns, the content of every place in `a` and in `b` is a new
unknown, and `final` of the parameter is the pair of the contents of `a` and
`b`.

`none` is an argument for a parameter `&T` or `&mut T` where `T` has no parts
(`perm.tuple.parts`), a type parameter's `Needs` included. It borrows nothing.
''')
rep('''use, and restates the contract as `gen.trait.perm.modes` says. `drop` is not
called by name. `std::mem::drop` takes a value and lets it go:
`fn drop<T: ?Discard + Drop>(x: T) needs(&T::Needs, &mut T::NeedsMut) gives(T::Gives) {}`.
''','''use, and restates the contract as `gen.trait.perm.modes` says. `drop` is not
called by name. `std::mem::drop` takes a value and lets it go:
`fn drop<T: ?Discard + Drop>(x: T) needs(&T::Needs, &mut T::NeedsMut) gives(T::Gives) {}`.

An implementation that a program writes is the type's *own* `drop`. It takes
the whole value, so such a value is not taken apart
([values.open.owned](03-values-and-places.md)). Every other implementation is
*supplied* by the compiler (`values.drop.discard`, `values.drop.derive`). It
says what it takes to drop the fields one by one, and adds nothing to that. A
value whose type has a supplied one is opened, matched and destructured like
any other, and what is left of it is dropped field by field, each by
`values.drop.call`. A rule with a condition on whether a type implements `Drop`
means its own `drop`. The exceptions are the bound `Drop` and the question
whether a value may be let go.
''')
rule('values.drop.order','''
Drops happen in the order that [values.drop](03-values-and-places.md) gives:
locals newest first. A permission without a name counts as a local from where
it came into scope. Proofs, and permissions whose type is `Phantom` and has no
`drop` of its own, are not part of that order. At the end of a scope
everything else in it is dropped first. Each call finds its needs among all
that is still there, the scope's own permissions included. Then the proofs and
those permissions are let go, under the ordinary rules. So a permission bound
after the value whose `drop` borrows it is still found. A need that is met by
a value that exists at run time, as a vector's need for its arena is, is met
only while that value is there: an allocator declared after the vector is
dropped before it.

At the end of a `using` block the drops of its locals come before its `exit`,
and find the permission that the block holds. What the `exit` consumes is
taken from the block's place ([ops.using.deed](06-operations.md)) after them.
Only if the place is empty before the drops, and a local declared in the block
holds such a permission, is that one taken, and before the drops.

What a `drop` gives is in scope from the drop on, as what a call written there
gives would be, and may fill the empty place of a `using`. At the end of a
block it belongs to the enclosing scope, like what the block's last expression
gives ([fn.contract.tail](135-proposed-contracts-as-parameters.md)). An entry
that this rule keeps in the block, because its type mentions a local of the
block, is let go there, which is an error if it is linear. Where control joins
or a loop repeats, the ordinary rules for what each path holds apply.
''')
rule('values.drop.discard','''
A type is `Discard` if any code may let its values go. It follows from the
declarations:

- a struct or enum with a `drop` of its own or a derived one is `Discard` when
  its `Needs` and `NeedsMut` have no parts and its `Gives` is `()`. An
  instance to which the implementation does not apply (`values.drop.param`) is
  linear, as if it were declared `!Discard`, whatever its fields are;
- any other struct or enum is `Discard` when it is not declared `!Discard` and
  the type of every field is `Discard`, a field whose type is a parameter
  counting as that parameter does at the instantiation
  ([types.class.discard.param](02-types.md));
- a tuple, an array or a closure is `Discard` when every component or capture
  is. If it is not, but each of them is `Discard` or implements
  `Drop<Gives = ()>`, the compiler supplies the `drop` that
  `values.drop.derive` gives a struct with those fields. Otherwise, or where
  that rule refuses the derive, it is linear. It has no declaration that could
  say so, and nothing in it is hidden;
- a trait value type is `Discard` when its body is
  ([gen.any.class](23-trait-values.md)). If it is not, the compiler supplies
  the `drop` of its body, worked out as `values.drop.derive` says for a struct
  with that one field, provided that its three types name no hidden type.
  Otherwise it is linear;
- a union declares `!Discard` unless every field is `Discard`.

A type that implements `Drop` and is not `Discard` is not linear either: a
value of it is dropped only where `values.drop.call` accepts the call.
Wherever a rule of this specification excludes a linear type or requires a
value not to be linear in order to let it go, it excludes every type that is
not `Discard`, unless this chapter says otherwise. An unmarked type parameter
or associated type is not instantiated with such a type, and a static does not
have one.

Every `Discard` type satisfies the bound `Drop<Gives = ()>`, and its other two
types have no parts. It does so through its implementation if it has one, and
otherwise through one that the compiler supplies, with all three types `()`,
as it supplies the classes
([types.class.derive.compiler](02-types.md)). So generic code drops a value of
an unmarked type parameter without listing anything.
''')
rule('values.drop.derive','''
`#[derive(Drop)]` on a struct or enum asks the compiler to supply its `drop`,
as `#[derive(Copy)]` asks for a class. This `drop` lets the fields go in the
order of [values.drop](03-values-and-places.md) and does nothing else. Its
types are worked out from those of the fields, taken in declaration order, a
variant's after the previous variant's:

- `Gives` is `()`.
- `Needs` is the tuple of the fields' `Needs`.
- `NeedsMut` is made from the sides of the fields' `NeedsMut`
  (`perm.merged`), where a type that is no `Merged` is one side. With no side
  it is `()`, with one it is that type, and with more it is their `Merged`,
  nested to the right.
- In both lists a type that is there already is left out, and so is one
  without parts.
- Where a field leads to a type that this working out has met before, as in a
  recursive type, that type adds nothing. What it needs is in the lists
  already.

So the `NeedsMut` of `struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc> }`
is `Malloc`. The types are worked out once, for the declaration at its own
parameters, and an instance has them with its arguments put in.

The implementation has the bound `P: Drop<Gives = ()>` for each parameter `P`
marked `?Discard` that some field cannot be dropped without. The
implementations of `Drop` of the fields' types say which these are: a field of
type `P` asks it of `P`, and one of type `Vec<P, A>` asks it of `P` and not of
the allocator `A`. The derive is checked as a written `drop` is. It is refused
where a field is linear, where what a field's `drop` gives is linear, where
what a field needs mentions another field, and for a type that contains itself
with other arguments. Such a type writes its own. What a field's `drop` gives
that is `Discard` goes unused.
''')
rep('''Every `Discard` type meets such a bound. So an instance that the
implementation does not apply to has a parameter that is not `Discard`: its
values are linear, and no instance is `Discard` by its fields while the
implementation passes it by.
''','''Every `Discard` type meets such a bound. An instance to which the
implementation does not apply is linear (`values.drop.discard`). So no value is
let go without the `drop` that its declaration writes.
''')
# table
rep("| `types.class.copy` | The implementation of `Drop` that a `Copy` type does not have is a written or a derived one. The one that the compiler supplies (`values.drop.discard`) does nothing |",
"| `types.class.copy` | The implementation of `Drop` that a `Copy` type does not have is one of its own or a derived one |")
rep("It is a trait, not a class. Its implementation is written out by the compiler and checked |","It is a trait, not a class. The compiler supplies the implementation from the resolved types of the fields, as it derives a class, and checks it. No macro does |\n| `gen.derive.shape.no-mut` | Unchanged. `Drop` is not derived by shape |")
rep("| `elab.table`, its row on drops | A drop of","| `values.open.owned`, `values.place.fresh.rest`, `core.check.end`, `core.check.drop-def`, `core.ctx.own.cell`, `types.class.literal`, `fn.contract.ambient`, `fn.erase` | \"Implements `Drop`\", \"has an implementation of `Drop`\" and \"has no `Drop`\" speak of a `drop` of the type's own (`values.drop.contract`). A value with a supplied one may be open at the end of a scope, and what is left in it is dropped |\n| `core.check.case` | A `case` that takes the value apart needs a type without a `drop` of its own ([the issue](../issues/core-case-on-enum-with-drop.md)). An enum may then have one |\n| `elab.table`, its row on drops | A `drop` of the type's own drops the fields itself, before it returns (`values.drop.fields`), and the caller does not. A derived or supplied one is the drops of the fields. A drop of")
rep("| `gen.trait.perm` | Its example","| `fn.contract.unit` | Holds for every entry without parts |\n| `fn.contract.sugar` | One more place where an entry differs from a parameter: a `Merged` that is left out is found side by side |\n| `elab.join`, `elab.loop.writes`, `core.check.assign`, `core.check.call.part` | A write to a place in a `Merged`, or a `&mut` loan of one, is a write to all of it (`core.check.merged`) |\n| `ops.using.deed`, `elab.hold` | What an `exit` consumes is taken from the block's place after the block's locals are dropped, as `values.drop.order` says |\n| `gen.any.class`, `gen.any.no-impl` | A trait value type implements `Drop` too, by `values.drop.discard` |\n| `gen.trait.perm` | Its example")
rep("| `core.check.drop-def` | The same, and the type","| `core.check.drop-def` | Each field that is dropped at a return is a checked call, and the type")
open(P,'w').write(s)
