p='/tmp/gen49/ch.py'; s=open(p).read()
def sub(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:70]); s=s.replace(a,b)
sub('''two sides of a `Merged` (`perm.merged`). A part whose type is not known, as
an associated type of a type parameter is not, is found like any other: by
exactly that type.
''','''two sides of a `Merged`; a part of that type is discharged as `perm.merged`
says. A part whose type is not known, as an associated type of a type parameter
is not, is found like any other: by exactly that type.
''')
sub('''- *In a body*, a permission of type `Merged<A, B>`, borrowed as `m`, is found
  where `&mut A` or `&mut B` is needed, and where a side of a side is. One
  call may use `m` for one of them, or for the two sides of one other
  `Merged`; a call that needs `&mut A` and `&mut B` apart is an error. While
  one side is lent, `m` is lent. After a `&mut` use of one side nothing is
  known of the state of the other.
''','''- *In a body*, a permission `m` that was borrowed as `&mut Merged<A, B>` is
  found where a part of `A` or a part of `B` is needed. All that one call
  takes from `m` comes from one side of it. Only the two sides of another
  `Merged` entry may come from different sides of `m`. While one side is lent
  with `&mut`, all of `m` is lent. Afterwards nothing is known of the state of
  the other side.
''')
sub('''Merged<A, B>` is a type of the core. The content of a place of that type is a
pair of a content of `A` and one of `B`. A place `m` of it has the places
`m.left`, of type `A`, and `m.right`, of type `B`. They are not apart, whatever
`A` and `B` are. When a `&mut` access through one ends, the content of `m` is a
new unknown pair whose component on that side is what the access left. `m`
is never moved, opened, replaced or taken apart.
''','''Merged<A, B>` is a type of the core, equal to `A` where `B` is `()` and to `B`
where `A` is. The content of a place of that type is a pair of a content of `A`
and one of `B`. A place `m` of it has the places `m.left`, of type `A`, and
`m.right`, of type `B`. They are not apart, whatever `A` and `B` are. When a
`&mut` access through one ends, the content of `m` is a pair of what the access
left on that side and a new unknown on the other. `m` is never moved, opened,
replaced or taken apart.
''')
sub('''When the call returns, the content of every place in `a` and in `b` is a new
unknown. The call's `gives` say nothing of the content of such a parameter
that a caller could use: there is no term for a side of a content.
''','''When the call returns, the content of every place in `a` and in `b` is a new
unknown, and `final` of the parameter is the pair of the contents of `a` and
`b`.
''')
sub('''- a union declares `!Discard` unless every field is `Discard`.

Wherever''','''- a union declares `!Discard` unless every field is `Discard`.

A type that contains itself counts as `Discard` where the question comes up
again while it is being answered: `struct Tree { kids: Vec<Tree, Malloc> }` is
`Discard`.

Wherever''')
sub('''nested to the right, and its `Gives` is `()`. Each type parameter marked
`?Discard` that occurs in the type of a field gains the bound
`Drop<Gives = ()>` in that implementation. The implementation is checked as
written code is''','''nested to the right, and its `Gives` is `()`. The implementation has the bound
`P: Drop<Gives = ()>` for each parameter `P` marked `?Discard` that some field
cannot be dropped without. The implementations of `Drop` of the fields' types
say which these are: a field of type `P` asks it of `P`, and one of type
`Vec<P, A>` asks it of `P` and not of the allocator `A`. The implementation is
checked as written code is''')
sub('''| `core.ctx.drop` | `drop` exists also for a type that implements `Drop` and is not `Discard`, and for a parameter marked `?Discard` and bounded by `Drop`. In both it is the call with its needs passed |''','''| `core.ctx.drop` | For a `Discard` type `drop` takes no permission, whatever its implementation borrows: those are all ambient, and the drop function compiled for the type makes them. `drop` exists also for a type that implements `Drop` and is not `Discard`, and for a parameter marked `?Discard` and bounded by `Drop`. In both it is the call with its needs passed |''')
open(p,'w').write(s)
