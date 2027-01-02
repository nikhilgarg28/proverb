import re
p='/tmp/gen49/ch.py'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r("""type, as a `&mut` entry written at that place would be
([fn.contract.find](18-proposed-fungible-contracts.md)), or is made for the
call if its type is ambient and none is in scope
([fn.contract.ambient](90-proposed-allocators.md)). An entry with no parts
is discharged""","""type, as a `&mut` entry written at that place would be
([fn.contract.find](18-proposed-fungible-contracts.md)). An entry with no parts
is discharged""")
i=s.index("- a struct or enum that implements `Drop` is `Discard` when its `Gives` is"); j=s.index("- a struct or enum that implements no `Drop` is `Discard`")
s=s[:i]+"""- a struct or enum that implements `Drop` is `Discard` when its `Needs`,
  `NeedsMut` and `Gives` are all `()`;
"""+s[j:]
i=s.index("- a tuple, an array or a closure is `Discard` when every component"); j=s.index("- a union declares `!Discard` unless")
s=s[:i]+"""- a tuple, an array or a closure is `Discard` when every component or capture
  is. If it is not, but each of them is `Discard` or implements
  `Drop<Gives = ()>`, the compiler supplies the implementation that
  `values.drop.derive` writes for a struct with those fields. Otherwise it is
  linear. It has no declaration that could say so, and nothing in it is
  hidden;
"""+s[j:]
i=s.index("A type that contains itself counts as `Discard` where the question"); j=s.index("A type that implements `Drop` and is not `Discard` is not linear either")
s=s[:i]+s[j:]
r("""is rejected where a field is linear, or where what a
field's `drop` gives is linear. It is also rejected where a field's `Needs` or
`NeedsMut` would mention the type's own, as in a recursive type; such a type
writes its implementation. What""","""is rejected where a field is linear, or where what a
field's `drop` gives is linear. Where working out the two types comes back to a
type that is being worked out, as in a recursive type, `()` stands there: what
that type needs is already in the rest. So `struct Tree { kids: Vec<Tree, A> }`
needs `A`. A type that contains itself with other arguments writes its
implementation. What""") if "is rejected where a field is linear, or where what a\nfield's" in s else None
open(p,'w').write(s)
