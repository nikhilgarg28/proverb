p='/tmp/gen49/ch.py'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r("A tuple or an array is linear when a component is not `Discard`. The standard","A tuple or an array of which a component is not `Discard` has the class that `values.drop.discard` gives it. The standard")
r("| `gen.impl.no-blanket` | The implementation of `Drop` that the compiler supplies for a `Discard` type (`values.drop.discard`) is a second exception.","| `gen.impl.no-blanket` | The implementations of `Drop` that the compiler supplies (`values.drop.discard`) are a second exception.")
open(p,'w').write(s)
p='/tmp/gen49/rfc/0049.md'; s=open(p).read()
r("""4. `Drop` states `Needs`, `NeedsMut` and `Gives`. A type is `Discard`, so that any code may let its values go, exactly when its `drop` needs nothing that has to be passed in.""",
"""4. `Drop` states `Needs`, `NeedsMut` and `Gives`. A type is `Discard`, so that any code may let its values go, exactly when its `drop` needs nothing and gives nothing.""")
i=s.index("| A value of the type | When | In generic code |"); j=s.index("### Structs and enums")
s=s[:i]+"""| A value of the type | When | In generic code |
|---|---|---|
| may be dropped anywhere: it is `Discard` | it has no `Drop`, or one that needs and gives nothing | `T` |
| may be dropped where its needs are met | any other `Drop` | `T: ?Discard + Drop`, with `needs(&T::Needs, &mut T::NeedsMut)` |
| must be used up: it is linear | it is declared `!Discard`, or holds something that can't be dropped | `T: ?Discard` |

The rule is the same for every allocator. `Malloc` is no exception, although anyone may make one. So `first` takes no `Vec`. A function that is meant for containers too says so:

```proverb-loose
fn first<T: ?Discard + Drop<Gives = ()>>(a: T, b: T) -> T needs(&T::Needs, &mut T::NeedsMut) { a }
```

Every `Discard` type has the bound `Drop<Gives = ()>`, with empty needs. So this version also takes all that the short one does, and costs its callers nothing.

"""+s[j:]
i=s.index("### Structs and enums"); j=s.index("Nothing is worked out from the fields without a declaration.")
s=s[:i]+"""### Structs, enums, tuples and closures

A struct or enum with a field that isn't `Discard` says what it is, as today: it declares `!Discard`, writes its `Drop`, or derives it. The derive is new:

```proverb-loose
#[derive(Drop)]
struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc> }

fn cut(t: Tree) needs(&mut Malloc) {}
```

Fields are dropped one after the other, so the derive joins what they need with `Merged`: one `&mut Malloc` is enough for all of `Tree`. A type that contains itself works too, because what the inner values need is what the outer one already has.

"""+s[j:]
r("""So a private field can't change in silence what it takes to drop a type. Since fields are dropped one after the other, the derive joins them with `Merged`, and one arena is enough for `Table`.
""","""So a private field can't change in silence what it takes to drop a type.

A tuple, an array and a closure have no declaration, and nothing in them is hidden. So the compiler supplies for them what the derive would write. A `(Vec<u8, Malloc>, u32)` or a closure that has captured a `Vec` is dropped where `&mut Malloc` is.
""")
r("""the instances that it passes by would
have fields that need dropping and no `drop`. With `Gives = ()` those are linear, so nothing is forgotten: a `Vec` of linear values has no `Drop` and has to be emptied.""",
"""it would pass by instances whose fields can be dropped, and
their `drop` would not run. The instances that `Gives = ()` passes by are linear, so nothing is forgotten: a `Vec` of linear values has no `Drop` and has to be emptied.""")
r("""Zero-sized permissions pass nothing. A value of a `Discard` type is dropped through the same function as before, also in generic code, and that function makes the ambient permissions |""","""Zero-sized permissions pass nothing |""")
r("""A `drop` may wait if it lists `&mut Suspend`. Statics and thread-locals hold only `Discard` values, so a `Vec` over `Malloc` can be one |""","""A `drop` may wait if it lists `&mut Suspend` |""")
r("""- **Only `()` counts as needing nothing.** Then `Vec<u8, Malloc>` isn't `Discard`. See above.
""","""- **An exception for `Malloc`**, or for every permission that anyone may make: `Vec<u8, Malloc>` would then be `Discard`, and the short `first` would take it. The owner refused it. One rule for all allocators is simpler, and a signature then shows that the function may free memory.
- **A tuple or a closure with such a part is linear.** This was the rule in the first versions. `Vec` could then be dropped and `(Vec, u32)` couldn't.
""")
r("""The owner has answered most choices. The [issue](../../issues/drop-needs-and-gives.md) lists them. Two are open, and the text assumes the recommended answer:

- N6: tuples of permissions are equal if their parts are;
- N7: a type whose `drop` needs only ambient permissions is `Discard`.
""","""The owner has answered most choices. The [issue](../../issues/drop-needs-and-gives.md) lists them. Two are open:

- N6: are tuples of permissions equal if their parts are? The text assumes so.
- N8: does the compiler go on making a missing `&mut Malloc` at a call (`fn.contract.ambient`, RFC 0090)? As long as it does, it makes one at a drop too, because a drop is a call. The rules and examples here hold either way.
""")
r("""- a closure that has captured a value that isn't `Discard` is linear, also if the value has a `Drop`. It could get a derived one;
""","")
open(p,'w').write(s)
