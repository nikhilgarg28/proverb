import os,subprocess
os.chdir('/home/user/rfc0049')
p='issues/drop-needs-and-gives.md'
s=subprocess.run(['git','show',':'+p],capture_output=True,text=True,check=True).stdout
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
def row(start,new):
    global s
    L=s.split('\n'); k=[i for i,l in enumerate(L) if l.startswith(start)]; assert len(k)==1,(start,len(k)); L[k[0]]=new; s='\n'.join(L)
r("# Needs lists, and a contract for `drop`","# A contract for `drop`, and one permission for two parts")
row("- **Blocks:**","- **Blocks:** acceptance of RFC 0049; a `Drop` for `Vec`, `Box` and whatever holds one; a `Drop` that waits (RFC 0150); handles in the Rust bridge (RFC 0048 draft)")
row("- **Rules:**","- **Rules:** `perm.tuple.parts`, `perm.merged`, `core.check.merged`, `gen.trait.perm.modes`, `values.drop.contract`, `values.drop.call`, `values.drop.order`, `values.drop.before-gives`, `values.drop.discard`, `values.drop.fields`, `values.drop.derive`, `values.drop.param`, `mem.containers.drop`, `perm.tuple.mut`, `gen.trait.perm`, `gen.std.iter`, `fn.closure.needs.type`, `mem.containers`, `mem.alloc.heap`, `values.drop.trait`, `values.drop.discharges`, `types.class.discard`, `types.class.discard.fields`, `fn.contract.ambient`")
row("| N1 |","| N1 | Does a container get a `Drop`? | (a) No: it is ended by a call that takes the allocator. (b) Yes: its `drop` borrows the allocator, found by its type like any entry of a `needs` block | **Decided 2026-12-26: (b)**, `mem.containers.drop`. It replaces (a), decided 2026-12-10 when an entry could not be a run-time value |")
row("| N2 |","| N2 | May an implementation of `Drop` bound by `Drop` a parameter that the type marks `?Discard`? | (a) Yes, that one addition to the bounds that the type declares, with the parameter's `Needs`, `NeedsMut` and `Gives` constrained to `()` at most. (b) No: such types are declared with `T: ?Discard + Drop`, so they cannot hold a linear value | **Decided 2026-12-10: (a)**, narrowed on 2026-12-26 to `Gives` alone (see the log) |")
row("| N3 |","| N3 | May a `&mut` tuple of fungible permissions in a `needs` block be discharged from separate permissions, relaxing `perm.tuple.mut`? | (a) Defer. (b) Relax it in this RFC | **Decided 2026-12-10: (b)**, `perm.tuple.parts`, and with it `NeedsMut` on `Iterator` and the closure traits (`gen.trait.perm.modes`) |")
row("| N4 |","| N4 | Should associated types have defaults, so that an implementation writes only the types that it uses? | (a) Defer to its own proposal. (b) Add here | **Deferred 2026-12-10** |")
row("| N5 |","| N5 | When are a scope's permissions let go, against the drops of its run-time values? | (a) After them: each drop may use any permission of the scope. (b) In declaration order with everything else: `let e = entry(); let mut j = journal();` is then rejected | **Decided 2026-12-10: (a)**, `values.drop.order` |")
row("| N6 |","""| N6 | Are tuples of permissions equal if their parts are, so that `(A)` is `A` and `((), ())` is `()`? Blocks `perm.tuple.parts` and bounds such as `F::Needs = ()` on adapters | (a) Yes. (b) No: they are compared as written, and an adapter over parts that need nothing does not satisfy `Needs = ()` | (a). It is a type equality that only tuples of permissions have |
| N7 | Is a container over `Malloc` `Discard`, so that any code may let it go, since anyone may make a `Malloc`? | (a) Yes, as is every type whose `drop` needs only ambient permissions. (b) No: a `Vec` is dropped where its allocator is in scope, whichever that is | **Decided 2026-12-26: (b)** |
| N8 | Does the compiler go on making a missing `&mut Malloc` at a call (`fn.contract.ambient`, RFC 0090)? Blocks nothing here | (a) Yes. (b) No: `Ambient` is removed, and a function that uses `Malloc` lists it | (b), so that `Malloc` is passed like any other allocator |
| N9 | May two parts that borrow the same permission mutably be combined? | (a) No, as in the first versions. (b) Yes, by a type `Merged<A, B>` that asks for each side separately. (c) A rule for `drop` alone | **Decided 2026-12-26: (b)**, `perm.merged` |""")
r("""Should `Drop::drop` have a contract, stated with three associated
permission types, and should every trait that leaves borrowed
permissions to its implementations state them as `Needs` and `NeedsMut`,
as
[RFC 0049](../design/rfcs/0049-drop-contracts.md) proposes? The table has
the choices that remain. The log has what the owner already decided in
conversation.""","""Should `Drop::drop` have a contract, stated with three associated
permission types, and should every trait that leaves borrowed
permissions to its implementations state them as `Needs` and `NeedsMut`,
as
[RFC 0049](../design/rfcs/0049-drop-contracts.md) proposes? The table has
all the choices. N6 and N8 are open.""")
s=s.rstrip('\n')+"""

### 2026-12-10, N2 and N5 decided

The owner agreed to (a) for both. N6 was asked and not answered.

### 2026-12-26, containers, `Merged`, and a `drop` that waits

Raised while the concurrency RFCs (0134, 0150 and 0151) were designed. The owner decided:

- a `drop` may list `&mut Suspend`, like any other permission. Std does not use that where cleanup can fail in a way that matters;
- `Vec` and `Box` get a `drop` that borrows their allocator (N1). With RFC 0090 an allocator became an ordinary entry of a `needs` block, found by its type, so the reason against it is gone. The owner had decided on 2026-12-19 that a container's `drop` would [take it so](../design/decisions/containers-take-allocator-through-needs.md);
- two parts that need the same permission can be combined (N9). The gap accepted on 2026-12-10 would now be the normal case, as in a vector of vectors in one arena. The type is called `Merged`. `Union` was considered, but `union` is a keyword.

### 2026-12-26, rewritten for today's rules

The text was from a time before RFCs 0080, 0090, 0123, 0133 and 0139. What changed besides the decisions above:

- **`Merged` is a type of its own.** The first idea was that it stands for the tuple of the distinct parts. Whether two parts are the same can depend on logical arguments, as with `Arena<k, B>` and `Arena<j, B>`. These do not exist at run time, so the number of pointers to pass would not be known.
- **N2 is narrower.** The answer of 2026-12-10 let an implementation also constrain a parameter's `Needs` and `NeedsMut` to `()`. Since then a type that is passed by could be one that can be dropped, such as a `Vec`. Its container's `drop` would be left out without a word. With `Gives = ()` alone, what is passed by is linear.
- **`Allocator` is left out.** Its trait has no `Needs` any more.
- **The derive works for types that contain themselves.** Trees of vectors are common, and each would have to write its `Drop`.
- **Tuples, arrays and closures get the derived `drop` by themselves.** They were linear if a part was not `Discard`. Then a `Vec` could be dropped, and a tuple with one in it could not. They have no declaration to say what they are, and hide nothing.

The last two follow from the owner's decisions and were not asked separately.

### 2026-12-26, no exception for `Malloc`

`Malloc` is an ambient permission: anyone may make one, and the compiler does so where a call lacks it. It was proposed that a type whose `drop` needs only ambient permissions be `Discard` (N7), so that `fn first<T>(a: T, b: T) -> T` takes a `Vec` over `Malloc`. The owner refused: the compiler should not treat `Malloc` in a special way, and a `Vec` can be dropped as long as what its `drop` needs is in scope.

That raises N8. `Malloc` is the only type in std that is ambient.
"""
open(p,'w').write(s)
p='spec/README.md'; s=subprocess.run(['git','show','origin/main:'+p],capture_output=True,text=True,check=True).stdout
a="| [128-proposed-static-mut]"
assert s.count(a)==1
s=s.replace(a,"| [49-proposed-drop-contracts](49-proposed-drop-contracts.md) | What `drop` borrows and gives, `Merged` for two parts that need one permission, and the `drop` of `Vec` and `Box` (RFC 0049, proposed) |\n"+a)
open(p,'w').write(s)
