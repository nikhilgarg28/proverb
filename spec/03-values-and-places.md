# 3. Values and places

## Modes

r[values.modes]
There are three modes.

| Written | Meaning |
|---|---|
| (unmarked) | By value: the value is moved, or copied if its type is `Copy` |
| `&` | A read-only borrow of a place |
| `&mut` | An exclusive borrow of a place |

r[values.modes.meaning]
The modes are passing conventions. `f(&mut x)` means that the value of `x`
goes in and a value comes back to the same place, and nothing else can
touch `x` in between. `f(&x)` means the same with the promise that what
comes back is what went in; because of that promise, any number of `&`
accesses may overlap, the place need not be mutable, and every fact about
`x` still holds afterwards. Whether a pointer or a copy is passed is not
observable.

r[values.modes.where]
The same three modes are used for parameters, for arguments at call sites,
for results, for closure captures, for a `match` scrutinee, and for
permissions in a `needs` block.

r[values.modes.syntax]
In a declaration the mode is written before the type: `xs: &[u32]`,
`v: &mut Vec<T>`, `-> &T`. A receiver is `self`, `&self` or `&mut self`.
`&T` and `&mut T` are annotations of a parameter or a result. They are not
types: they cannot appear inside another type or as the type of a local or
a field.

r[values.modes.call-site]
An argument is marked with the mode of its parameter: `f(x, &y, &mut z)`.
A method receiver takes no marker: `v.push(x)`.

r[values.modes.operators]
The comparison operators take both operands by `&`. The arithmetic
operators take both by value.

r[values.modes.bare]
A bare variable in expression position always denotes its value, moved or
copied.

## References are second-class

r[values.second-class]
A borrow is not a value. `&x` and `&mut x` may be passed as arguments and
returned by accessors. They cannot be stored in a variable, a field, or a
collection. `let r = &x;` is an error. No type contains a reference.

r[values.second-class.consequence]
There is therefore no `Option<&T>`, no iterator whose items are
references, and no struct holding a closure. First-class references are a
library (chapter 10).

## Places

r[values.place]
A place is a local variable, a field of a place, an element of an array or
slice place, the place an accessor yields, or a tuple of places.

r[values.place.tuple]
A tuple of places is a place: `(&mut x, &mut y)` may be passed where one place
of tuple type is expected. It is defined as moving the parts into a tuple and
moving them back when the access ends.

## Exclusivity

r[values.exclusive]
During a `&mut` access to a place, no other access to that place or any part
of it is allowed. During a `&` access, no `&mut` access is.

r[values.exclusive.extent]
An access lasts as long as the call it is an argument to, or the accessor
access it belongs to. A read of a `Copy` value ends with its expression, so
`v.push(v.len())` is accepted.

r[values.exclusive.fields]
Accesses to distinct fields of one struct do not conflict.

r[values.exclusive.elements]
Two `&mut` accesses to elements of one built-in slice or array are allowed
when their indices are proved different. The obligation is discharged as a
hole. For any other type, indexing is an accessor that borrows the whole
receiver.

## Open and whole

r[values.open]
Every struct place is, at each program point, either *whole* or *open*. A
whole place has every field initialized and is usable as a value of its
type. In an open place the checker tracks each field as a place of its own,
initialized or moved-out.

r[values.open.move]
Moving a field out of a place opens the place and leaves the field
moved-out. At run time this is a bitwise copy; there is no flag.

r[values.open.use]
While a place is open, each initialized field may be used on its own.

r[values.open.assign]
Assigning to a moved-out field initializes it. Assigning to an initialized
field drops the old value first; that is an error if the old value is linear.

r[values.open.close]
Using a place as a whole closes it: passing it, borrowing it, calling a
method on it, returning it, or dropping it. Closing is implicit and requires
every field to be initialized.

r[values.open.borrowed]
A place held by `&mut` must be whole when the borrow ends.

r[values.open.owned]
An owned place may go out of scope open. Its initialized fields are dropped
one by one. If its type implements `Drop`, going out of scope is a use of
the whole, and the place must be whole.

r[values.open.dependent]
For a struct with dependent fields, opening binds each field with its type
fixed at that moment: indices that mention sibling fields refer to the
values those fields had when the place opened. Two things open such a place
besides a move: assigning a field that another field's type mentions, and
taking a `&mut` borrow of such a field. Closing checks each field against its
declared type under the current values of its siblings. Index mismatches
become equality obligations ([perm.index-eq](08-permissions.md)). A field
that fails this check is reported as *stale*.

```
self.len = n + 1;        // opens self: init and spare mention len
self.init = grown;       // checked against Range<T>(buf.addr, 0, len, 1) at the new len
self.spare = rest;       // self is whole again
```

r[values.open.join]
Where control-flow paths meet, a place must be in the same state on each. A
place moved on one branch and not on another is an error. There are no
run-time drop flags.

r[values.open.enum]
An enum place has no open state. A payload leaves an enum only through a
by-value `match`.

r[values.open.sound]
An open place is never observed: a failure aborts without unwinding, a `&mut`
borrow is exclusive, and by `values.open.close` no callee receives one.

## Match

r[values.match.modes]
A `match` scrutinee has a mode. By value, the arm's bindings are moved out.
With `&` or `&mut`, the arm's bindings are borrows that last for the arm.

r[values.match.move]
A by-value `match` on a place moves the scrutinee only in arms whose pattern
binds something by value. In other arms the place is untouched.

r[values.match.assign]
In an arm of a `match &mut` that binds nothing, the scrutinee may be assigned.

r[values.match.place]
A `match` with a `&` or `&mut` scrutinee is a place expression when every
arm that does not diverge is a place expression.

```
fn top(&self) -> (e: &T)
    needs(@(self.len() > 0))
{
    match &self.head {
        Some(b) => (*b).elem,
        None => unreachable(_),
    }
}
```

## Drop

r[values.drop]
When an owned, whole value of a type that is not `Copy` and not linear goes
out of scope, it is dropped: if its type implements `Drop`, its `drop`
method runs, and then its fields are dropped in declaration order. Locals
are dropped newest first.

r[values.drop.interface]
`interface Drop { fn drop(&mut self); }`

r[values.drop.fields-out]
Inside `drop`, `self` need not be whole at the end. Fields still initialized
are dropped in declaration order; fields moved out are not.

r[values.drop.discharges]
A type that implements `Drop` is `Discard`, whatever its fields are. Its
`drop` must consume every linear field. A type declared `!Discard` cannot
implement `Drop`: its values never go out of scope implicitly, so the
method would never run.

r[values.drop.union]
A union value cannot be dropped implicitly unless its variant is known at
that point ([ops.union](06-operations.md)).

## Locals

r[values.local]
`let x = e;` binds an immutable local. `let mut x = e;` binds one that may be
assigned and borrowed by `&mut`.
