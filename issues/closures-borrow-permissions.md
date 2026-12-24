# Does a closure borrow the permissions its body needs?

- **Kind:** decision
- **Status:** open
- **Blocks:** closures that read through a `Ref` or assert, passed to `all`, `any`, `find` and other functions that take a closure type
- **Rules:** `fn.closure.permission`, `fn.closure.type`

## Question

Should a closure borrow the permissions its body needs from where it is
written, shared and without listing them, as
[RFC 0123](../design/rfcs/0123-closures-borrow-permissions.md) proposes?

## Options

1. Yes, for every parameter of closure type. Recommended.
2. Yes, but the closure lists them. `using` then needs a way to name its
   permission.
3. No. Such a closure is written as a `for` loop, or passed to a function
   whose trait has an associated `Needs`.

## Log

### 2026-12-24, raised

`r.iter().all(|x| x.get() < 128)` was refused in work on the speed of `std`.
Asked whether closure types should carry permissions, the owner asked why the
closure doesn't capture the permission in shared mode instead. This proposal
follows that.
