# May a loop exit keep a common partial shape for a non-plain owner?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [Nikhil’s decision](https://github.com/nikhilgarg28/proverb/pull/1252#issuecomment-8275509740) on loop exits
- **Blocks:** agreement on the shape after a single partial break
- **Rules:** `values.open.join`, `core.check.loop`, `core.check.join`

## Question

Should this program be accepted when every exit leaves the same field missing?

```proverb
struct G { n: u32 }
impl Drop for G {
    type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
struct P { a: G, b: G }
fn eat(g: G) {}
fn f(p: P) { loop { eat(p.a); break; } }
```

There is one exit. The remaining field `p.b` needs cleanup.
[values.open.join](../spec/03-values-and-places.md) says “Where the shapes
agree, the local retains the common shape under the ordinary join rules.”
[core.check.loop](../spec/13-core.md) says “The loop's exit is a join point
with its own signature. `break L(t..)` requires the exit's listed places to
be whole, binds their variables to the current contents, and checks `t..`
against the exit's parameter types.” The exception in `core.check.join`
says “a loop's exit takes no such shape”.

## Options

1. Keep the rejection and make the loop exception explicit in `values.open.join`.
2. Let the exit carry a common partial shape, updating Core and cleanup to
   preserve the remaining fields.

Neither option changes the [decision on differing plain shapes](../design/decisions/differing-plain-shapes-merge-as-unavailable.md).

## Log

### 2026-12-31, PR #1147

[Review](https://github.com/nikhilgarg28/proverb/pull/1147#issuecomment-8246848641)
confirmed the rejection on main. This PR keeps that verdict.

### 2027-01-01, PR #1252

[Nikhil’s decision](https://github.com/nikhilgarg28/proverb/pull/1252#issuecomment-8275509740) chooses option 2. A break merges fields as an if does.
[Nikhil’s acceptance](https://github.com/nikhilgarg28/proverb/pull/1268#issuecomment-8275825141) of RFC 0237 includes `try`.
