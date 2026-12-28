# 176. Slice proofs (proposed)

Proposed by [RFC 0176](../design/rfcs/0176-slice-proofs.md). These rules
are inactive until accepted.

r[logic.snapshot.sequence]
In logical code, for `s: Snap<[T]>`, let `xs = snapshots<T>(s)`.
The following are fixed projections. They apply only to a receiver of that
snapshot type. Resolve each target in
`std::logical` by declaration identity. Read the receiver once.
The result type, arguments and proof obligations are those of the
target. These forms introduce no general coercion or implementation on
a snapshot. Existing runtime place capture is unchanged.

| Expression | Meaning |
|---|---|
| `s.len()`, `s.is_empty()` | `length(xs)`, `length(xs) === 0` respectively |
| `s[i]`, `s.get(i)` | `read_at(xs, i, _)` with proof of `i < length(xs)` |
| `s.take(n)`, `s.drop(n)` | `take_list(n, xs)`, `drop_list(n, xs)` |
| `s.subrange(lo, hi)` | `drop_list(lo, take_list(hi, xs))` |
| `s.push(x)` | `join_at(xs, x, List::Nil)` |
| `s.set(i, x)` | `modify(xs, i, \|_old: Snap<T>\| x)` |
| `s.modify(i, f)` | `modify(xs, i, f)` |
| `s.splice(lo, hi, ys)` | `splice_list(xs, lo, hi, ys)` |
| `s.project(f)` | `project(xs, f)` |

The subrange uses the same total take and drop operations even when
the endpoints are reversed or past the end. An out-of-range set leaves
the list unchanged, as for `modify`. Indexing a captured slice returns `Snap<T>`. List
transformations return lists. They do not produce size certificates.
List receivers retain their existing lookup and `logic.index.list`.
In particular, `get` and `len` on lists remain distinct from the
`read_at` and `length` operations on which snapshot indexing is based.

r[std.logical.ranges]
`std::logical` exports the following checked propositions and lemmas.
In these signature schemas `X: Logical + Copy` is shared per declaration,
`a,b,c: List<X>`, `v: X`, and all other untyped arguments are `Nat`.
Write `a[j]` here for `read_at(a,j,_)`. Each read uses its enclosing
bounds. `@P` is evidence of P. Intervals are half open.

* `Run(a,u,b,v0,n)` means `u+n <= length(a)`, `v0+n <= length(b)`
  and `a[u+j] === b[v0+j]` for every `j < n`.
* `Outside(a,b,i,n)` means equal lengths, `i+n <= length(a)` and
  `a[j] === b[j]` for every `j < length(a)` with `j < i || i+n <= j`.
* `Filled(a,i,n,v)` means `i+n <= length(a)` and `a[i+j] === v`
  for every `j < n`. Each proposition has one public
  constructor `At`. Its evidence is a conjunction in the order listed
  above, unpacked as `let Run::At @ (left, right, cells) = h;` for a run.
  For `Outside`, the first conjunct is `length(a) === length(b)`.

```proverb-loose
copy_range(a,u,b,w,n, left: @(u+n <= length(a)), right: @(w+n <= length(b)),
           cells: @(forall |j: Nat| j < n ==> a[u+j] === b[w+j]))
    -> @Run(a,u,b,w,n)
compose_ranges(a,u,b,w,c,z,n, ab: @Run(a,u,b,w,n), bc: @Run(b,w,c,z,n))
    -> @Run(a,u,c,z,n)
range_at(a,u,b,w,n,j, run: @Run(a,u,b,w,n), inside: @(j < n))
    -> @(forall |l: @(u+j < length(a))| forall |r: @(w+j < length(b))|
             read_at(a,u+j,l) === read_at(b,w+j,r))
unchanged_outside(a,i,v, ok: @(i < length(a)))
    -> @Outside(a,modify(a,i,|_old: X| v),i,1)
compose_outside(a,b,c,i,n, ab: @Outside(a,b,i,n), bc: @Outside(b,c,i,n))
    -> @Outside(a,c,i,n)
preserve_prefix(a,b,i,n,k, frame: @Outside(a,b,i,n), before: @(k <= i))
    -> @Run(a,0,b,0,k)
extend_prefix(a,b,k, old: @Run(a,0,b,0,k), left: @(k < length(a)),
              right: @(k < length(b)), next: @(a[k] === b[k]))
    -> @Run(a,0,b,0,k+1)
preserve_relation(a,b,i,n,p,q, frame: @Outside(a,b,i,n),
                  lp: @(p < length(a)), lq: @(q < length(a)),
                  op: @(p < i || i+n <= p), oq: @(q < i || i+n <= q),
                  eq: @(a[p] === a[q]))
    -> @(forall |l: @(p < length(b))| forall |r: @(q < length(b))|
             read_at(b,p,l) === read_at(b,q,r))
fill_range(a,i,n,v, ok: @(i+n <= length(a)),
           cells: @(forall |j: Nat| j < n ==> a[i+j] === v))
    -> @Filled(a,i,n,v)
```

The caller supplies the final two bounds to `range_at` and
`preserve_relation` from the range or frame, as for `kept`. Empty runs at the end are valid. No rank can
be read from them. Copy and fill lemmas package pointwise evidence from
a loop or slice contract and cannot establish that a write occurred.
