p='/home/user/rfc0049/issues/drop-needs-and-gives.md'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80]); s=s.replace(a,b)
r("all the choices. N6 and N8 are open.","all the choices. N8 is open. The entry of 2026-12-26 on the review lists what\nthe text settles without having asked.")
i=s.index("| N6 | "); j=s.index("| N7 | ")
s=s[:i]+"| N6 | Are tuples of permissions one type if their parts are the same, so that `((), ())` is `()`? | (a) Yes. (b) No: types are compared as written. An entry is still found part by part, and one without parts asks for nothing | (b) since 2026-12-26, before: (a). It is how types are compared today, and nothing here needs more, so the question is withdrawn |\n"+s[j:]
r("`gen.std.iter`, `fn.closure.needs.type`,","`gen.std.iter`, `fn.closure.needs.type`, `ops.using.deed`,")
s=s.rstrip('\n')+"""

### 2026-12-26, third adversarial review

A separate agent read the rewritten text, the rules that it touches and std's code, and reported nine points that had to be fixed and eight smaller ones. It ran nothing of the new rules, because no compiler has them.

| # | Finding | Answer |
|---|---|---|
| 1 | Accepted rules forbid taking apart a value whose type implements `Drop`. `Option` would derive it, so `unwrap` and `?` were refused, and so was `let (v, n) = pair;` | `values.drop.contract` tells a type's own `drop` from a supplied one. Only the first keeps a value whole |
| 2 | After a write to one side of a `Merged`, a fact about the other stayed known, also at a join | Every write or `&mut` loan of a side counts for all of it |
| 3 | One type for tuples with the same parts gives `p.1` two meanings, and `Merged<A, ()>` as `A` does the same | Both are gone (N6). Only entries go by parts |
| 4 | An instance that the type's `Drop` passes by could be `Discard` by its fields, and its cleanup was skipped | Such an instance is linear |
| 5 | A `using` block took its permission before its locals were dropped, so one that borrows could not be dropped in it | It takes it after them (`values.drop.order`) |
| 6, 7 | The derive failed where one field needs a part of what another needs. The list of permissions could grow exponentially | A call takes the first side that has all of what it needs. The derive lists each type once |
| 8 | It was not said what generic code sees for an unmarked type parameter | Its `Needs` and `NeedsMut` have no parts |
| 9 | Accepted rules were missing from the revision table | Added |
| 10 to 17 | Two examples failed for another reason. Trait values had no case. A parameter could not borrow a `Merged`. Some points were left to the reader | Fixed, with an example for each where one is possible |

The text settles these points without having asked the owner. They are part of what acceptance decides:

- tuples, arrays, closures and trait values get a supplied `drop`;
- the derive works for types that contain themselves, and is done by the compiler. [Derives go through macros only](../design/decisions/derives-through-macros-only.md) is about implementations that a template can write. A macro does not know what a field's type needs;
- a `using` block takes its permission after its locals are dropped, which changes `ops.using.deed`;
- tuples are compared as written (N6).
"""
open(p,'w').write(s)
open('/tmp/gen49/rfc/review.md','w').write("Reviews: two of the first versions, on 2026-12-10, and one of this text, on 2026-12-26. The issue lists the findings and the answers.")
