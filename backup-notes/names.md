## Where the core takes a name, and what checks it

This is at the head of this PR, with both points of the second review fixed. I read the Lean model and ran 26 odd declarations through it. I did not run those 26 through the Rust checker.

**Names that a declaration introduces**

| Where | What checks it |
|---|---|
| A signature's type and logical parameters, parameters, `needs`, result and `gives` | Each is bound once, also apart from the trait's own in a member (`once`). None is a kept name (`reservedName`). |
| Types, functions, bodies and statics | Each name is declared once. |
| A struct's fields, an enum's variants | A name used twice is refused when the logical definitions are made. |
| Type and logical parameters of a trait or implementation, and an associated type's own parameters | Kept names are refused. Each is bound once since the third review, which proved false from a repeated name. |
| Type and logical parameters of a struct or enum | Kept names are refused. **Nothing refuses a name used twice.** |
| Traits, a trait's members and associated types, the names of implementations | **Nothing refuses a name used twice.** |
| The list of a signature's `Closed` parameters | **Nothing asks that the signature declares them.** |

**Names that a body introduces**

| Where | What checks it |
|---|---|
| `let`, `var`, `bind`, `hold`, `enter`, case and select binders | Not already in use (`State.names`), not a kept name, and now not the name of a type in scope, or one that belongs to it. |
| The logical results of a call | Not already in use. Nothing looked for kept names here, so a call could bind `T::model` or `final x`. This PR adds it. |
| Parameters of joins and loops | Not already in use, and each is bound once. A name bound only on the way to a join is #1326. |
| Types that an `open` brings | Each has a name of its own in the whole body. Now no value has that name either. |

**Names that a declaration uses**

| Where | What checks it |
|---|---|
| The types of signatures, structs, enums, unions, statics, traits and implementations, and the evidence in them | This PR (`partsScoped`). |
| An implementation's witness, a struct's own model function, a union's observation | The proof kernel checks the term in the declaration's scope, so an undeclared name is refused. |
| A trait's interface | **Nothing, and it proves `2 = 1`.** The next PR fixes it. |
| A struct's or enum's structural model | **Nothing: an undeclared name is accepted.** |
| An implementation's evidence for its members (`memberEvidence`) | Not covered by this PR's check. I have not tried it. |

Kept names are `final x`, `field f` and everything that starts with `%any`. Declarations, and the types that a body opens, also can't use a name with `::`.

**What is left.** The interface comes first, in a PR of its own. I have no wrong result from any other bold row, and will try to build a proof of false from each before I close them in the PR after that.
