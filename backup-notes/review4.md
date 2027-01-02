## Fourth review, at 6dce58e9fa (commit 4a527949eb): the names let through still prove `false === true`

**Both checkers accept a proof of `false === true` again.** The body binds `A::model_of`, where `A` is a logical parameter of type `Type`. Such an `A` is not a type parameter, so `check_job` / `checkFn` don't count it as a type in scope. But the kernel's lowering looks the name up for any variable that stands for a type.

The later head f800d0461c changes only tests, so this holds there too. At 80e4264ddb the program was refused, because every name with `::` was (I read that, I didn't run it).

### 1. `false === true`

```rust
// `model(x, Nat)` is `x` itself while `A` has no reader
fn bad<; A: Type, x: A, y: A>() -> (bool; pf: @(model(x, Nat) === y)) {
    let A::model_of = |_: A| y;      // accepted: `A` is no type parameter
    (false; refl(y))                 // now `model(x, Nat)` is `A::model_of(x)`, so `y`
}
fn main() -> (bool; pf: @(false === true)) {
    let f = false;
    bad<; bool, f, true>()           // here `model(f, Nat)` is `f`
}
```

With `A::other`, `B::model_of` or a plain name in place of `A::model_of`, `bad` is refused (`core.check.join`).

### 2. `Tag<1>` becomes `Tag<2>` in one body

```rust
fn main() -> Tag<2> {                // one() gives a Tag<1>
    let A: Type = Nat;
    let x: A = 1;
    let r: Tag<model(x, bool)> = one();   // the index is 1
    let A::model_of = |_: Nat| 2;
    r                                     // the same index is 2 now
}
```

So a check of the function's logical parameters alone is not enough: `A` can be a local of the body.

**Where it is:** `modelOfShape` in `Kernel.lean` (`names.contains (modelFnName x)`) and `model` in `lower.rs` (`self.scope.names.contains(&reader)`).

**From source:** I know of no way. The elaborator does bind names such as `$some0::model_of` for a hidden type, but to that type's real reader.

### Suggested fix

Let the lowering use `a::model_of` only where `a` is a type in scope (`P.scope`), not wherever a variable has that name. Refusing the name in a body isn't a good fix, since the elaborator binds it.

I tried this in Rust with a stand-in for "in scope": `a` is not defined by a `let`, and its reader comes two entries after it, as in `typeVarContext`. With it:

- both programs above are refused;
- 324 of the 330 programs in `source-runs` elaborate, fill and check as before, among them the five with `Some<|..|>` and all with `Any<..>`. My test couldn't load the other 6, which it stopped at name resolution;
- in none of the 324 did the lowering read a reader that a body had bound, so nothing there seems to need it.

I wrote no patch for Lean, and I didn't check std again under this rule.

### 3. Rust and Lean report different errors for a malformed `open`

Both refuse these, but with another rule and text. This commit introduced it. Lean takes the opened names from `openedScope`, which pairs them with the binders and is empty for a type that is not a trait value. Rust takes every name that is written.

| Program | Rust | Lean |
|---|---|---|
| `open` with one binder and the names `S`, `T::x` | `core.syntax.functions`: the name T::x is reserved | `core.any.open`: the names differ in number from the binders |
| the same with `final x` in place of `T::x` | `core.syntax.functions`: the name final x is reserved | as above |
| `open` of a `bool` with the name `T::x` | `core.syntax.functions`: the name T::x is reserved | `core.any.open`: the place is not a trait value |

Fix: let `Program.names` take the names that each `openAny` writes, not those of `openedScope`.

### RFC 0254

The text says what the code does: a body may not give a value the name of a type or const parameter, or of a type that it opens, or a name that belongs to one. So the text allows program 1 too. With the fix above it can stay as it is.

### What I tried without finding a wrong result

I ran these through both checkers, and they agree on each:

- A caller's value named `U::Flag`, where `U` is a type parameter of the function, struct or trait member that takes it. The value is not mixed up with the callee's `U::Flag`.
- Program 2 with a proof in place of the `Tag`: a struct with a proof field, built before `A::model_of` and opened after it, also when it comes from a call. It is refused, since the value's type stays as it was.
- A value named `S::Flag` in the body of an `open` that brings `S`: refused, as it should be.

I only read these:

- The names that the logic derives from a type or const parameter all start with that parameter's name and `::`, so the prefix check covers them: associated types, dictionaries, layouts, exact types, `fits`, storage and the three of a byte view.
- `stmtNames` and `statement` collect the same names of values, in the same order, for every statement, joins and loops included.
- `A::model_of` is the only derived name that I found the lowering look up by its spelling.

### Not checked

Names that a join or a loop binds (read, not run), `Self` in default bodies, sibling and nested `open`s, erasure and the backends. I didn't run the workspace suites, the whole `litmus-chapter13` corpus, the full Lean kernel test or the full type comparison. Lean and Rust ran on macOS.

<details><summary>The programs in Lean. Save in <code>lean/</code>, <code>lake build Proverb.CoreSpec.Export Proverb.CoreSpec.Instances Proverb.CoreSpec.KernelLitmus</code>, then <code>lake env lean --run</code>. The first and the third print <code>ok</code>, and should not.</summary>

```lean
import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Instances
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
def T : KTm := c "Bool.true"
def F : KTm := c "Bool.false"
def nat : KTm := c "Nat"
def type1 : KTy := .ty (.sort 1)
def yes : S := .ret (.const (.bool true)) []
/-- A value whose snapshot type is `A`. -/
def snapOf (A : KTm) : KTy := .ty (.shapeTy (.scalar A))
def arrow (A : KTm) : KTy := .ty (.pi A A)
def case_ (name : String) (sig : Sig) (body : S) (fns : List (String × Sig) := []) (bodies : List (String × S) := []) : TraitCase :=
  { name, expect := "?", impls := [flagImpl], fns := ("pair_get", pairGetSig) :: fns, bodies := ("pair_get", pairGetBody) :: bodies, sig, body }
def claims (A : KTy) : Sig := { ret := .owned .bool, gives := [("pf", A)] }
/-- 1. `bad` binds `n`. -/
def falseIsTrue (name n : String) : TraitCase :=
  case_ name (claims (.ty (eq boolTy F T)))
    (.letE "f" (snapOf boolTy) F (.var "r" .bool (.assign (loc "r")
      (.call { callee := .fn "bad", indices := [boolTy, v "f", T] } [] [] ["q"] []) (.ret (.copy (loc "r")) [.term (v "q")]))))
    [("bad", { claims (.ty (eq (v "A") (.model (v "x") nat) (v "y"))) with
        generic := [("A", type1), ("x", snapOf (v "A")), ("y", .ty (v "A"))] })]
    [("bad", .letE n (arrow (v "A")) (.lam (v "A") (v "y")) (.ret (.const (.bool false)) [.term (refl (v "A") (v "y"))]))]
/-- 2. One body, and no function with a type parameter. -/
def tag (k : KTm) : Ty := .named "Tag" [] [k] []
def oneBody (name n : String) : TraitCase :=
  case_ name { ret := .owned (tag (.nat 2)) }
    (.letE "A" type1 nat (.letE "x" (snapOf (v "A")) (.nat 1)
      (.var "r" (tag (.model (v "x") boolTy)) (.assign (loc "r") (.call { callee := .fn "one" } [] [] [] [])
        (.letE n (arrow nat) (.lam nat (.nat 2)) (.ret (.move (loc "r")) []))))))
    [("one", { ret := .owned (tag (.nat 1)) })]
/-- 3. An `open` that is refused anyway. -/
def opens (name : String) (U : Ty) (xs : List String) : TraitCase :=
  case_ name { ret := .owned .bool } yes [("f", { params := [("x", .shr, U)], ret := .owned .bool })] [("f", .openAny (loc "x") U xs [] yes)]
def anyFlag : Ty := .any [([("Flag", [], [])], {})] [] (.param (anyBinder 0 0))
def all : List TraitCase :=
  [ falseIsTrue "false === true, A::model_of" "A::model_of", falseIsTrue "the same, A::other" "A::other",
    oneBody "Tag<1> to Tag<2>, A::model_of" "A::model_of", oneBody "the same, A::other" "A::other",
    opens "open with a name too many" anyFlag ["S", "T::x"], opens "open of a bool" .bool ["T::x"] ]
def main (_args : List String) : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P := withDecls base
  for t in all do
    IO.println (match (traitProgram P t).check with
      | .ok _ => s!"{t.name}: ok"
      | .error e => s!"{t.name}: {e}")
```

Output:

```
false === true, A::model_of: ok
the same, A::other: bad: core.check.join: the proof for pf does not check
Tag<1> to Tag<2>, A::model_of: ok
the same, A::other: main: core.check.return: the result has another type
open with a name too many: f: core.any.open: the names differ in number from the binders
open of a bool: f: core.any.open: the place is not a trait value
```

</details>

🤖 Generated with [Claude Code](https://claude.com/claude-code)

