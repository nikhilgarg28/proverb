import Reference.Validity.RestateAccess

/-! Compare structurally and allow a single expansion at each original
application. An argument may itself contain a written application.
We never descend into the newly introduced body. Enumeration is
finite and retains all choices, including leaving the call intact.
Choosing one expansion greedily would lose legal spellings. -/
namespace Reference.Validity.RestateTerm
open RestateAccess EquationPattern SignatureCall

-- spec: gen.trait.contract.restate
def alternatives (c : Catalog) (f : Frame) (original actual : Expr) :=
  actual :: (expand c f original actual).toList

-- spec: gen.trait.contract.restate
theorem choices (c : Catalog) (f : Frame) (original actual out : Expr) :
    out ∈ alternatives c f original actual ↔ out = actual ∨ Opens c f original actual out := by
  simp [alternatives,Option.mem_toList,← expanded]

-- spec: gen.trait.contract.restate
def variants (c : Catalog) (f : Frame) : Expr → List Expr
  | .leaf a => alternatives c f (.leaf a) (.leaf a)
  | .app g x => (variants c f g).flatMap fun h =>
    (variants c f x).flatMap fun y => alternatives c f (.app g x) (.app h y)

-- spec: gen.trait.contract.restate
inductive Writes (c : Catalog) (f : Frame) : Expr → Expr → Prop where
  | leaf : Writes c f (.leaf a) (.leaf a)
  | constant : Opens c f (.leaf a) (.leaf a) out → Writes c f (.leaf a) out
  | app : Writes c f g h → Writes c f x y → Writes c f (.app g x) (.app h y)
  | call : Writes c f g h → Writes c f x y → Opens c f (.app g x) (.app h y) out →
      Writes c f (.app g x) out

-- spec: gen.trait.contract.restate
theorem generated (c : Catalog) (f : Frame) (original out : Expr) :
    out ∈ variants c f original ↔ Writes c f original out := by
  constructor
  · induction original generalizing out with
    | leaf =>
      rw [variants,choices]
      rintro (rfl | h)
      · exact .leaf
      · exact .constant h
    | app _ _ l r =>
      simp only [variants,List.mem_flatMap,choices]
      rintro ⟨_,a,_,b,rfl|ok⟩
      · exact .app (l _ a) (r _ b)
      · exact .call (l _ a) (r _ b) ok
  · intro proof
    induction proof with
    | leaf => exact (choices ..).mpr (.inl rfl)
    | constant h => exact (choices ..).mpr (.inr h)
    | app _ _ l r =>
      simp only [variants,List.mem_flatMap,choices]
      exact ⟨_,l,_,r,.inl rfl⟩
    | call _ _ h l r =>
      simp only [variants,List.mem_flatMap,choices]
      exact ⟨_,l,_,r,.inr h⟩

-- spec: gen.trait.contract.restate
theorem unchanged (c : Catalog) (f : Frame) (e : Expr) :
    e ∈ variants c f e := by
  apply (generated ..).mpr
  induction e with
  | leaf => exact .leaf
  | app _ _ l r => exact .app l r

-- spec: gen.trait.contract.restate
def compare (c : Catalog) (f : Frame) (original out : Expr) : Except Unit Expr :=
  if out ∈ variants c f original then .ok out else .error ()

-- spec: gen.trait.contract.restate
theorem compared (c : Catalog) (f : Frame) (original written out : Expr) :
    compare c f original written = .ok out ↔ Writes c f original written ∧ written = out := by
  simp only [compare,guard_success,generated,Except.ok.injEq]

-- spec: gen.trait.contract.restate
def stage (c : Catalog) (f : Frame) (original : Expr) : Stage Expr Expr Unit :=
  Stage.ofDecision (compare c f original)
    (fun written out => Writes c f original written ∧ written = out) (compared c f original)

-- spec: gen.trait.contract.restate
theorem denied (c : Catalog) (f : Frame) (original written : Expr) :
    compare c f original written = .error () ↔ ¬ Writes c f original written := by
  simp [compare,← generated]

end Reference.Validity.RestateTerm
