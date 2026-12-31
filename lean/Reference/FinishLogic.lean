import Reference.FinishLower
import Proverb.CoreSpec.Exec

/-! A concrete instance for the tests, outside the judgments. No text
encoding of propositions. Only the represented terms have typing rules. -/
namespace Reference.Shared.Sample
open Proverb.CoreSpec

inductive Term where
  | var (x : String)
  | boundProof (i n : Nat)
  | apartProof (i j : Nat)
  | reflexivity (t : Term)
  | symmetry (proof : Term)
  | numeral (n : Nat)
  | value (c : Const)
  | field (base : Term) (f : String)
  | setField (base : Term) (f : String) (value : Term)
  | elem (base i : Term)
  | write (base i newValue : Term)
  | opaque
  deriving DecidableEq

def Term.readField (f : String) : Term → Term
  | .setField base name v => if f == name then v else base.readField f
  | t => .field t f

inductive SortOf where
  | equal (x y : Term)
  | snap | lt (i j : Term) | ne (i j : Term) | arm (cond : Term) (tag : String) | unavailable
  deriving DecidableEq

def infer (ctx : List (String × SortOf)) : Term → Option SortOf
  | .var x => ctx.lookup x
  | .boundProof i n => if i < n then some (.lt (.numeral i) (.numeral n)) else none
  | .apartProof i j => if i ≠ j then some (.ne (.numeral i) (.numeral j)) else none
  | .reflexivity t => some (.equal t t)
  | .symmetry p => do
    let .ne i j ← infer ctx p | none
    return .ne j i
  | _ => none

def lookup (ctx : List (String × SortOf)) (q : SortOf) : Option Term :=
  (ctx.find? fun p => decide (p.2 = q)).map (fun p => .var p.1)

def search : Search Term SortOf where
  fact ctx q := lookup ctx q <|> match q with
    | .ne i j => (lookup ctx (.ne j i)).map Term.symmetry
    | _ => none
  compute
    | .lt (.numeral i) (.numeral n) => if i < n then some (.boundProof i n) else none
    | .ne (.numeral i) (.numeral j) => if i ≠ j then some (.apartProof i j) else none
    | .equal x y => if x = y then some (.reflexivity x) else none
    | _ => none
  linear _ _ := none
  -- A join can lose facts, and lookup does not chain equalities. Distinct
  -- integer literals still give a definite negative answer.
  incomplete joined ctx goal := match goal with
    | .equal (.value (.int x ..)) (.value (.int y ..)) => x == y
    | .equal x y => joined || ctx.any fun (_,fact) => match fact with
      | .equal a b => decide (x = a ∨ x = b ∨ y = a ∨ y = b)
      | _ => false
    | _ => false

def logic : Logic Term SortOf where
  var := .var
  hasType ctx t A := infer ctx t = some A
  snap _ := .snap
  eqAt _ x y := some (.equal x y)
  subst σ A := match A with
    | .equal (.var x) (.var y) => .equal ((σ.terms.lookup x).getD (.var x)) ((σ.terms.lookup y).getD (.var y))
    | .equal (.var x) y => .equal ((σ.terms.lookup x).getD (.var x)) y
    | other => other
  substTm _ t := t
  mentionsFinal _ := false
  occurs _ _ := false
  occursTm x t := decide (t = .var x)
  typeVarContext _ _ := []
  conv _ _ A B := A = B
  convTy _ _ A B := A = B
  const := .value
  fnAddr _ := .opaque
  part
    | t, .field f => t.readField f
    | t, .elem i => .elem t i
    | _, _ => .opaque
  withPart
    | _, t, .field f, g => .setField t f (g (t.readField f))
    | _, t, .elem i, g => .write t i (g (.elem t i))
    | _, _, _, _ => .opaque
  len _ _ := .opaque
  count _ _ := .opaque
  lenOf
    | .lit n => .numeral n
    | .param x => .var x
  elem _ t i _ := .elem t i
  range _ _ _ _ _ := .opaque
  indexFits _ _ := .opaque
  struct _ fields := fields.foldl (fun base (name,v) => .setField base name v) .opaque
  variant _ _ _ := .opaque
  tuple _ _ := .opaque
  array _ _ := .opaque
  repeated _ _ _ := .opaque
  constParam := .var
  isVariant _ _ _ := .unavailable
  variantEq _ t v _ := .arm t v
  falseProp := .unavailable
  indexModel _ i := match i with
    | .value (.int (.ofNat n) _ false _) => .numeral n
    | _ => i
  primValue _ _ _ _ _ := none
  defined A _ := A
  inBounds := .lt
  rangeIn _ _ _ := .unavailable
  ne := .ne
  outside _ _ _ := .unavailable
  rangesApart _ _ _ _ := .unavailable

private theorem lookup_visible (hidden : List String) (ctx : List (String × SortOf)) (x : String)
    (found : (ctx.filter fun (name,_) => name ∉ hidden).lookup x = some ty) :
    ctx.lookup x = some ty := by
  have visible : x ∉ hidden := by
    obtain ⟨before,after,shape,_⟩ := List.lookup_eq_some_iff.mp found
    have member : (x,ty) ∈ ctx.filter (fun (name,_) => name ∉ hidden) := by
      rw [shape]
      simp
    exact of_decide_eq_true (List.mem_filter.mp member).2
  induction ctx with
  | nil => exact found
  | cons head rest ih =>
    obtain ⟨name,kind⟩ := head
    by_cases matchName : x = name
    · subst name
      simpa [visible] using found
    · have differs : (x == name) = false := beq_eq_false_iff_ne.mpr matchName
      by_cases excluded : name ∈ hidden
      · simpa [List.lookup_cons,differs] using ih (by simpa [excluded] using found)
      · simpa [List.lookup_cons,differs] using ih (by simpa [excluded,List.lookup_cons,differs] using found)

private theorem infer_visible (hidden : List String) (ctx : List (String × SortOf)) (proof : Term)
    (found : infer (ctx.filter fun (name,_) => name ∉ hidden) proof = some ty) :
    infer ctx proof = some ty := by
  induction proof generalizing ty with
  | var x => exact lookup_visible hidden ctx x found
  | boundProof i n => exact found
  | apartProof i j => exact found
  | reflexivity t => exact found
  | symmetry prior ih =>
    unfold infer at found ⊢
    cases premise : infer (ctx.filter fun (name,_) => name ∉ hidden) prior with
    | none =>
      rw [premise] at found
      cases found
    | some kind =>
      rw [premise] at found
      rw [ih premise]
      exact found
  | _ => cases found

theorem fragmentLogicLaws : LogicLaws logic := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro σ ty
    induction ty using Ty.rec (motive_2 := fun ts =>
      CTy.substAll σ.types (logic.substTm σ) (logic.subst σ) (logic.substEv σ) (Ty.coreFields ts)
        = Ty.coreFields ts) with
    | array elem n ih =>
      change CTy.array (logic.substTy σ elem.core) (.lit n) = .array elem.core (.lit n)
      rw [ih]
    | tuple ts ih =>
      change CTy.tuple (CTy.substAll σ.types (logic.substTm σ) (logic.subst σ) (logic.substEv σ)
        (Ty.coreFields ts)) = CTy.tuple (Ty.coreFields ts)
      rw [ih]
    | cons t ts elem rest =>
      change logic.substTy σ t.core ::
        CTy.substAll σ.types (logic.substTm σ) (logic.subst σ) (logic.substEv σ)
          (Ty.coreFields ts) = t.core :: Ty.coreFields ts
      rw [elem, rest]
    | _ => rfl
  · exact fun hidden ctx proof _ => infer_visible hidden ctx proof

-- The executable oracle for this concrete logic and these declarations.
-- This check is separate from the kernel-checked corpus certificates.
def oracle (w : World) : Oracle Term SortOf where
  memberBounds _ _ := true
  writtenLevelsOk _ _ := true
  levelsOk _ _ _ := true
  proofType _ := fun | .snap => false | _ => true
  hasType ctx t A := decide (infer ctx t = some A)
  conv _ _ a b := decide (a = b)
  convTy _ _ a b := a == b
  same _ a b := decide (a = b)
  implements _ _ := false
  proves _ _ _ _ := false
  copy := w.copies
  plain t := !w.cleanup t
  droppable := w.cleanup
  dependedOn _ _ := false
  destructible _ _ := true
  dropImpl := w.hasDrop
  complete _ := true
  erasable _ := false
  var := some ∘ Term.var

def checkedCore (p : Input) (task : Work (Body Term SortOf)) : Status := Id.run do
  match task.result with
  | .accept body =>
    match checkFn logic (declarations logic p.world) (oracle p.world) (p.header.sig logic) body with
    | .ok _ => return none
    | .error e => return some (.modelError s!"Core at {e.path}: {e}")
  | out => return status out

def checkedStatus (p : Input) : Status := checkedCore p (program logic search p)

def verdict (ps : List Input) : Status := ps.findSome? checkedStatus

end Reference.Shared.Sample
