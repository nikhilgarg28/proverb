import Reference.Validity.YieldConsumer
import Reference.Validity.BundleExit

/-! A typed binding pattern has one slot per result. An alias is a projection of the invocation, with the original place and chosen loan mode. The ordinary value slots stay outside the hold. -/
namespace Reference.Validity.BundlePattern
open YieldBase YieldColumns YieldConsumer

-- spec: values.alias.tuple elab.accessor-extent
inductive Slot where
  | alias (group : Nat) (m : Loan) (p : SepPath.Place)
  | value (n : Nat)

variable (key : Nat) (m : Loan)

-- spec: values.alias.tuple elab.accessor-extent
def slot : Piece → Slot
  | .place p => .alias key m p
  | .value n => .value n

-- spec: values.alias.tuple elab.accessor-extent
def placed : Slot → Option (Nat × Loan × SepPath.Place)
  | .alias k a p => some (k,a,p)
  | .value _ => none

-- spec: values.alias.tuple elab.accessor-extent
def owned : Slot → Option Nat
  | .value n => some n
  | .alias .. => none

-- spec: values.alias.tuple elab.accessor-extent
def project : Slot → Binding
  | .alias _ a p => .alias a p
  | .value n => .owned n

-- spec: values.alias.tuple elab.accessor-extent
def Names (arity : Nat) (pieces : List Piece) (out : List Slot) :=
  arity = pieces.length ∧ out = pieces.map (slot key m)

-- spec: values.alias.tuple elab.accessor-extent
def unpack (arity : Nat) (pieces : List Piece) : Except Unit (List Slot) :=
  if arity = pieces.length then .ok (pieces.map (slot key m)) else .error ()

-- spec: values.alias.tuple elab.accessor-extent
theorem unpacked (arity : Nat) (ps : List Piece) (out : List Slot) :
    unpack key m arity ps = .ok out ↔ Names key m arity ps out := by
  rw [unpack,guard_success,Except.ok.injEq,Names,eq_comm (a := out)]

-- spec: values.alias.tuple elab.accessor-extent
def stage (arity : Nat) :=
  Stage.ofDecision (unpack key m arity) (Names key m arity) (unpacked key m arity)

-- spec: values.alias.tuple elab.accessor-extent
theorem consumer (h : Names key m n ps out) (drop : Nat → Prop) [DecidablePred drop] :
    (YieldConsumer.stage drop ps).check (.bind n (some m)) =
      .ok (.bindings (out.map project)) := by
  rcases h with ⟨rfl,rfl⟩
  have eq : project ∘ slot key m = bindPart (some m) := by funext x; cases x <;> rfl
  rw [List.map_map,eq,Stage.accepts]; exact .bind

-- spec: values.alias.tuple elab.accessor-extent
theorem columns (h : Names key m n ps out) (a : Columns ds ps view) :
    out.filterMap placed = view.places.map (fun p => (key,m,p.2)) ∧
    out.filterMap owned = view.values := by
  rcases h with ⟨rfl,rfl⟩
  induction a <;> simp_all [empty,prepend,keep,placed,owned,slot,List.filterMap_cons]

-- spec: values.alias.tuple elab.accessor-extent
theorem at_place (h : Names key m n ps out) {i : Nat} (atPos : ps[i]? = some (.place p)) :
    out[i]? = some (.alias key m p) := by
  rw [h.2,List.getElem?_map,atPos]; rfl

-- spec: values.alias.tuple elab.accessor-extent
theorem at_value (h : Names key m n ps out) {i : Nat} (atPos : ps[i]? = some (.value v)) :
    out[i]? = some (.value v) := by
  rw [h.2,List.getElem?_map,atPos]; rfl

-- spec: values.alias.tuple elab.accessor-extent
theorem no_take (h : Names key m n ps out) (store : SepPath.Place → A) :
    (out.filterMap placed).map (fun a => store a.2.2) =
      (ps.filterMap extract).map store := by
  rcases h with ⟨rfl,rfl⟩
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp_all [extract,placed,slot,List.filterMap_cons]

end Reference.Validity.BundlePattern
