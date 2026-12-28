import Reference.Validity.BodyDirection

/-! Access to one fully resolved application. The ordinary resolver
supplies the distinct applicable candidates in the abstract environment.
A bodyless candidate still counts for uniqueness. The visible flag covers
the whole path and declaration, including imports and re-exports. The
application test is on the actual captured arguments, types and indices.
Permission plays no part in filtering the candidate list. -/
namespace Reference.Validity.BodyLookup
open OpeningAccess OpeningRecord

-- spec: logic.unfold.lookup logic.unfold.helpers
structure Input where
  visible : Bool
  coherent : Bool
  candidates : List (Option Request)

-- spec: logic.unfold.lookup logic.unfold.helpers
def Ready (i : Input) (r : Request) :=
  i.visible = true ∧ i.coherent = true ∧ i.candidates = [some r] ∧
    r.context.application r.args = true

-- spec: logic.unfold.lookup logic.unfold.helpers
def select (i : Input) : Option Request :=
  if i.visible && i.coherent then
    match i.candidates with
    | [some r] => if r.context.application r.args then some r else none
    | _ => none
  else none

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem selected (i : Input) (r : Request) : select i = some r ↔ Ready i r := by
  rcases i with ⟨v,c,rs⟩
  cases v <;> cases c <;> simp [select,Ready]
  match rs with
  | [some b] =>
    cases h : b.context.application b.args <;> simp [h] <;> rintro rfl <;> exact h
  | [] | none :: _ | some _ :: _ :: _ => simp

-- spec: logic.unfold.lookup logic.unfold.helpers
def Valid (c : Caller) (i : Input) (o : Receipt) :=
  ∃ r, Ready i r ∧ OpeningRecord.Valid c r o

-- spec: logic.unfold.lookup logic.unfold.helpers
def lookup (c : Caller) (i : Input) : Except Unit Receipt :=
  match select i with
  | some r => issue c r
  | none => .error ()

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem found (c : Caller) (i : Input) (o : Receipt) :
    lookup c i = .ok o ↔ Valid c i o := by
  simp only [lookup,Valid,← selected,← recorded]
  cases select i <;> simp

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem rejected (c : Caller) (i : Input) (u : Unit) :
    lookup c i = .error u ↔ ¬ ∃ o, Valid c i o := by
  cases u
  simp only [← found]
  cases lookup c i <;> simp

-- spec: logic.unfold.lookup logic.unfold.helpers
def stage (c : Caller) : Stage Input Receipt Unit :=
  ⟨Valid c,fun i _ => ¬ ∃ o, Valid c i o,lookup c,found c,rejected c⟩

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem earlier (i : Input) :
    (¬ ∃ r, Ready i r) → ∀ c, lookup c i = .error () := by
  intro no c
  apply (rejected ..).mpr
  rintro ⟨_,r,h,_⟩
  exact no ⟨r,h⟩

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem independent (a b : Caller) (i : Input) (x y : Receipt)
    (left : lookup a i = .ok x) (right : lookup b i = .ok y) : x = y := by
  rw [lookup] at left right
  cases h : select i <;> simp only [h,issue] at left right
  · contradiction
  split at left <;> split at right <;> first | contradiction | exact Except.ok.inj (left.symm.trans right)

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem named (c : Caller) (i : Input) (r : Request) (loc : Nat) (ready : Ready i r) :
    (∃ o, lookup c i = .ok o) ↔
      NameGrant.issue c ⟨loc,r.id,true,.definition r.origin (some r.supply)⟩ =
        some (.definition r.id r.supply) := by
  rw [lookup,(selected ..).mpr ready]
  simp only [issue,ready.2.2.2,NameGrant.issue]
  cases permits c r.origin <;> simp

-- spec: logic.unfold.context logic.unfold.lookup logic.unfold.helpers
theorem bodies (c : Caller) (i : Input) (r : Request) (ready : Ready i r) :
    (∃ o, lookup c i = .ok o) ↔ Descendant r.origin.home c.home ∧
      (r.origin.owner = .free ∨ ∃ v, r.origin.owner = .member v ∧ c.memberOf = some v) := by
  change _ ↔ Allowed c r.origin
  rw [← allowed,lookup,(selected ..).mpr ready]
  simp only [issue,ready.2.2.2]
  cases permits c r.origin <;> simp

-- spec: logic.unfold.context logic.unfold.lookup
theorem distinct (c : Caller) (i : Input) (r : Request) (o : Receipt)
    (ready : Ready i r) (ok : lookup c i = .ok o)
    (a : EquationPattern.Args r.supply.arity) (ne : a ≠ r.args) :
    EquationPattern.fill a (EquationPattern.head r.supply.arity r.id) ≠ o.equation.left := by
  rw [lookup,(selected ..).mpr ready] at ok
  exact fun eq => ne (captured c r o ((recorded ..).mp ok) a eq)

end Reference.Validity.BodyLookup
