import Reference.Validity.YieldPick
import Reference.Validity.YieldReturn

/-! How an accessor result can be used. This is the shape
check after ordinary read, mode, and pattern typing. Projection
also checks all implicit discards. No constructor makes a tuple
of the ordinary values and the place names into an owned value. -/
namespace Reference.Validity.YieldConsumer
open YieldColumns YieldBase

-- spec: fn.accessor.one fn.accessor.mixed
inductive Site where
  | bind (arity : Nat) (asLoan : Option Loan)
  | project (index : Nat)
  | forward | keepWhole | argument | store

-- spec: fn.accessor.one fn.accessor.mixed
inductive Binding where
  | alias (m : Loan) (p : SepPath.Place)
  | read (p : SepPath.Place)
  | owned (n : Nat)

-- spec: fn.accessor.one fn.accessor.mixed
def bindPart (m : Option Loan) : Piece → Binding
  | .value n => .owned n
  | .place p => match m with
    | none => .read p
    | some a => .alias a p

-- spec: fn.accessor.one fn.accessor.mixed
inductive Result where
  | bindings (parts : List Binding)
  | selected (p : Piece) (atEnd : List Nat)
  | returned (parts : List Piece)

variable (drop : Nat → Prop) [DecidablePred drop]

-- spec: fn.accessor.one fn.accessor.mixed
inductive Use (drop : Nat → Prop) (ps : List Piece) : Site → Result → Prop where
  | bind : Use drop ps (.bind ps.length m) (.bindings (ps.map (bindPart m)))
  | project : YieldPick.Allowed drop ps i out → Use drop ps (.project i) (.selected out.1 out.2)
  | forward : Use drop ps .forward (.returned ps)

-- spec: fn.accessor.one fn.accessor.mixed
def applyAt (ps : List Piece) : Site → Except Unit Result
  | .bind arity m =>
    if arity = ps.length then .ok (.bindings (ps.map (bindPart m))) else .error ()
  | .project i => (YieldPick.pick drop i ps).map (fun out => .selected out.1 out.2)
  | .forward => .ok (.returned ps)
  | .keepWhole | .argument | .store => .error ()

-- spec: fn.accessor.one fn.accessor.mixed
theorem applied (ps : List Piece) (s : Site) (r : Result) :
    applyAt drop ps s = .ok r ↔ Use drop ps s r := by
  constructor
  · cases s with
    | bind n m =>
      rw [applyAt]
      split
      · rename_i eq; cases eq; intro h; cases h; exact .bind
      · intro h; cases h
    | project i =>
      rw [applyAt]
      cases h : YieldPick.pick drop i ps with
      | error => intro a; cases a
      | ok v => intro a; cases a; exact .project ((YieldPick.picked ..).mp h)
    | forward => intro h; cases h; exact .forward
    | keepWhole | argument | store => intro h; cases h
  · intro h
    cases h with
    | bind => simp [applyAt]
    | project a => rw [applyAt,(YieldPick.picked ..).mpr a]; rfl
    | forward => rfl

-- spec: fn.accessor.one fn.accessor.mixed
def stage (ps : List Piece) :=
  Stage.ofDecision (applyAt drop ps) (Use drop ps) (applied drop ps)

-- spec: fn.accessor.one fn.accessor.mixed
theorem second_class (ps : List Piece) :
    (stage drop ps).check .keepWhole = .error () ∧
    (stage drop ps).check .argument = .error () ∧
    (stage drop ps).check .store = .error () := ⟨rfl,rfl,rfl⟩

-- spec: fn.accessor.one fn.accessor.mixed
theorem ownership (ps : List Piece) (m : Option Loan) (i n : Nat) (h : ps[i]? = some (.value n)) :
    (ps.map (bindPart m))[i]? = some (.owned n) := by rw [List.getElem?_map,h]; rfl

-- spec: fn.accessor.one fn.accessor.mixed
theorem projection (ps : List Piece) (i : Nat)
    (ok : (stage drop ps).check (.project i) = .ok (.selected p ds)) :
    ps[i]? = some p ∧ (∀ n ∈ ds, drop n) := by
  have h : Use drop ps (.project i) (.selected p ds) := (Stage.accepts ..).mp ok
  cases h with
  | @project _ out chosen =>
    obtain ⟨l,r,rfl,rfl,_,all⟩ := chosen
    exact ⟨by simp,all⟩

end Reference.Validity.YieldConsumer
