import Reference.Validity.YieldTrace

/-! Align resolved return parts with the declaration, including
borrowed entries of gives. The ordinary operand judgment supplies
the non-place identities. The layout records their positions even
when several are combined into one Core operand. -/
namespace Reference.Validity.YieldColumns
open YieldBase SepPath

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
abbrev Layout := List (Option Loan)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
inductive Piece where
  | place (p : Place)
  | value (identity : Nat)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
abbrev Port := Loan × Place

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
structure View where
  places : List Port
  values : List Nat

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def empty : View := ⟨[],[]⟩

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def prepend (m : Loan) (p : Place) (v : View) : View :=
  {v with places := (m,p) :: v.places}

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def keep (n : Nat) (v : View) : View :=
  {v with values := n :: v.values}

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
inductive Columns : Layout → List Piece → View → Prop where
  | nil : Columns [] [] empty
  | place : Columns ns ps v → Columns (some m :: ns) (.place p :: ps) (prepend m p v)
  | value : Columns ns ps v → Columns (none :: ns) (.value n :: ps) (keep n v)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def align : Layout → List Piece → Except Unit View
  | [],[] => .ok empty
  | some m :: ns,.place p :: ps => (align ns ps).map (prepend m p)
  | none :: ns,.value n :: ps => (align ns ps).map (keep n)
  | [],_ :: _ | _ :: _,[] | none :: _,.place _ :: _ | some _ :: _,.value _ :: _ => .error ()

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
theorem aligned (ds : Layout) (ps : List Piece) (v : View) :
    align ds ps = .ok v ↔ Columns ds ps v := by
  constructor
  · induction ds generalizing ps v with
    | nil => cases ps <;> intro a <;> cases a; exact .nil
    | cons d ds ih =>
      cases ps with
      | nil => cases d <;> intro a <;> cases a
      | cons p ps =>
        cases d <;> cases p <;> rw [align] <;> try (intro h; cases h; done)
        all_goals
          cases eq : align ds ps with
          | error => intro a; cases a
          | ok r => intro a; cases a; first | exact .value (ih _ _ eq) | exact .place (ih _ _ eq)
  · intro h
    induction h <;> simp_all [align,Except.map]

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def stage (ds : Layout) := Stage.ofDecision (align ds) (Columns ds) (aligned ds)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def extract : Piece → Option Place
  | .place p => some p
  | .value _ => none

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def own : Piece → Option Nat
  | .value n => some n
  | .place _ => none

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
theorem positions (h : Columns ds ps v) :
    v.places.map Prod.fst = ds.filterMap id ∧
    v.places.map Prod.snd = ps.filterMap extract ∧
    v.values = ps.filterMap own ∧ ds.length = ps.length := by
  induction h <;> simp_all [empty,prepend,keep,extract,own,List.filterMap_cons]

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
theorem borrowed (h : Columns ds ps v) (m : Loan) :
    some m ∈ ds ↔ ∃ p, (m,p) ∈ v.places := by
  have eq := congrArg (fun l => m ∈ l) (positions h).1
  simpa [List.mem_filterMap,eq_comm] using Iff.symm (Iff.of_eq eq)

end Reference.Validity.YieldColumns
