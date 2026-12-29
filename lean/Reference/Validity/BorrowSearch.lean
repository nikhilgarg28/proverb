import Reference.Validity.BorrowParts

/-! A shelf is an ordinary scope or one side of a mutable Merged
borrow, newest first. The external place rules and all explicit
reservations are already reflected in availability. An omitted part
can reuse an earlier exclusive selection only across a side boundary
inside its own entry. -/
namespace Reference.Validity.BorrowSearch
open MergedPlace BorrowParts PermissionChoice
open UnitOperand (Borrow)

-- spec: perm.merged perm.tuple.parts
inductive Opposite : Path → Path → Prop where
  | split : s ≠ t → Opposite (.side s :: xs) (.side t :: ys)
  | descend : Opposite xs ys → Opposite (e :: xs) (e :: ys)

-- spec: perm.merged perm.tuple.parts
def sides : Edge → Edge → Bool
  | .side _,.side _ => true
  | _,_ => false

-- spec: perm.merged perm.tuple.parts
def across : Path → Path → Bool
  | e :: xs,f :: ys => if e = f then across xs ys else sides e f
  | _,_ => false

-- spec: perm.merged perm.tuple.parts
theorem different (p q : Path) : across p q = true ↔ Opposite p q := by
  constructor
  · induction p generalizing q with
    | nil => cases q <;> simp [across]
    | cons e xs ih =>
      cases q with
      | nil => simp [across]
      | cons f ys =>
        rw [across]
        by_cases h : e = f
        · subst f; simp only [↓reduceIte]; exact fun x => .descend (ih _ x)
        · rw [ite_eq_right h]
          cases e <;> cases f <;> simp [sides]
          exact .split fun eq => h (congrArg _ eq)
  · intro h
    induction h with
    | split ne => simp [across,sides,ne]
    | descend _ ih => simp [across,ih]

-- spec: perm.merged perm.tuple.parts core.check.merged
theorem conflicts_in_body (h : Opposite p q) : ¬ DisjointPaths p q := by
  rw [← separated]
  induction h with
  | split ne => simp [separate,slots,ne]
  | descend _ ih => simp [separate,ih]

-- spec: perm.merged perm.tuple.parts
structure Binding where
  need : Need
  place : Nat

-- spec: perm.merged perm.tuple.parts perm.tuple
def Compatible (x y : Binding) :=
  x.place ≠ y.place ∨ (x.need.kind = .shared ∧ y.need.kind = .shared) ∨
    (x.need.entry = y.need.entry ∧ Opposite x.need.path y.need.path)

-- spec: perm.merged perm.tuple.parts perm.tuple
def allow (x y : Binding) : Bool :=
  decide (x.place ≠ y.place) || ((decide (x.need.kind = .shared) && decide (y.need.kind = .shared)) ||
    (decide (x.need.entry = y.need.entry) && across x.need.path y.need.path))

-- spec: perm.merged perm.tuple.parts perm.tuple
theorem allowed (x y : Binding) : allow x y = true ↔ Compatible x y := by
  simp only [allow,Compatible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,different]

-- spec: perm.merged perm.tuple.parts
theorem exclusive {x y : Binding} (h : Compatible x y) (same : x.place = y.place)
    (write : x.need.kind = .exclusive ∨ y.need.kind = .exclusive) :
    x.need.entry = y.need.entry ∧ Opposite x.need.path y.need.path := by
  rcases h with bad | both | sides
  · exact False.elim (bad same)
  · rcases write with a | b
    · cases a.symm.trans both.1
    · cases b.symm.trans both.2
  · exact sides

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
structure Shelf where
  recent : List Candidate
  available : Borrow → Candidate → Bool

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
def scope (s : Shelf) (prior : List Binding) (n : Need) : Scope :=
  ⟨s.recent,fun x => s.available n.kind x && prior.all (allow ⟨n,x.place⟩)⟩

-- spec: perm.merged perm.tuple.parts
def required (n : Need) : PermissionType.Ty := .atom (.permission n.key)

-- spec: perm.merged perm.tuple.parts fn.contract.find fn.contract.find.choice
def FitsPart (s : Shelf) (prior : List Binding) (n : Need) (x : Candidate) :=
  x.type = required n ∧ s.available n.kind x = true ∧
    ∀ y ∈ prior, Compatible ⟨n,x.place⟩ y

-- spec: perm.merged perm.tuple.parts fn.contract.find fn.contract.find.choice
theorem fits (s : Shelf) (prior : List Binding) (n : Need) (x : Candidate) :
    Fits (scope s prior n) (required n) x ↔ FitsPart s prior n x := by
  simp only [Fits,scope,Bool.and_eq_true,List.all_eq_true,allowed,FitsPart]

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
inductive Pick (s : Shelf) (prior : List Binding) (n : Need) : Option Nat → Prop where
  | hit : Chooses (scope s prior n) (required n) x → Pick s prior n (some x.place)
  | miss : (∀ x ∈ s.recent, ¬ FitsPart s prior n x) → Pick s prior n none

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
def atKey (s : Scope) (n : Need) (x : Candidate) : Bool :=
  match x.type with
  | .atom (.permission key) => decide (key = n.key) && s.eligible x
  | _ => false

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem equivalent (s : Scope) (n : Need) :
    atKey s n = test s (required n) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [exact_type,Fits]
  rcases x with ⟨_,_,(_|_)|_|⟨_,_⟩⟩ <;> simp [atKey,required]

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
def pick (s : Shelf) (prior : List Binding) (n : Need) : Option Nat :=
  let testKey := atKey (scope s prior n) n
  match s.recent.find? (fun x => !x.named && testKey x) with
  | some x => some x.place
  | none => (s.recent.find? testKey).map Candidate.place

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem ordinary (s : Shelf) (prior : List Binding) (n : Need) :
    pick s prior n = (choose (scope s prior n) (required n)).map Candidate.place := by
  rw [pick,equivalent,choose,show (scope s prior n).recent = s.recent from rfl]
  change (match s.recent.find? (unnamedTest (scope s prior n) (required n)) with
    | some x => some x.place
    | none => _) = _
  cases s.recent.find? (unnamedTest (scope s prior n) (required n)) <;> rfl

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem picked (s : Shelf) (prior : List Binding) (n : Need) (p : Option Nat) :
    pick s prior n = p ↔ Pick s prior n p := by
  rw [ordinary]
  constructor
  · rintro rfl
    cases h : choose (scope s prior n) (required n) with
    | some x => exact .hit ((chosen ..).mp h)
    | none => exact .miss fun x m ok => (unavailable ..).mp h x m ((fits ..).mpr ok)
  · intro h
    cases h with
    | hit ok => rw [(chosen ..).mpr ok]; rfl
    | miss no =>
      rw [(unavailable ..).mpr (fun x m ok => no x m ((fits ..).mp ok))]; rfl

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem taken_part {p : Nat} (h : Pick s prior n (some p)) :
    (∃ x ∈ s.recent, x.place = p ∧ x.type = required n ∧ s.available n.kind x = true) ∧
    ∀ y ∈ prior, Compatible ⟨n,p⟩ y := by
  cases h with
  | hit ok =>
    obtain ⟨m,good⟩ := taken ok
    obtain ⟨t,yes,clear⟩ := (fits ..).mp good
    exact ⟨⟨_,m,rfl,t,yes⟩,clear⟩

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem missing (s : Shelf) (prior : List Binding) (n : Need) :
    pick s prior n = none ↔ ∀ x ∈ s.recent, ¬ FitsPart s prior n x := by
  rw [picked]
  exact ⟨fun h => by cases h; assumption,fun no => .miss no⟩

end Reference.Validity.BorrowSearch
