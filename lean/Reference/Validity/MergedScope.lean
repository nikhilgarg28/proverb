import Reference.Validity.MergedLookup

/-! A path names a logical place, even if it ultimately lowers to an
address shared with another part. The surrounding scope supplies the
resolved identity, name status, and ordinary eligibility at the call.
Explicit argument reservations apply to each candidate path. -/
namespace Reference.Validity.MergedScope
open PermissionType BorrowSearch BorrowReserve BorrowWritten
open MergedPlace (Path child)
open UnitOperand (Borrow)

-- spec: perm.merged
structure Env where
  id : Path → Nat
  named : Path → Bool
  allowed : Borrow → Path → Bool
  reserved : List Operand

-- spec: perm.merged
structure Held where
  path : Path
  mode : Borrow
  key : Nat

-- spec: perm.merged
structure Scope where
  recent : List Held
  owners : List (List MergedSide.Side)

-- spec: perm.merged
def empty : Scope := ⟨[],[]⟩

-- spec: perm.merged
def overlay (newer older : Scope) : Scope :=
  ⟨newer.recent ++ older.recent,newer.owners ++ older.owners⟩

-- spec: perm.merged
def gather (declarations : List Scope) : Scope :=
  declarations.foldl (fun previous next => overlay next previous) empty

-- spec: perm.merged
theorem newest (xs : List Scope) (s : Scope) :
    gather (xs ++ [s]) = overlay s (gather xs) := by simp [gather]

-- spec: perm.merged
theorem collected (xs : List Scope) :
    gather xs = ⟨xs.reverse.flatMap Scope.recent,xs.reverse.flatMap Scope.owners⟩ := by
  conv => lhs; rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons s ys ih => rw [List.reverse_cons,newest,ih]; rfl

-- spec: perm.merged
def candidate (e : Env) (h : Held) : PermissionChoice.Candidate :=
  ⟨e.id h.path,e.named h.path,.atom (.permission h.key)⟩

-- spec: perm.merged
def available (e : Env) (k : Borrow) (h : Held) : Bool :=
  (decide (k = .shared) || decide (h.mode = .exclusive)) &&
    e.allowed k h.path && e.reserved.all (free k h.path)

-- spec: perm.merged
theorem eligibility (e : Env) (k : Borrow) (h : Held) :
    available e k h = true ↔ (k = .shared ∨ h.mode = .exclusive) ∧
      e.allowed k h.path = true ∧ ∀ a ∈ e.reserved, Free k h.path a := by
  simp only [available,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true,free_iff,and_assoc]

-- spec: perm.merged
def shelf (e : Env) (s : Scope) : Shelf :=
  ⟨s.recent.map (candidate e),fun k x =>
    s.recent.any (fun h => decide (e.id h.path = x.place) && available e k h)⟩

-- spec: perm.merged
theorem exact_place {e : Env} {s : Scope} {h : Held} (unique : ∀ x ∈ s.recent, ∀ y ∈ s.recent, e.id x.path = e.id y.path → x = y)
    (m : h ∈ s.recent) (k : Borrow) :
    (shelf e s).available k (candidate e h) = true ↔ available e k h = true := by
  simp only [shelf,candidate,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,p,eq,ok⟩; rw [← unique x p h m eq]; exact ok
  · exact fun ok => ⟨h,m,rfl,ok⟩

-- spec: perm.merged
def frame (e : Env) (s : Scope) : MergedSide.Frame := ⟨shelf e s,s.owners⟩

-- spec: perm.merged
def sideOf (e : Env) (s : Scope) : MergedSide.Side :=
  if s.owners.isEmpty then MergedSide.flat (shelf e s) else MergedLookup.close (frame e s)

-- spec: perm.merged
theorem plain (e : Env) (s : Scope) (flat : s.owners = []) (ns : List BorrowParts.Need)
    (bs : List Binding) :
    (sideOf e s).solve.check ns = .ok bs ↔ BorrowSequence.Supplies (shelf e s) ns bs := by
  rw [Stage.accepts,sideOf,flat]; rfl

-- spec: perm.merged
theorem nested (e : Env) (s : Scope) (has : s.owners ≠ []) (ns : List BorrowParts.Need)
    (bs : List Binding) :
    (sideOf e s).solve.check ns = .ok bs ↔ MergedLookup.Valid (frame e s) ns bs := by
  rw [Stage.accepts,sideOf,ite_eq_right (by simpa using has)]; rfl

-- spec: perm.merged
structure Piece where
  body : Scope
  sides : List MergedSide.Side

-- spec: perm.merged
def ordinary (e : Env) (s : Scope) : Piece := ⟨s,[sideOf e s]⟩

-- spec: perm.merged
def pair (e : Env) : Borrow → Piece → Piece → Piece
  | .shared,l,r => ordinary e (overlay r.body l.body)
  | .exclusive,l,r => ⟨⟨[],[l.sides ++ r.sides]⟩,l.sides ++ r.sides⟩

-- spec: perm.merged
def fields (p : Path) (i : Nat) : List (Path → Piece) → List Scope
  | [] => []
  | f :: fs => (f (p ++ [.slot i])).body :: fields p (i+1) fs

-- spec: perm.merged
theorem indexed (p : Path) (i : Nat) (fs : List (Path → Piece)) :
    fields p i fs = (fs.zipIdx i).map (fun x => (x.1 (p ++ [.slot x.2])).body) := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih => rw [fields,List.zipIdx_cons,List.map_cons,ih]

-- spec: perm.merged
def project (e : Env) (k : Borrow) : Ty → Path → Piece
  | .atom (.permission n) => fun p => ordinary e ⟨[⟨p,k,n⟩],[]⟩
  | .atom (.emptyNeed _) => fun _ => ordinary e empty
  | .tuple ts => fun p => ordinary e (gather (fields p 0 (ts.map (project e k))))
  | .merged l r => fun p =>
    pair e k (project e k l (child p .left)) (project e k r (child p .right))

-- spec: perm.merged
theorem exclusive (e : Env) (p : Path) (a b : Ty) :
    let l := project e .exclusive a (child p .left)
    let r := project e .exclusive b (child p .right)
    project e .exclusive (.merged a b) p =
      ⟨⟨[],[l.sides ++ r.sides]⟩,l.sides ++ r.sides⟩ := by
  rw [project]; rfl

-- spec: perm.merged
theorem shared (e : Env) (p : Path) (a b : Ty) :
    (project e .shared (.merged a b) p).body =
      overlay (project e .shared b (child p .right)).body
        (project e .shared a (child p .left)).body := by
  rw [project]; rfl

-- spec: perm.merged
theorem tuple_boundary (e : Env) (p : Path) (ts : List Ty) :
    (project e .exclusive (.tuple ts) p).sides =
      [sideOf e (project e .exclusive (.tuple ts) p).body] := by
  rw [project]; rfl

end Reference.Validity.MergedScope
