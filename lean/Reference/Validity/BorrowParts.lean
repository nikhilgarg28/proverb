import Reference.Validity.MergedLoan

/-! Borrowed requests after specialization. The entry number survives
decomposition. Within the entry a tuple index is distinct from a Merged
edge. A shared Merged has the same requests as a shared pair. -/
namespace Reference.Validity.BorrowParts
open PermissionType MergedPlace
open UnitOperand (Borrow)

-- spec: perm.tuple.parts perm.merged
abbrev Part := Path × Nat

-- spec: perm.tuple.parts perm.merged
def under (e : Edge) (xs : List Part) : List Part :=
  xs.map fun x => (e :: x.1,x.2)

-- spec: perm.tuple.parts
def fields (i : Nat) : List (List Part) → List Part
  | [] => []
  | x :: xs => under (.slot i) x ++ fields (i+1) xs

-- spec: perm.tuple.parts
theorem numbered (i : Nat) (xs : List (List Part)) :
    fields i xs = (xs.zipIdx i).flatMap (fun p => under (.slot p.2) p.1) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [fields,List.zipIdx_cons,List.flatMap_cons,ih]

-- spec: perm.tuple.parts perm.merged perm.tuple
def combine : Borrow → List Part → List Part → List Part
  | .exclusive,x,y => under (.side .left) x ++ under (.side .right) y
  | .shared,x,y => fields 0 [x,y]

-- spec: perm.tuple.parts perm.merged
def expand (k : Borrow) : Ty → List Part
  | .atom (.permission n) => [([],n)]
  | .atom (.emptyNeed _) => []
  | .tuple xs => fields 0 (xs.map (expand k))
  | .merged a b => combine k (expand k a) (expand k b)

-- spec: perm.tuple.parts perm.merged
inductive Expands (k : Borrow) : Ty → List Part → Prop where
  | leaf : Expands k (.atom (.permission n)) [([],n)]
  | empty : Expands k (.atom (.emptyNeed n)) []
  | tuple {pairs : List (Ty × List Part)} :
    (∀ p ∈ pairs, Expands k p.1 p.2) →
    Expands k (.tuple (pairs.map Prod.fst)) (((pairs.map Prod.snd).zipIdx 0).flatMap (fun p => under (.slot p.2) p.1))
  | shared : k = .shared → Expands k a xs → Expands k b ys →
    Expands k (.merged a b) (fields 0 [xs,ys])
  | exclusive : k = .exclusive → Expands k a xs → Expands k b ys →
    Expands k (.merged a b) (under (.side .left) xs ++ under (.side .right) ys)

-- spec: perm.tuple.parts perm.merged
theorem visits (k : Borrow) (t : Ty) : Expands k t (expand k t) := by
  induction t using Shape.rec (motive_2 := fun ts => ∀ t ∈ ts, Expands k t (expand k t)) with
  | nil _ h => cases h
  | cons _ _ head tail t h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact head
    · exact tail t h
  | atom n => cases n <;> rw [expand] <;> constructor
  | merged _ _ a b =>
    rw [expand]
    cases k
    · exact .shared rfl a b
    · exact .exclusive rfl a b
  | tuple ts ih =>
    let pairs := ts.map (fun t => (t,expand k t))
    have all : ∀ p ∈ pairs, Expands k p.1 p.2 := by
      intro p m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact ih x h
    rw [expand,numbered]
    simpa [pairs, Function.comp_def] using Expands.tuple all

-- spec: perm.tuple.parts perm.merged
theorem expanded (k : Borrow) (t : Ty) (xs : List Part) :
    expand k t = xs ↔ Expands k t xs := by
  constructor
  · rintro rfl; exact visits k t
  · intro h
    induction h with
    | leaf | empty => rw [expand]
    | tuple _ ih =>
      rw [expand,List.map_map,← numbered]
      exact congrArg (fields _) (List.map_congr_left fun x m => ih x m)
    | shared h _ _ l r | exclusive h _ _ l r => rw [expand,l,r,h]; rfl

-- spec: perm.tuple.parts perm.merged
def stage (k : Borrow) : Stage Ty (List Part) Unit :=
  Stage.ofDecision (fun t => Except.ok (ε := Unit) (expand k t)) (Expands k)
    (fun t xs => by rw [Except.ok.injEq,expanded])

-- spec: perm.tuple.parts perm.lookup.normalize perm.merged
def pipeline (d : Definitions) (k : Borrow) := lookup d (stage k)

-- spec: perm.tuple.parts perm.merged
theorem field_keys (i : Nat) (xs : List (List Part)) :
    (fields i xs).map Prod.snd = (xs.map (List.map Prod.snd)).flatten := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [fields,under,ih,Function.comp_def]

-- spec: perm.tuple.parts perm.merged
theorem keys {k : Borrow} (h : Expands k t xs) :
    xs.map Prod.snd = PermissionParts.parts t := by
  induction h with
  | leaf | empty => rw [PermissionParts.parts]; rfl
  | tuple _ ih =>
    rw [← numbered,PermissionParts.parts,field_keys,List.map_map,List.map_map]
    exact congrArg List.flatten (List.map_congr_left fun x m => ih x m)
  | shared _ _ _ l r => simp [field_keys,l,r,PermissionParts.parts]
  | exclusive _ _ _ l r => simp [under,Function.comp_def,l,r,PermissionParts.parts]

-- spec: perm.tuple.parts perm.merged core.check.merged
theorem placeholder (k : Borrow) (t : Ty) (os : MergedLoan.Others) :
    expand k t = [] ↔ (MergedLoan.pipeline k t os).check .none = .ok .empty := by
  rw [MergedLoan.nothing,← PermissionParts.empty,← keys (visits k t),List.map_eq_nil_iff]

-- spec: perm.merged perm.tuple
theorem shared_pair (a b : Ty) :
    expand .shared (.merged a b) = expand .shared (.tuple [a,b]) := by
  rw [expand,expand]; rfl

-- spec: perm.tuple.parts perm.merged
structure Need where
  entry : Nat
  kind : Borrow
  path : Path
  key : Nat
  deriving DecidableEq

-- spec: perm.tuple.parts perm.merged
def requests (i : Nat) (k : Borrow) (t : Ty) : List Need :=
  (expand k t).map fun x => ⟨i,k,x.1,x.2⟩

-- spec: perm.tuple.parts perm.merged
theorem one_entry (i : Nat) (k : Borrow) (t : Ty) :
    (requests i k t).map Need.key = PermissionParts.parts t ∧
      ∀ n ∈ requests i k t, n.entry = i ∧ n.kind = k := by
  constructor
  · rw [requests,List.map_map]; exact keys (visits k t)
  · intro n m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact ⟨rfl,rfl⟩

end Reference.Validity.BorrowParts
