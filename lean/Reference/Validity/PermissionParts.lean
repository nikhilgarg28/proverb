import Reference.Validity.PermissionType
import Reference.Validity.DropStatus

/-! The ordered leaf projection. It records repeated occurrences and
all parts on both sides. A call also keeps the original type to delimit
Merged sides and the position of each entry. -/
namespace Reference.Validity.PermissionParts
open PermissionType

-- spec: perm.tuple.parts
def parts : Ty → List Nat
  | .atom (.permission k) => [k]
  | .atom (.emptyNeed _) => []
  | .tuple xs => (xs.map parts).flatten
  | .merged l r => parts l ++ parts r

-- spec: perm.tuple.parts
inductive Parts : Ty → List Nat → Prop where
  | one : Parts (.atom (.permission k)) [k]
  | unmarked : Parts (.atom (.emptyNeed k)) []
  | tuple {ps : List (Ty × List Nat)} :
      (∀ p ∈ ps, Parts p.1 p.2) →
      Parts (.tuple (ps.map Prod.fst)) (ps.flatMap Prod.snd)
  | merged : Parts l xs → Parts r ys → Parts (.merged l r) (xs ++ ys)

-- spec: perm.tuple.parts
theorem visits (t : Ty) : Parts t (parts t) := by
  induction t using Shape.rec (motive_2 := fun xs =>
      ∀ x ∈ xs, Parts x (parts x)) with
  | nil _ h => cases h
  | cons _ _ ih tail a m =>
    rcases List.mem_cons.mp m with rfl | mem
    · exact ih
    · exact tail a mem
  | atom a => cases a <;> rw [parts] <;> constructor
  | merged _ _ l r => rw [parts]; exact .merged l r
  | tuple xs ih =>
    let ps := xs.map (fun x => (x,parts x))
    have ok : ∀ p ∈ ps, Parts p.1 p.2 := by
      intro p m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact ih x h
    rw [parts]
    simpa [ps,Function.comp_def,List.flatMap_def] using Parts.tuple ok

-- spec: perm.tuple.parts
theorem projected (t : Ty) (xs : List Nat) : parts t = xs ↔ Parts t xs := by
  constructor
  · rintro rfl; exact visits t
  · intro h
    induction h with
    | one | unmarked => rw [parts]
    | merged _ _ l r => rw [parts,l,r]
    | tuple _ ih =>
      rw [parts,List.map_map,List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left (fun x m => ih x m))

-- spec: perm.tuple.parts
def stage : Stage Ty (List Nat) Unit :=
  Stage.ofDecision (fun t => Except.ok (ε := Unit) (parts t)) Parts
    (fun t out => by rw [Except.ok.injEq,projected])

-- spec: perm.tuple.parts perm.lookup.normalize
def pipeline (d : Definitions) : Stage Request (List Nat) (Sum Unit Unit) :=
  lookup d stage

-- spec: perm.tuple.parts perm.lookup.normalize
theorem normalized (d : Definitions) (q : Request) (xs : List Nat) :
    (pipeline d).check q = .ok xs ↔ ∃ u, Resolves d q u ∧ Parts u xs :=
  searched d stage q xs

-- spec: perm.tuple.parts
inductive Empty : Ty → Prop where
  | unmarked : Empty (.atom (.emptyNeed k))
  | tuple : (∀ x ∈ xs, Empty x) → Empty (.tuple xs)
  | merged : Empty l → Empty r → Empty (.merged l r)

-- spec: perm.tuple.parts
theorem empty (t : Ty) : parts t = [] ↔ Empty t := by
  induction t using Shape.rec (motive_2 := fun xs =>
      ∀ x ∈ xs, parts x = [] ↔ Empty x) with
  | nil _ h => cases h
  | cons _ _ ih tail a m =>
    rcases List.mem_cons.mp m with rfl | mem
    · exact ih
    · exact tail a mem
  | atom a =>
    cases a with
    | permission => rw [parts]; constructor <;> intro h <;> cases h
    | emptyNeed => rw [parts]; exact ⟨fun _ => .unmarked,fun _ => rfl⟩
  | merged _ _ l r =>
    rw [parts,List.append_eq_nil_iff,l,r]
    exact ⟨fun h => .merged h.1 h.2,by intro h; cases h; exact ⟨by assumption,by assumption⟩⟩
  | tuple xs ih =>
    rw [parts,List.flatten_eq_nil_iff]
    constructor
    · exact fun h => .tuple fun x m => (ih x m).mp (h _ (List.mem_map_of_mem m))
    · intro h
      cases h with
      | tuple all =>
        intro ys m
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
        exact (ih x hx).mpr (all x hx)

-- spec: perm.tuple.parts values.drop.discard
def need (marked : Bool) (key : Nat) : Ty :=
  if marked then .atom (.permission key) else .atom (.emptyNeed key)

-- spec: perm.tuple.parts values.drop.discard
theorem unmarked (key : Nat) :
    parts (need false key) = [] ∧ need false key ≠ .tuple [] ∧
    parts (need true key) = [key] := by
  simp [need,parts]

-- spec: perm.tuple.parts values.drop.contract
def contract (shared mutable gives : Ty) : DropStatus.Contract :=
  ⟨parts shared,parts mutable,match gives with | .tuple [] => true | _ => false⟩

-- spec: perm.tuple.parts values.drop.contract values.drop.discard
theorem no_obligations (a b g : Ty) :
    DropStatus.classify (some (contract a b g)) = .discard ↔
      Empty a ∧ Empty b ∧ g = .tuple [] := by
  rw [DropStatus.iff_free,← empty,← empty]
  unfold DropStatus.Unconditional contract
  cases g with
  | tuple xs => cases xs <;> simp
  | _ => simp

end Reference.Validity.PermissionParts
