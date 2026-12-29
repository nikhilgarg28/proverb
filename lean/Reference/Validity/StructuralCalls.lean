import Reference.Validity.Smaller

/-! A structural definition has one common position. Keep all such
positions in declaration order. A choice of recursion witness cannot
alter the actual arguments passed by any call. -/
namespace Reference.Validity.StructuralCalls
open Smaller

-- spec: logic.fn.total.nested logic.fn.total.prop
structure Call (n : Nat) where
  site : Nat
  argument : Fin n → Argument n

variable {n : Nat}

-- spec: logic.fn.total.nested logic.fn.total.prop
def Common (h : Header n) (calls : List (Call n)) (i : Fin n) :=
  ∀ c ∈ calls, Descends h i (c.argument i)

-- spec: logic.fn.total.nested logic.fn.total.prop
def eligible (h : Header n) (calls : List (Call n)) (i : Fin n) :=
  calls.all fun c => test h i (c.argument i)

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem eligible_iff (h : Header n) (cs : List (Call n)) (i : Fin n) :
    eligible h cs i = true ↔ Common h cs i := by
  simp [eligible,List.all_eq_true,smaller,Common]

-- spec: logic.fn.total.nested logic.fn.total.prop
inductive Keep (P : Fin n → Prop) : List (Fin n) → List (Fin n) → Prop where
  | nil : Keep P [] []
  | yes : P i → Keep P is js → Keep P (i :: is) (i :: js)
  | no : ¬ P i → Keep P is js → Keep P (i :: is) js

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem kept (h : Header n) (cs : List (Call n)) (is js : List (Fin n)) :
    is.filter (eligible h cs) = js ↔ Keep (Common h cs) is js := by
  constructor
  · rintro rfl
    induction is with
    | nil => constructor
    | cons i is ih =>
      rw [List.filter_cons]
      split
      · exact .yes ((eligible_iff ..).mp (by assumption)) ih
      · exact .no (mt (eligible_iff ..).mpr (by assumption)) ih
  · intro p
    induction p with
    | nil => rfl
    | yes ok _ ih => rw [List.filter_cons,ite_eq_left ((eligible_iff ..).mpr ok),ih]
    | no bad _ ih => rw [List.filter_cons,ite_eq_right (mt (eligible_iff ..).mp bad),ih]

-- spec: logic.fn.total.nested logic.fn.total.prop
def candidates (h : Header n) (cs : List (Call n)) : List (Fin n) :=
  (List.finRange n).filter (eligible h cs)

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem common (h : Header n) (cs : List (Call n)) (i : Fin n) :
    i ∈ candidates h cs ↔ Common h cs i := by
  simp [candidates,eligible_iff,List.mem_finRange]

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem no_common (h : Header n) (cs : List (Call n)) :
    candidates h cs = [] ↔ ∀ i, ¬ Common h cs i := by
  constructor
  · intro empty i ok
    have mem := (common ..).mpr ok
    rw [empty] at mem
    contradiction
  · intro no
    cases eq : candidates h cs with
    | nil => rfl
    | cons i is => exact (no i ((common h cs i).mp (by rw [eq]; exact .head _))).elim

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem reorder (h : Header n) (cs ds : List (Call n)) (same : cs.Perm ds) :
    candidates h cs = candidates h ds := by
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [eligible_iff,Common,same.mem_iff]

-- spec: logic.fn.total.nested logic.fn.total.prop
inductive Error where
  | P0312
  deriving DecidableEq

-- spec: logic.fn.total.nested logic.fn.total.prop
def structural (h : Header n) (cs : List (Call n)) : Except Error (List (Fin n)) :=
  if cs.isEmpty then .ok []
  else if (candidates h cs).isEmpty then .error .P0312 else .ok (candidates h cs)

-- spec: logic.fn.total.nested logic.fn.total.prop
def Valid (h : Header n) (cs : List (Call n)) (out : List (Fin n)) :=
  (cs = [] ∧ out = []) ∨
  (cs ≠ [] ∧ out ≠ [] ∧ Keep (Common h cs) (List.finRange n) out)

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem accepted (h : Header n) (cs : List (Call n)) (out : List (Fin n)) :
    structural h cs = .ok out ↔ Valid h cs out := by
  have eq := kept h cs (List.finRange n) out
  change candidates h cs = out ↔ _ at eq
  rw [structural,Valid,← eq]
  simp only [List.isEmpty_iff]
  split
  · rename_i empty; simp [empty,eq_comm]
  · rename_i full
    split
    · rename_i no; simp [full,no,eq_comm]
    · rename_i yes
      simp only [full,false_and,false_or,Except.ok.injEq]
      exact ⟨fun eq => ⟨full,eq ▸ yes,eq⟩,fun h => h.2.2⟩

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem rejected (h : Header n) (cs : List (Call n)) :
    structural h cs = .error .P0312 ↔ cs ≠ [] ∧ ∀ i, ¬ Common h cs i := by
  rw [structural,← no_common]
  simp only [List.isEmpty_iff]
  split <;> simp_all

-- spec: logic.fn.total.nested logic.fn.total.prop
def stage (h : Header n) : Stage (List (Call n)) (List (Fin n)) Error :=
  ⟨Valid h,fun cs _ => cs ≠ [] ∧ ∀ i, ¬ Common h cs i,
   structural h,accepted h,fun cs e => by cases e; exact rejected h cs⟩

-- spec: logic.fn.total.nested logic.fn.total.prop
theorem fixed (h : Header n) (cs : List (Call n)) (out : List (Fin n))
    (ok : structural h cs = .ok out) (recurs : cs ≠ []) :
    ∃ i ∈ out, Common h cs i := by
  rcases (accepted ..).mp ok with ⟨empty,_⟩ | ⟨_,nonempty,keeps⟩
  · exact (recurs empty).elim
  · have same : candidates h cs = out := (kept ..).mpr keeps
    obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨i,mem,(common ..).mp (same.symm ▸ mem)⟩

end Reference.Validity.StructuralCalls
