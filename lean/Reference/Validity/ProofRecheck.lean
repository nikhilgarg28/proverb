import Reference.Validity.ProofInputs

/-! Which items must be reconsidered after an edit? Reuse only the
finite graph traversal. The criterion is a derivation in the source
dependency relation, including paths through imported signatures.
Identifiers need not be consecutive. -/
namespace Reference.Validity.ProofRecheck
open ProofInputs StrategyCycle

-- spec: logic.unfold.dependencies mod.check
def code : Item → Nat
  | .signature k => 3*k
  | .logical k => 3*k+1
  | .runtime k => 3*k+2

-- spec: logic.unfold.dependencies mod.check
theorem faithful (a b : Item) : code a = code b ↔ a = b := by
  have same (m n : Nat) (eq : 3*m = 3*n) : m = n :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq
  have different (m n i j : Nat) (ne : i % 3 ≠ j % 3) : 3*m+i ≠ 3*n+j := by
    intro h
    have eq := congrArg (· % 3) h
    simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod] at eq
    exact ne eq
  have zeroOne (m n : Nat) := different m n 0 1 (by decide)
  have zeroTwo (m n : Nat) := different m n 0 2 (by decide)
  have oneTwo (m n : Nat) := different m n 1 2 (by decide)
  refine ⟨?_,fun eq => congrArg code eq⟩
  cases a <;> cases b <;> simp only [code] <;> intro h
  · exact congrArg _ (same _ _ h)
  · exact False.elim (zeroOne _ _ h)
  · exact False.elim (zeroTwo _ _ h)
  · exact False.elim (zeroOne _ _ h.symm)
  · exact congrArg _ (same _ _ (Nat.add_right_cancel h))
  · exact False.elim (oneTwo _ _ h)
  · exact False.elim (zeroTwo _ _ h.symm)
  · exact False.elim (oneTwo _ _ h.symm)
  · exact congrArg _ (same _ _ (Nat.add_right_cancel h))

-- spec: logic.unfold.dependencies mod.check
def edge (a b : Item) : Edge :=
  ⟨code a,code b,match b with | .logical _ => .opening | _ => .call⟩

-- spec: logic.unfold.dependencies mod.check
def graph (book : Book) := book.flatMap fun row =>
  row.2.flatMap fun u => (requires u).map (edge row.1)

-- spec: logic.unfold.dependencies mod.check
theorem generated (book : Book) (e : Edge) :
    e ∈ graph book ↔ ∃ a b, Direct book a b ∧ edge a b = e := by
  simp only [graph,List.mem_flatMap,List.mem_map,needed]
  constructor
  · rintro ⟨⟨a,us⟩,row,u,mem,b,need,eq⟩
    exact ⟨a,b,⟨us,row,u,mem,need⟩,eq⟩
  · rintro ⟨a,b,⟨us,row,u,mem,need⟩,eq⟩
    exact ⟨(a,us),row,u,mem,b,need,eq⟩

-- spec: logic.unfold.dependencies mod.check
theorem path (book : Book) (a b : Item) :
    Walk (graph book) ((graph book).map Edge.source) (code a) (code b) ↔
      Depends book a b := by
  constructor
  · intro h
    generalize x : code a = i at h
    generalize y : code b = j at h
    induction h generalizing a with
    | same =>
      have eq := (faithful a b).mp (x.trans y.symm)
      cases eq
      exact .same
    | @step e _ mem _ _ ih =>
      obtain ⟨s,t,d,rfl⟩ := (generated ..).mp mem
      have eq := (faithful a s).mp x
      cases eq
      exact .via d (ih t rfl y)
  · intro h
    induction h with
    | same => exact .same
    | @via a b _ d _ ih =>
      have mem := (generated book (edge a b)).mpr ⟨a,b,d,rfl⟩
      exact .step mem (List.mem_map_of_mem mem) ih

-- spec: logic.unfold.dependencies mod.check
def affected (book : Book) (a change : Item) :=
  let g := graph book
  visit g (code change) g.length (g.map Edge.source) (code a)

-- spec: logic.unfold.dependencies mod.check
theorem exact_change (book : Book) (a change : Item) :
    affected book a change = true ↔ Depends book a change :=
  (visited _ _ _ _ _ (by simp)).trans (path ..)

-- spec: logic.unfold.dependencies mod.check
def plan (book : Book) (changes candidates : List Item) :=
  candidates.filter fun a => changes.any (affected book a)

-- spec: logic.unfold.dependencies mod.check
theorem selected (book : Book) (changes candidates : List Item) (a : Item) :
    a ∈ plan book changes candidates ↔
      a ∈ candidates ∧ ∃ change ∈ changes, Depends book a change := by
  simp only [plan,List.mem_filter,List.any_eq_true,exact_change]

-- spec: logic.unfold.dependencies mod.check
inductive Schedule (book : Book) (changes : List Item) : List Item → List Item → Prop where
  | nil : Schedule book changes [] []
  | take : (∃ c ∈ changes, Depends book a c) → Schedule book changes xs ys →
      Schedule book changes (a::xs) (a::ys)
  | skip : (¬ ∃ c ∈ changes, Depends book a c) → Schedule book changes xs ys →
      Schedule book changes (a::xs) ys

-- spec: logic.unfold.dependencies mod.check
theorem planned (book : Book) (changes xs ys : List Item) :
    plan book changes xs = ys ↔ Schedule book changes xs ys := by
  have hit (a : Item) : changes.any (affected book a) = true ↔
      ∃ c ∈ changes, Depends book a c := by simp only [List.any_eq_true,exact_change]
  constructor
  · intro eq
    subst ys
    induction xs with
    | nil => exact .nil
    | cons a xs ih =>
      rw [plan,List.filter_cons]
      split
      · next h => exact .take ((hit _).mp h) ih
      · next h => exact .skip (fun yes => h ((hit _).mpr yes)) ih
  · intro s
    induction s with
    | nil => rfl
    | take h _ ih =>
      rw [plan,List.filter_cons,ite_eq_left ((hit _).mpr h)]
      exact congrArg _ ih
    | skip h _ ih =>
      rw [plan,List.filter_cons,ite_eq_right (fun yes => h ((hit _).mp yes))]
      exact ih

-- spec: logic.unfold.dependencies mod.check
def stage (book : Book) (changes : List Item) : Stage (List Item) (List Item) Empty :=
  ⟨Schedule book changes,fun _ _ => False,fun xs => .ok (plan book changes xs),
    fun xs ys => by simp only [Except.ok.injEq,planned],fun _ e => nomatch e⟩

-- spec: logic.unfold.dependencies mod.check
theorem local_edit (book : Book) (k : Nat) (xs : List Item) :
    plan book [.runtime k] xs = xs.filter (fun x => decide (x = .runtime k)) := by
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp [exact_change,runtime]

end Reference.Validity.ProofRecheck
