import Reference.Validity.PublishedOpening

/-! Lower checked signature fragments and use lists to the input
graph. Each supplied body is checked against its own signature too.
Ordinary references in a signature are kept alongside the records
from expanding that signature. A declaration without a body has
only a signature row. -/
namespace Reference.Validity.DeclarationInputs
open ProofInputs ProofRecheck PublishedOpening

-- spec: logic.unfold.dependencies mod.check mod.signature
inductive Body where
  | absent
  | runtime (uses : List Use)
  | logical (uses : List Use)

-- spec: logic.unfold.dependencies mod.check mod.signature
structure Declaration where
  id : Nat
  signature : Fragment
  other : List Use
  body : Body

-- spec: logic.unfold.dependencies mod.check mod.signature
def rows (d : Declaration) : Book :=
  (.signature d.id,d.other ++ (publish d.signature).2) ::
    match d.body with
    | .absent => []
    | .runtime us => [(.runtime d.id,.call d.id :: us)]
    | .logical us => [(.logical d.id,.call d.id :: us)]

-- spec: logic.unfold.dependencies mod.check mod.signature
def assemble (ds : List Declaration) : Book := ds.flatMap rows

-- spec: logic.unfold.dependencies mod.check mod.signature
inductive Contributes (d : Declaration) : Item → List Use → Prop where
  | signature : Expands d.signature e os →
      Contributes d (.signature d.id) (d.other ++ os.map Use.opened)
  | runtime : d.body = .runtime us → Contributes d (.runtime d.id) (.call d.id :: us)
  | logical : d.body = .logical us → Contributes d (.logical d.id) (.call d.id :: us)

-- spec: logic.unfold.dependencies mod.check mod.signature
theorem present (ds : List Declaration) (i : Item) (us : List Use) :
    (i,us) ∈ assemble ds ↔ ∃ d ∈ ds, Contributes d i us := by
  rw [assemble,List.mem_flatMap]
  constructor
  · rintro ⟨d,mem,hit⟩
    refine ⟨d,mem,?_⟩
    rw [rows,List.mem_cons] at hit
    rcases hit with h|other
    · cases h
      exact .signature ((expanded d.signature _ _).mp rfl)
    · cases h : d.body <;> rw [h] at other
      · cases other
      · cases List.mem_singleton.mp other
        exact .runtime h
      · cases List.mem_singleton.mp other
        exact .logical h
  · rintro ⟨d,mem,contribution⟩
    refine ⟨d,mem,?_⟩
    cases contribution with
    | signature exp => rw [rows,publish,(expanded ..).mpr exp]; exact .head _
    | runtime eq | logical eq => rw [rows,eq]; exact .tail _ (.head _)

-- spec: logic.unfold.dependencies mod.check mod.signature
theorem self (ds : List Declaration) (d : Declaration) (mem : d ∈ ds)
    (i : Item) (us : List Use) (entry : Contributes d i us) :
    Depends (assemble ds) i (.signature d.id) := by
  have row := (present ..).mpr ⟨d,mem,entry⟩
  cases entry with
  | signature => exact .same
  | runtime | logical => exact .via ⟨_,row,_,.head _,.call⟩ .same

-- spec: logic.unfold.dependencies mod.check mod.signature
theorem owned (ds : List Declaration) (d : Declaration) (mem : d ∈ ds)
    (i : Item) (us : List Use) (entry : Contributes d i us)
    (e : EquationPattern.Expr) (os : List OpeningRecord.Receipt)
    (exp : Expands d.signature e os) (o : OpeningRecord.Receipt) (hit : o ∈ os) :
    affected (assemble ds) i (.logical o.id) = true :=
  all_users (assemble ds) d.id d.signature d.other
    (List.mem_flatMap.mpr ⟨d,mem,.head _⟩) e os exp o hit i (self _ _ mem _ _ entry)

-- spec: logic.unfold.dependencies mod.check mod.signature
theorem independent (id : Nat) (s : Fragment) (other : List Use) (x y : Body) :
    (rows ⟨id,s,other,x⟩).head? = (rows ⟨id,s,other,y⟩).head? := rfl

-- spec: logic.unfold.dependencies mod.check
def plan (ds : List Declaration) (changes : List Item) :=
  let book := assemble ds
  ProofRecheck.plan book changes (book.map Prod.fst)

-- spec: logic.unfold.dependencies mod.check
theorem exact_plan (ds : List Declaration) (changes : List Item) (i : Item) :
    i ∈ plan ds changes ↔
      (∃ d ∈ ds, ∃ us, Contributes d i us) ∧ ∃ c ∈ changes, Depends (assemble ds) i c := by
  rw [plan,selected]
  constructor
  · rintro ⟨mem,path⟩
    obtain ⟨⟨j,us⟩,row,eq⟩ := List.mem_map.mp mem
    change j = i at eq
    subst j
    obtain ⟨d,m,c⟩ := (present ..).mp row
    exact ⟨⟨d,m,us,c⟩,path⟩
  · rintro ⟨⟨d,mem,us,c⟩,path⟩
    exact ⟨List.mem_map_of_mem ((present ..).mpr ⟨d,mem,c⟩),path⟩

-- spec: logic.unfold.dependencies mod.check
def stage (changes : List Item) : Stage (List Declaration) (List Item) Empty :=
  ⟨fun ds => Schedule (assemble ds) changes ((assemble ds).map Prod.fst),
    fun _ _ => False,fun ds => .ok (plan ds changes),
    fun ds xs => by simp only [Except.ok.injEq,plan,planned],fun _ e => nomatch e⟩

-- spec: mod.check mod.signature
def mutualCalls : List Declaration :=
  let sig := Fragment.plain (.leaf (.typeName 32))
  [⟨1,sig,[],.runtime [.call 2]⟩,⟨2,sig,[],.runtime [.call 1]⟩]

-- spec: mod.check mod.signature
theorem module_cycle :
    plan mutualCalls [.runtime 1] = [.runtime 1] ∧
    plan mutualCalls [.runtime 2] = [.runtime 2] ∧
    plan mutualCalls [.signature 1] = [.signature 1,.runtime 1,.runtime 2] :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.DeclarationInputs
