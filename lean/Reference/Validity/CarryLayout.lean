import Reference.Validity.CarryGate

/-! Assemble each column in declaration order. Validation may inspect
the edges in any order, while emission retains their source positions. -/
namespace Reference.Validity.CarryLayout
open CarryParameter CarryGate JoinFactFresh LoopExitBindings

variable {K V : Type} (p : K → Fact) (t : CarryParameter.Top)

-- spec: elab.kept
theorem columns (i : Input K V) (ks : List K) (cs : List (Column K V)) :
    ks.map (issue p t i) = cs ↔ Each (Listed p t i) ks cs := by
  induction ks generalizing cs with
  | nil => exact ⟨by rintro rfl; exact .nil,by intro h; cases h; rfl⟩
  | cons k ks ih =>
    constructor
    · rintro rfl
      exact .cons ((issued ..).mp rfl) ((ih _).mp rfl)
    · intro h
      cases h with
      | cons head tail => rw [List.map_cons,(issued ..).mpr head,(ih _).mpr tail]

-- spec: elab.kept
def Valid (i : Input K V) (cs : List (Column K V)) :=
  Entry p i ∧ Back p i ∧ Each (Listed p t i) (required i) cs

-- spec: elab.kept
def emit (i : Input K V) : Except Error (List (Column K V)) := do
  let ks ← select p i
  return ks.map (issue p t i)

-- spec: elab.kept
theorem emitted (i : Input K V) (cs : List (Column K V)) :
    emit p t i = .ok cs ↔ Valid p t i cs := by
  simp only [emit,bind_ok,selected,pure,Except.pure,Except.ok.injEq,columns,Valid]
  exact ⟨fun ⟨_,⟨h,b,e⟩,c⟩ => ⟨h,b,e ▸ c⟩,fun ⟨h,b,c⟩ => ⟨_,⟨h,b,rfl⟩,c⟩⟩

-- spec: elab.kept
theorem failed (i : Input K V) (e : Error) :
    emit p t i = .error e ↔ Rejected p i e := by
  rw [emit,← rejected]
  cases select p i <;> simp [Bind.bind,Except.bind,pure,Except.pure]

-- spec: elab.kept
def stage : Stage (Input K V) (List (Column K V)) Error :=
  ⟨Valid p t,Rejected p,emit p t,emitted p t,failed p t⟩

-- spec: elab.kept logic.kept.loop
theorem agrees (i : Input K V) (cs : List (Column K V)) :
    emit p t i = .ok cs ↔ ∃ ks, LoopExitBindings.run (gate p) i = .ok ks ∧
      Each (Listed p t i) ks cs := by
  simp only [emitted,incoming,Valid]
  exact ⟨fun ⟨h,b,c⟩ => ⟨_,⟨h,b,rfl⟩,c⟩,fun ⟨_,⟨h,b,e⟩,c⟩ => ⟨h,b,e ▸ c⟩⟩

-- spec: elab.kept logic.kept.loop
theorem keys (i : Input K V) (out : emit p t i = .ok cs) :
    cs.map Column.key = required i ∧
    ∀ k, k ∈ cs.map Column.key ↔ k ∈ i.bindings ∧ Assigned i.edges k := by
  have eq := (columns ..).mpr ((emitted ..).mp out).2.2
  rw [← eq,List.map_map]
  have ids : Column.key ∘ issue p t i = id := rfl
  rw [ids,List.map_id_fun]
  simp [required,marked_iff]

-- spec: elab.kept
theorem at_key (i : Input K V) (out : emit p t i = .ok cs) (c : Column K V)
    (m : c ∈ cs) :
    c.parameter = VersionRead.read (version t) (p c.key) ∧
    c.entry = (i.entry.locals c.key).term ∧ Each (Sent c.key) i.edges c.edges := by
  rw [← (columns ..).mpr ((emitted ..).mp out).2.2] at m
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
  exact ((issued p t i k _).mp rfl).2

-- spec: elab.kept
theorem order (i : Input K V) (xs : List (Arm K (Site K V)))
    (same : ∀ a, a ∈ i.edges ↔ a ∈ xs) :
    select p i = select p {i with edges := xs} := by
  have f : marked i.edges = marked xs := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [marked_iff,Assigned,same]
  simp only [select,entryOk,required,f,LoopExitBindings.order (gate p) i xs same]
  rfl

end Reference.Validity.CarryLayout
