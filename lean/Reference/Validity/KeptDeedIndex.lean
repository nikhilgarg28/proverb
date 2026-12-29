import Reference.Validity.FieldIndices

/-! A normalized shape identifies the whole non-index type. The
ordinary equality-hole stage discharges each difference independently.
The shape comparison is the same one used when closing dependent fields. -/
namespace Reference.Validity.KeptDeedIndex
open FieldIndices

-- spec: logic.kept.deed perm.index-eq
abbrev Solver := Stage Pair Unit Unit

-- spec: logic.kept.deed perm.index-eq
def Proved (eqs : Solver) (src dst : Shape) :=
  src.head = dst.head ∧ ∃ zs, Differences src.indices dst.indices zs ∧
    ∀ z ∈ zs, eqs.valid z ()

-- spec: logic.kept.deed perm.index-eq
def accept (eqs : Solver) (src dst : Shape) : Bool :=
  match holes src dst with
  | .error _ => false
  | .ok zs => zs.all fun z => (eqs.check z).isOk

-- spec: logic.kept.deed perm.index-eq
theorem accepted (eqs : Solver) (src dst : Shape) :
    accept eqs src dst = true ↔ Proved eqs src dst := by
  have test (z) : (eqs.check z).isOk = true ↔ eqs.valid z () := by
    rw [← eqs.accepts]
    cases eqs.check z <;> simp [Except.isOk,Except.toBool]
  have pr : Proved eqs src dst ↔
      ∃ zs, holes src dst = .ok zs ∧ ∀ z ∈ zs, eqs.valid z () := by
    simp only [generated,Proved]
    exact ⟨fun ⟨h,zs,d,all⟩ => ⟨zs,⟨h,d⟩,all⟩,
      fun ⟨zs,⟨h,d⟩,all⟩ => ⟨h,zs,d,all⟩⟩
  rw [pr,accept]
  cases holes src dst <;> simp [List.all_eq_true,test]

-- spec: logic.kept.deed perm.index-eq
theorem precise (eqs : Solver) (src dst : Shape) (ok : accept eqs src dst = true) :
    src.head = dst.head ∧ src.indices.length = dst.indices.length ∧
    ∀ a b, (a,b) ∈ src.indices.zip dst.indices → a ≠ b → eqs.valid (a,b) () := by
  obtain ⟨h,zs,d,solved⟩ := (accepted ..).mp ok
  obtain ⟨len,rfl⟩ := exact_pairs d
  exact ⟨h,len,fun _ _ m ne => solved _ (List.mem_filter.mpr ⟨m,decide_eq_true ne⟩)⟩

end Reference.Validity.KeptDeedIndex
