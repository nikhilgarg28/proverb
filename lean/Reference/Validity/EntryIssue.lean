import Reference.Validity.EntryRoute

/-! A resolved outside invocation, after entry selection. The entire contract determines what the caller must be entitled to do. The executable boundary uses only the declaration and the private construction site. Authority is a separate premise for interpreting a foreign call. -/
namespace Reference.Validity.EntryIssue
open RootKind RootDuplicate EntryRequirements EntryRoute

variable (home : OpeningAccess.Home) (r : RootGrant.Request)

-- spec: fn.entry.roots trust.abi.definition perm.root
def Valid (t : Target) (s : Store) :=
  ∃ ks, Eligible t ks ∧ RootGrant.Valid home ks r s

-- spec: fn.entry.roots trust.abi.definition perm.root
def issue (t : Target) : Except Unit Store := do
  let ks ← EntryRoute.stage.check t
  (RootGrant.stage home ks).check r

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem issued (t : Target) (s : Store) : issue home r t = .ok s ↔ Valid home r t s := by
  simp only [issue,bind_ok,Stage.accepts,Valid]
  rfl

-- spec: fn.entry.roots trust.abi.definition perm.root
def stage := Stage.ofDecision (issue home r) (Valid home r) (issued home r)

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem possible (a : Eligible t ks) : (stage home ⟨⟨home,n,false⟩,ks⟩).check t =
    .ok (ks.map Token.root) := by
  exact (Stage.accepts ..).mpr ⟨ks,a,⟨rfl,[],List.append_nil _⟩,rfl,rfl⟩

variable {home r}

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem exact_grant (ok : Valid home r t s) :
    s = (roots (header t)).map Token.root ∧ (roots (header t)).Nodup ∧
      ∀ i : Nat, s[i]? = (roots (header t))[i]?.map Token.root := by
  obtain ⟨ks,a,g⟩ := ok
  obtain ⟨_,rfl,h⟩ := requirements a
  exact ⟨g.2.2,h,RootGrant.once _ _ _ _ g⟩

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem exactly_once (ok : Valid home r t s) :
    s.Nodup ∧ ∀ k, Token.root k ∈ s ↔ Item.root .take k ∈ (header t).needs := by
  obtain ⟨ks,a,g⟩ := ok
  have h := requirements a
  rw [g.2.2]
  constructor
  · exact h.2.2.map Token.root (fun _ _ ne e => ne (Token.root.inj e))
  · intro k
    rw [← exact_roots h]
    simp

-- spec: fn.entry.roots trust.abi.definition
def Authority (holds : Item → Prop) : Target → Prop
  | .defined _ d => ∀ x ∈ d.header.needs, holds x
  | _ => True

-- spec: fn.entry.roots trust.abi.definition perm.root
def Admitted (holds : Item → Prop) (home : OpeningAccess.Home) (r : RootGrant.Request)
    (t : Target) (s : Store) := Authority holds t ∧ Valid home r t s

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem entitled (h : Admitted holds home r (.defined cb d) s) :
    (∀ k, Token.root k ∈ s → holds (.root .take k)) ∧
      (∀ x ∈ d.header.needs, Allowed d.header.thread x ∧ holds x) := by
  have a : ∀ x ∈ d.header.needs, holds x := h.1
  obtain ⟨ks,b,_⟩ := h.2
  exact ⟨fun k m => a _ (((exactly_once h.2).2 k).mp m),
    fun x m => ⟨(requirements b).1 x m,a x m⟩⟩

-- spec: fn.entry.roots trust.abi.definition perm.root perm.root.duplicate
theorem provenance (h : Admitted holds home r (.defined cb d) s)
    (actions : Steps RootEffects.Operation s u) (k : Kind) :
    Token.root k ∈ u ↔ Item.root .take k ∈ d.header.needs ∧ holds (.root .take k) := by
  obtain ⟨ks,a,g⟩ := h.2
  rw [RootGrant.origin _ _ _ _ _ g actions,exact_roots (requirements a)]
  exact ⟨fun m => ⟨m,h.1 _ m⟩,fun m => m.1⟩

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem no_authority {holds : Item → Prop} {d : EntrySignature.Decl} (absent : ¬ holds (.root .take k))
    (m : Item.root .take k ∈ d.header.needs) :
    ¬ Admitted holds home r (.defined cb d) s :=
  fun h => absent (h.1 _ m)

end Reference.Validity.EntryIssue
