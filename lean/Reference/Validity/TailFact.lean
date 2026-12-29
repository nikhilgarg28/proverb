import Reference.Validity.TailPipeline

/-! A checked equality can express a local in the vocabulary outside
the block. Such substitution concerns anonymous facts only. It never
changes the type eligibility test for naming the entry. -/
namespace Reference.Validity.TailFact
open TailEntry JoinFactFresh JoinFactPath VersionPath VersionRead

-- spec: fn.contract.tail
def express (into : Ref → Fact) : Ty → Fact
  | .rigid n => .rigid n
  | .ref r => into r
  | .app x y => .app (express into x) (express into y)

variable {A V : Type}

-- spec: fn.contract.tail
def denote (rigid : Nat → V) (apply : V → V → V) (assign : A → V) : Tree A → V
  | .rigid n => rigid n
  | .ref r => assign r
  | .app l r => apply (denote rigid apply assign l) (denote rigid apply assign r)

-- spec: fn.contract.tail
theorem preserves (rigid : Nat → V) (apply : V → V → V) (src : Ref → V)
    (dst : Place → V) (into : Ref → Fact) (t : Ty)
    (checked : ∀ r ∈ refs t, denote rigid apply dst (into r) = src r) :
    denote rigid apply dst (express into t) = denote rigid apply src t := by
  induction t with
  | rigid => rfl
  | ref r => exact checked r List.mem_cons_self
  | app l r hl hr =>
    rw [refs,List.forall_mem_append] at checked
    rw [express,denote,denote,hl checked.1,hr checked.2]

-- spec: fn.contract.tail
def tell (into : Ref → Fact) (e : Entry) : List Action :=
  if e.key.1 = .proof then [.learn .promised (express into e.form.ty)] else []

-- spec: fn.contract.tail logic.facts.exits
theorem known (into : Ref → Fact) (e : Entry) (i : Top) (p : Fact) (history : List Action) :
    query i p (tell into e ++ history) = true ↔
      (e.key.1 = .proof ∧ express into e.form.ty = p) ∨ Has i history p := by
  cases h : e.key.1 <;> simp [tell,h,query,supplies,untouched,writes,queried]

-- spec: fn.contract.tail logic.facts.exits
theorem independent (into : Ref → Fact) (e : Entry) (i : Top)
    (history : List Action) (proof : e.key.1 = .proof)
    (stays : TailBlock.Routes f s e .stay t) :
    Has i (tell into e ++ history) (express into e.form.ty) ∧
      ¬ TailEntry.Leaves f s.hidden e := by
  cases stays with
  | stay _ h =>
    exact ⟨(queried ..).mp ((known ..).mpr (.inl ⟨proof,rfl⟩)),h⟩

end Reference.Validity.TailFact
