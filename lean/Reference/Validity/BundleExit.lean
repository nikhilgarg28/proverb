import Reference.Validity.BundleExtent

/-! A return names the transitive dependencies of its actual result on this path. Only these groups pass to the caller. Endings describe the point before an early exit or after a completed statement, following cleanup of younger bindings. -/
namespace Reference.Validity.BundleExit
open BundleExtent

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
inductive End where
  | pending | transfer | release
  deriving DecidableEq

variable (key : Nat)

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def Needed : Option Event → Prop
  | some (.returning ds) => key ∈ ds
  | _ => False

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def finish : Option Event → End
  | none => .pending
  | some (.returning ds) => if ds.contains key then .transfer else .release
  | some _ => .release

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def Ends (e : Option Event) : End → Prop
  | .pending => e = none
  | .transfer => Needed key e
  | .release => e ≠ none ∧ ¬Needed key e

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem ended (e : Option Event) (r : End) : finish key e = r ↔ Ends key e r := by
  letI : LawfulBEq Nat := instLawfulBEq
  cases e with
  | none => cases r <;> simp [finish,Ends,Needed]
  | some e =>
    cases e with
    | returning ds =>
      cases eq : ds.contains key <;> cases r <;>
        simp only [finish,Ends,Needed,← List.contains_iff_mem,eq] <;> simp
    | _ => cases r <;> simp [finish,Ends,Needed]

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
structure Plan where
  span : Span
  outcome : End

variable (s : Scope)

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def schedule (es : List Event) :=
  let q := BundleExtent.splitAt s es
  Plan.mk q (finish key q.boundary)

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def Correct (es : List Event) (p : Plan) :=
  Valid s es p.span ∧ Ends key p.span.boundary p.outcome

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem planned (es : List Event) (p : Plan) : schedule key s es = p ↔ Correct key s es p := by
  cases p
  simp only [schedule,Plan.mk.injEq,Correct,← located,← ended]
  exact ⟨fun ⟨e,r⟩ => ⟨e,e ▸ r⟩,fun ⟨e,r⟩ => ⟨e,e.symm ▸ r⟩⟩

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
def stage : Stage (List Event) Plan Unit where
  check es := .ok (schedule key s es)
  valid := Correct key s
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,planned]
  errors _ _ := by simp

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem before (es : List Event) :
    (stage key s).check es = .ok ⟨⟨es,none,[]⟩,.pending⟩ ↔ Stays s es := by
  rw [Stage.accepts]
  exact ⟨fun h => h.1.1,fun h => ⟨⟨h,rfl,rfl⟩,rfl⟩⟩

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem first (pre post : List Event) (h : Stays s pre) (x : Crosses s e) :
    (stage key s).check (pre ++ e :: post) =
      .ok ⟨⟨pre,some e,post⟩,finish key (some e)⟩ := by
  rw [Stage.accepts]
  exact ⟨⟨h,x,rfl⟩,(ended ..).mp rfl⟩

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem early (pre post : List Event) (h : Stays s pre) (j : Jump) (exit : s ∈ scopes) :
    (stage key s).check (pre ++ .jump j scopes :: post) =
      .ok ⟨⟨pre,some (.jump j scopes),post⟩,.release⟩ :=
  first key s _ _ h (e := .jump j scopes) exit

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem returned (pre : List Event) (h : Stays s pre) (ds : List Nat) :
    (stage key s).check (pre ++ [.returning ds]) =
      .ok ⟨⟨pre,some (.returning ds),[]⟩,if ds.contains key then .transfer else .release⟩ :=
  first key s _ [] h (e := .returning ds) trivial

-- spec: values.alias.extent elab.accessor-extent values.alias.tuple
theorem unused (uses : List Nat) (tail : List Event) (h : Stays s tail) :
    (stage key s).check (uses.map Event.usePart ++ tail ++ [.endOf s]) =
    .ok ⟨⟨uses.map Event.usePart ++ tail,some (.endOf s),[]⟩,.release⟩ := by
  apply first key s _ [] _ (e := .endOf s) rfl
  rw [Stays,List.forall_mem_append]
  exact ⟨by simp [Crosses],h⟩

end Reference.Validity.BundleExit
