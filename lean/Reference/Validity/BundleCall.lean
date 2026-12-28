import Reference.Validity.BundlePattern
import Reference.Validity.RestNest
import Reference.Validity.RestAccess

/-! Discharge an accessor at the first boundary. A checked child forest supplies its stores to the enclosing view. Its final facts are published only at that release. Neither an unfinished path nor a return through the group executes this continuation. -/
namespace Reference.Validity.BundleCall
open BundleExtent BundleExit RestFrame RestLaw RestAccess YieldPublish

variable {V : Type}

-- spec: values.alias.tuple elab.accessor-extent
structure Group (V : Type) where
  key : Nat
  parent : Held V
  children : RestTree.Plan V
  certified : RestNest.Certified children
  endings : RestTree.Values V → Endings V
  args : List TupleValues.Value
  facts : List YieldFacts.Fact
  world : Store V → TupleValues.World

-- spec: values.alias.tuple elab.accessor-extent
inductive Effect (V : Type) where
  | live (g : Group V)
  | passed (g : Group V)
  | ended (store : Store V) (env : List SepPair.Use) (facts : List Published)

variable (g : Group V)

-- spec: values.alias.tuple elab.accessor-extent
def releaseAt (cs : RestTree.Values V) :=
  (RestAccess.stage g.parent).check ⟨.parent,[],g.endings cs⟩

-- spec: values.alias.tuple elab.accessor-extent
def close : End → Except Unit (Effect V)
  | .pending => .ok (.live g)
  | .transfer => .ok (.passed g)
  | .release => do
    let cs ← (RestTree.stage V).check g.children
    let p ← releaseAt g cs
    return .ended p.1 p.2 (emit (g.world p.1) g.args .release g.facts)

-- spec: values.alias.tuple elab.accessor-extent
inductive Settles : End → Effect V → Prop where
  | live : Settles .pending (.live g)
  | passed : Settles .transfer (.passed g)
  | ended : RestNest.Returned g.children cs →
      Restores g.parent ⟨.parent,[],g.endings cs⟩ (xs,env) →
      Exports (g.world xs) g.args .release g.facts fs → Settles .release (.ended xs env fs)

-- spec: values.alias.tuple elab.accessor-extent
theorem closed (e : End) (out : Effect V) : close g e = .ok out ↔ Settles g e out := by
  constructor
  · cases e with
    | pending => intro h; cases h; exact .live
    | transfer => intro h; cases h; exact .passed
    | release =>
      rw [close,bind_ok]
      rintro ⟨cs,h,q⟩
      rw [bind_ok] at q
      obtain ⟨⟨xs,env⟩,b,r⟩ := q
      cases r
      exact .ended ((RestNest.checked_all g.certified).mp h)
        ((Stage.accepts ..).mp b) ((emitted ..).mp rfl)
  · intro h
    cases h with
    | live | passed => rfl
    | ended sub r pub =>
      rw [close,bind_ok]
      refine ⟨_,(RestNest.checked_all g.certified).mpr sub,?_⟩
      rw [bind_ok]
      refine ⟨_,(Stage.accepts ..).mpr r,?_⟩
      rw [← (emitted ..).mpr pub]; rfl

-- spec: values.alias.tuple elab.accessor-extent
def stage (s : Scope) :=
  (BundleExit.stage g.key s).thenDo
    (Stage.ofDecision (fun p : Plan => close g p.outcome)
      (fun p out => Settles g p.outcome out) (fun p => closed g p.outcome))

-- spec: values.alias.tuple elab.accessor-extent
theorem finished (s : Scope) (es : List Event) (out : Effect V) :
    (stage g s).check es = .ok out ↔ Settles g (schedule g.key s es).outcome out := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,h,b⟩
    rw [(planned ..).mpr h]; exact b
  · exact fun h => ⟨_,(planned ..).mp rfl,h⟩

-- spec: values.alias.tuple elab.accessor-extent
theorem still (h : Stays s es) : (stage g s).check es = .ok (.live g) := by
  rw [finished,(planned ..).mpr ((Stage.accepts ..).mp ((before g.key s es).mpr h))]
  exact .live

-- spec: values.alias.tuple elab.accessor-extent
theorem sent (h : Stays s pre) (member : g.key ∈ ds) :
    (stage g s).check (pre ++ [.returning ds]) = .ok (.passed g) := by
  letI : LawfulBEq Nat := instLawfulBEq
  have eq := (Stage.accepts ..).mp (returned g.key s _ h ds)
  rw [finished,(planned ..).mpr eq,ite_eq_left (List.contains_iff_mem.mpr member)]
  exact .passed

-- spec: values.alias.tuple elab.accessor-extent
theorem group_only (ok : (stage g s).check es = .ok (.ended xs env fs)) :
    (schedule g.key s es).outcome = .release ∧
    (∃ cs, RestNest.Returned g.children cs ∧
      Restores g.parent ⟨.parent,[],g.endings cs⟩ (xs,env)) ∧
    fs = emit (g.world xs) g.args .release g.facts := by
  have a := (finished ..).mp ok
  generalize (schedule g.key s es).outcome = e at *
  cases a with
  | ended h r p => exact ⟨rfl,⟨_,h,r⟩,((emitted ..).mpr p).symm⟩

-- spec: values.alias.tuple elab.accessor-extent
theorem failed_child (due : (schedule g.key s es).outcome = .release)
    (bad : ¬ RestNest.Complete g.children) :
    (stage g s).check es = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨_,(planned ..).mp rfl,?_⟩
  change ¬ ∃ o, Settles g _ o
  rw [due]
  rintro ⟨_,a⟩
  cases a with
  | ended h _ _ =>
    exact (RestTree.stage V).exclusive
      ((Stage.accepts ..).mp ((RestNest.checked_all g.certified).mpr h))
      ((Stage.errors ..).mp ((RestNest.failed _).mpr bad))

end Reference.Validity.BundleCall
