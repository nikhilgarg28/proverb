import Reference.Validity.DropUse

/-! Generic checking may rely only on the declared evidence. A
successful use of one concrete instantiation is insufficient. Here
a family of states interprets the permissions in the signature at
each substitution. The quantified obligation is on the Drop slice,
with any other constraints already supplied by the enclosing rule. -/
namespace Reference.Validity.DropGeneric
open DropBound DropUse DropStatus CoreDrop

variable {V S : Type}
variable (invoke : Invoke V S) (env : Option Contract → S) (v : V) (k : Nat)

-- spec: values.drop.param types.param.discard gen.assoc.discard
def Uniform (b : Bound) (x : Action) :=
  ∀ a, Admits b a → ∃ o, (pipeline invoke (env a) v k b x).check a = .ok o

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem transferable (b : Bound) (d : DropTransfer.Destination) :
    Uniform invoke env v k b (.transfer d) :=
  fun _ ok => ⟨_,(composed ..).mpr ⟨ok,.send⟩⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem unbounded (x : Action) :
    Uniform invoke env v k ⟨true,.unrestricted⟩ x ↔ ∃ d, x = .transfer d := by
  constructor
  · intro h
    obtain ⟨o,ok⟩ := h none (unrestricted _)
    obtain ⟨d,hx,_⟩ := (must_transfer ..).mp ok
    exact ⟨d,hx⟩
  · rintro ⟨d,rfl⟩; exact transferable invoke env v k _ d

-- spec: values.drop.param types.param.discard gen.assoc.discard values.drop.call
theorem restricted (r : Requirement) (nontrivial : r ≠ .unrestricted) (site : Site)
    (other : Option Contract → Prop) :
    (∀ a, other a → Admits ⟨true,r⟩ a →
      ∃ o, (pipeline invoke (env a) v k ⟨true,r⟩ (.lose site)).check a = .ok o) ↔
    ∀ c, other (some c) → Meets r (some c) →
      ∃ t, (invoke (.dictionary k c) v).valid (env (some c)) t := by
  constructor
  · intro h c hx ok
    exact ((release _ _ _ _ _ nontrivial _ _).mp
      (h _ hx ((DropBound.marked ..).mpr ok))).2
  · intro h a hx ok
    cases a with
    | none => exact False.elim (nontrivial ((only_marked _).mp ok))
    | some c =>
      have yes := (DropBound.marked ..).mp ok
      exact (release _ _ _ _ _ nontrivial _ _).mpr ⟨yes,h _ hx yes⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard values.drop.call
theorem bounded (r : Requirement) (nontrivial : r ≠ .unrestricted) (site : Site) :
    Uniform invoke env v k ⟨true,r⟩ (.lose site) ↔
      ∀ c, Meets r (some c) → ∃ t, (invoke (.dictionary k c) v).valid (env (some c)) t := by
  simpa only [Uniform,true_implies] using
    restricted invoke env v k r nontrivial site (fun _ => True)

-- spec: values.drop.param types.param.discard gen.assoc.discard values.drop.discard
theorem defaulted (r : Requirement) (site : Site) :
    Uniform invoke env v k ⟨false,r⟩ (.lose site) ↔
      ∀ a, classify a = .discard → ∃ t, (invoke (.dictionary k empty) v).valid (env a) t := by
  constructor
  · intro h a ok
    exact ((default_call ..).mp (h _ ((unmarked ..).mpr ok))).2
  · intro h a ok
    have yes := (unmarked ..).mp ok
    exact (default_call ..).mpr ⟨yes,h _ yes⟩

-- spec: types.param.discard gen.assoc.discard
theorem nested_result (a : Option Contract) (d : ScopeEnd.Duty) (ordinary : d ≠ .own)
    (left right : List (ScopeEnd.Tree V)) (build : List V → V) :
    DropTransfer.Linear (source k a ⟨true,.unrestricted⟩) ∧
    FieldCleanup.plan (.opened d none build (left ++ .whole .linear v :: right)) = none :=
  nested k a .linear (List.mem_append_right _ (List.mem_cons_self ..)) ordinary _ _

end Reference.Validity.DropGeneric
