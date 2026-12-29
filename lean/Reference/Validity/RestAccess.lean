import Reference.Validity.RestTransfer
import Reference.Validity.RestChecks

/-! A group reserves the borrowed inputs, including ones whose result was not selected. The live environment may contain earlier reservations of its own. A successful end removes exactly the current group. -/
namespace Reference.Validity.RestAccess
open SepPair SepFootprint RestLaw RestRelease RestFrame

variable {V : Type}

-- spec: fn.accessor.restore core.check.release
structure Held (V : Type) where
  types : Types V
  cut : Cut V
  certified : Safe types cut
  inputs : List YieldColumns.Port
  earlier : List Use

-- spec: fn.accessor.restore core.check.release
def live (g : Held V) := g.inputs.map YieldApart.access ++ g.earlier

-- spec: fn.accessor.restore core.check.release
def CanUse (v : Valuation) (env : List Use) (x : Use) :=
  ∀ y ∈ env, SepSafety.Compatible v x y

-- spec: fn.accessor.restore core.check.release
theorem blocked {g : Held V} (m : (mode,p) ∈ g.inputs)
    (meets : Share v x.place p) (bad : mode = .exclusive ∨ x.mode ≠ .read) :
    ¬CanUse v (live g) x := by
  intro h
  have both := h (YieldApart.access (mode,p))
    (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)) meets
  rcases bad with rfl|n
  · cases both.2
  · exact n both.1

variable (g : Held V)

-- spec: fn.accessor.restore core.check.release
def endAt (s : Request V) :=
  ((RestRelease.stage g.types g.cut).check s).map (fun xs => (xs,g.earlier))

-- spec: fn.accessor.restore core.check.release
def Restores (s : Request V) (out : Store V × List Use) :=
  Releases g.types g.cut s out.1 ∧ (∀ p ∈ g.cut.parents, Restored p out.1) ∧ out.2 = g.earlier

-- spec: fn.accessor.restore core.check.release
theorem ended (s : Request V) (out : Store V × List Use) :
    endAt g s = .ok out ↔ Restores g s out := by
  constructor
  · unfold endAt
    cases h : (RestRelease.stage g.types g.cut).check s with
    | error => intro e; cases e
    | ok xs =>
      intro e; cases e
      have ok := (released ..).mp h
      exact ⟨ok,g.certified _ ok.2.2.1,rfl⟩
  · cases out
    rintro ⟨h,_,rfl⟩
    rw [endAt,(released ..).mpr h]; rfl

-- spec: fn.accessor.restore core.check.release
def stage := Stage.ofDecision (endAt g) (Restores g) (ended g)

-- spec: fn.accessor.restore core.check.release
theorem available (h : (stage g).check s = .ok out) (x : Use) (v : Valuation) :
    CanUse v out.2 x ↔ CanUse v g.earlier x := by
  rw [((Stage.accepts ..).mp h).2.2]

-- spec: fn.accessor.restore core.check.release
def inner : Held Nat :=
  ⟨RestTypes.any Nat,RestChecks.free (RestChecks.pairParts 0 0),RestChecks.safe _ _,
   [(.exclusive,⟨0,[.field 0]⟩)],[]⟩

-- spec: fn.accessor.restore core.check.release
theorem parent_held :
    ¬CanUse id (live inner) ⟨⟨0,[]⟩,.take⟩ :=
  blocked (mode := .exclusive) (p := ⟨0,[.field 0]⟩) List.mem_cons_self
    ⟨rfl,[.field 0],.whole,.field .whole⟩ (.inl rfl)

-- spec: fn.accessor.restore core.check.release
theorem nested :
    ¬CanUse id (live inner) ⟨⟨0,[.field 0,.field 0]⟩,.write⟩ ∧
    CanUse id (live inner) ⟨⟨0,[.field 1,.field 1]⟩,.write⟩ := by
  refine ⟨blocked (mode := .exclusive) (p := ⟨0,[.field 0]⟩) List.mem_cons_self
    ⟨rfl,[.field 0,.field 0],.field (.field .whole),.field .whole⟩ (.inl rfl),?_⟩
  intro y m
  obtain rfl : y = ⟨⟨0,[.field 0]⟩,.write⟩ := List.mem_singleton.mp m
  rintro ⟨_,_,a,b⟩
  cases a; cases b

end Reference.Validity.RestAccess
