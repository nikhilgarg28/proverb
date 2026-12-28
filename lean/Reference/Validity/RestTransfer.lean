import Reference.Validity.RestDefinition
import Reference.Validity.YieldLife

/-! A mutable result at handoff. The surrounding final observations are parameters, with one place left for the current slot. They may be instantiated independently for every joint mutation allowed by the signature. The same payload follows the slot through every write. -/
namespace Reference.Validity.RestTransfer
open RestFrame RestLaw RestRelease YieldPass
open RestDefinition (Site)

-- spec: fn.accessor.restore core.check.accessor.pass
structure Group where
  types : Types Nat
  cut : Cut Nat
  proved : Safe types cut
  children : List Nat
  before : Endings Nat
  home : Address
  after : Endings Nat

-- spec: fn.accessor.restore core.check.accessor.pass
def request (g : Group) (n : Nat) : Request Nat :=
  ⟨.parent,g.children,g.before ++ (g.home,some n) :: g.after⟩

-- spec: fn.accessor.restore core.check.accessor.pass
def finish (input : Group × Nat) :=
  (RestRelease.stage input.1.types input.1.cut).check (request input.1 input.2)

-- spec: fn.accessor.restore core.check.accessor.pass
theorem finished (input : Group × Nat) (xs : Store Nat) :
    finish input = .ok xs ↔ Releases input.1.types input.1.cut (request input.1 input.2) xs :=
  released ..

-- spec: fn.accessor.restore core.check.accessor.pass
def stage := Stage.ofDecision finish
  (fun input => Releases input.1.types input.1.cut (request input.1 input.2)) finished

-- spec: fn.accessor.restore core.check.accessor.pass
theorem carries (s : Site Nat) (proof : Decidable (Safe s.types s.cut))
    (ok : (RestDefinition.stage s proof).check ps = .ok v) (inView : (m,p) ∈ v.places)
    (ds : List Nat) (pre post : Endings Nat) (n : Nat) :
    ∃ g : Group, g.types = s.types ∧ g.cut = s.cut ∧ g.home = s.address p ∧
      g.children = ds ∧ g.before = pre ∧ g.after = post ∧
      let src := Source.mk (YieldNames.origin s.ctx.names p) g n
      (YieldPass.stage Group m).check src = .ok (start m src) := by
  obtain ⟨a,b⟩ := (RestDefinition.accepted ..).mp ok
  exact ⟨⟨s.types,s.cut,b.2.2,ds,pre,s.address p,post⟩,rfl,rfl,rfl,rfl,rfl,rfl,
    YieldPass.member s.ctx ((YieldReturn.accepted ..).mpr a) inView _ _⟩

-- spec: fn.accessor.restore core.check.accessor.pass
theorem preserved {v w : Live Group} (forwarded : Passes m s v)
    (changes : YieldWrites.Changes v ns w) :
    (forward w).hold.entry.hold = s.hold ∧ Safe s.hold.types s.hold.cut := by
  rw [forward,(YieldWrites.retained changes).1,forwarded.2.1]
  exact ⟨rfl,s.hold.proved⟩

-- spec: fn.accessor.restore core.check.accessor.pass core.check.release
theorem last (src : Source Group) (ns : List Nat) (n : Nat)
    (root : YieldOrigin.Rooted src.root .exclusive)
    (done : Releases src.hold.types src.hold.cut (request src.hold n) xs) :
    (YieldEnd.pipeline stage .exclusive (ns ++ [n])).check src =
      .ok ⟨src.content,n,xs⟩ ∧
    ∀ p ∈ src.hold.cut.parents, Restored p xs :=
  ⟨YieldEnd.latest _ _ _ _ _ root done,src.hold.proved _ done.2.2.1⟩

-- spec: fn.accessor.restore core.check.accessor.pass core.check.release
theorem facts {v : Live Group}
    (ok : (YieldLife.leave fs args stage world).check v = .ok (out,late)) :
    v.entry.hold.children = [] ∧
    receipts v.entry.hold.cut.parts out.restored =
      v.entry.hold.before ++ (v.entry.hold.home,some v.current) :: v.entry.hold.after ∧
    (∀ p ∈ v.entry.hold.cut.parents, Restored p out.restored) ∧
    late = YieldPublish.emit (world out) (args v.entry.content) .release fs := by
  obtain ⟨⟨e,_,done⟩,published⟩ := (Stage.accepts ..).mp ok
  refine ⟨done.2.1,done.2.2.2,v.entry.hold.proved _ done.2.2.1,?_⟩
  rw [← e]
  exact ((YieldPublish.emitted ..).mpr published).symm

-- spec: fn.accessor.restore core.check.accessor.pass core.check.release
theorem blocked (v : Live Group) (fs : List YieldFacts.Fact) (args : Nat → List TupleValues.Value)
    (world : YieldEnd.Result (Store Nat) → TupleValues.World)
    (child : v.entry.hold.children ≠ []) :
    (YieldLife.leave fs args stage world).check v = .error () := by
  apply YieldLife.blocked
  rintro ⟨_,_,h,_⟩
  exact child h

end Reference.Validity.RestTransfer
