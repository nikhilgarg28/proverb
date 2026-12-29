import Reference.Validity.RestChecks
import Reference.Validity.RestNest

/-! Concrete observation boundaries for disjoint fields, linear replacement and nested split. Values stand for the contents of the locations. An inner hold blocks access through its own parent while its sibling remains accessible. -/
namespace Reference.Validity.RestCases
open RestFrame RestLaw RestTypes RestChecks RestRelease

-- spec: fn.accessor.restore core.check.release
def group (x y z : A) := free
  [mutablePart (addr 0) x,mutablePart (addr 1) y,savedPart (addr 2) z]

-- spec: fn.accessor.restore core.check.release
theorem replacement (x y z new : A) :
    Safe (any A) (group x y z) ∧
    (stage (any A) (group x y z)).check
      ⟨.parent,[],[(addr 0,some new),(addr 1,some y)]⟩ =
      .ok [(addr 0,new),(addr 1,y),(addr 2,z)] :=
  ⟨safe _ _,rfl⟩

-- spec: fn.accessor.restore core.check.release
theorem missing (x y z : A) :
    (stage (any A) (group x y z)).check
      ⟨.parent,[],[(addr 0,none),(addr 1,some y)]⟩ = .error (.inl (.inr ())) :=
  moved _ _ _ List.mem_cons_self

-- spec: fn.accessor.restore core.check.release
def two (x y : Nat) := free (pairParts x y)

-- spec: fn.accessor.restore core.check.release
def update (x y : Nat) : Endings Nat := [(addr 0,some x),(addr 1,some y)]

-- spec: fn.accessor.restore core.check.release
def pair (x y : Nat) : Store Nat := [(addr 0,x),(addr 1,y)]

-- spec: fn.accessor.restore core.check.release
theorem split :
    (RestDefinition.stage ⟨YieldExamples.parent,YieldAliases.both,whereAt,any Nat,two 0 0⟩
      (.isTrue (safe _ _))).check (YieldAliases.pair YieldExamples.a YieldExamples.b) =
      .ok (YieldAliases.made YieldExamples.a YieldExamples.b) ∧
    (stage (any Nat) (two 0 0)).check ⟨.parent,[],update 10 20⟩ = .ok (pair 10 20) :=
  ⟨rfl,rfl⟩

-- spec: fn.accessor.restore core.check.release
theorem reversed :
    (stage (any Nat) (two 0 0)).check
      ⟨.parent,[],[(addr 1,some 10),(addr 0,some 20)]⟩ = .error (.inl (.inr ())) := rfl

-- spec: fn.accessor.restore core.check.release
theorem through_alias :
    (stage (any Nat) (free
      [mutablePart (addr 0) 0,savedPart (addr 1) 0,mutablePart (addr 2) 0])).check
      ⟨.parent,[],[(addr 0,some 1),(addr 2,some 2)]⟩ =
      .ok [(addr 0,1),(addr 1,0),(addr 2,2)] ∧
    (stage (any Nat) (free
      [mutablePart (addr 1) 0,mutablePart (addr 0) 1,savedPart (addr 2) 2])).check
      ⟨.parent,[],[(addr 1,some 10),(addr 0,some 20)]⟩ =
      .ok [(addr 1,10),(addr 0,20),(addr 2,2)] ∧
    (stage (any Nat) (group 20 10 2)).check ⟨.parent,[],update 20 20⟩ =
      .ok [(addr 0,20),(addr 1,20),(addr 2,2)] := ⟨rfl,rfl,rfl⟩

-- spec: fn.accessor.restore core.check.release
def nested (first second : Nat) : RestTree.Plan Nat :=
  .parent .empty (any Nat) (two 0 0) (fun _ => update first second)

-- spec: fn.accessor.restore core.check.release
def outer (inner : RestTree.Plan Nat) : RestTree.Plan Nat :=
  .parent inner (any Nat) (free
    [mutablePart (addr 0) 0, mutablePart (addr 1) 0,
     mutablePart (addr 2) 0, mutablePart (addr 3) 0])
    (fun xs => match xs with
      | [[_,(_,b)]] => update 3 b ++ [(addr 2,some 0),(addr 3,some 4)]
      | _ => [])

-- spec: fn.accessor.restore core.check.release
theorem inner_first (a b : Nat) :
    RestNest.Certified (outer (nested a b)) ∧
    (RestTree.stage Nat).check (outer (nested a b)) =
      .ok [pair 3 b ++ [(addr 2,0),(addr 3,4)]] :=
  ⟨⟨⟨trivial,safe _ _⟩,safe _ _⟩,rfl⟩

-- spec: fn.accessor.restore core.check.release
theorem incomplete :
    (RestTree.stage Nat).check
      (outer (.parent .empty (any Nat) (two 0 0) (fun _ => [(addr 0,some 1)]))) = .error () :=
  RestTree.no_bypass rfl _ _ _

-- spec: fn.accessor.restore core.check.release
theorem early (a b : Nat) :
    (stage (any Nat) (two 0 0)).check ⟨.parent,[1],update a b⟩ = .error (.inl (.inl ())) :=
  pending _ _ _ 1 []

end Reference.Validity.RestCases
