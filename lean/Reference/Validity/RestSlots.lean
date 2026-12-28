import Reference.Validity.RestAccess
import Reference.Validity.RestCases
import Reference.Validity.YieldPublic

/-! Payload programs at the typed Slot boundary. Tags, result contents and owner observations are kept distinct. An exported tautology about the component alone cannot give a fact about the restored owner. -/
namespace Reference.Validity.RestSlots
open RestFrame RestLaw RestTypes RestChecks RestRelease

-- spec: fn.accessor.restore
def full (old : A) := free [mutablePart (addr 0) old]

-- spec: fn.accessor.restore
theorem linear (old next : A) :
    Safe (any A) (full old) ∧
    (stage (any A) (full old)).check ⟨.parent,[],[(addr 0,some next)]⟩ =
      .ok [(addr 0,next)] := ⟨safe _ _,rfl⟩

-- spec: fn.accessor.restore
def getOrPut (entry : Option A) (next : A) := full (entry.getD next)

-- spec: fn.accessor.restore
theorem conditional (x y z : A) :
    getOrPut (some x) y = full x ∧ getOrPut none y = full y ∧
    (stage (any A) (getOrPut (some x) y)).check ⟨.parent,[],[(addr 0,some z)]⟩ =
      .ok [(addr 0,z)] ∧
    (stage (any A) (getOrPut none y)).check ⟨.parent,[],[(addr 0,some z)]⟩ =
      .ok [(addr 0,z)] := ⟨rfl,rfl,rfl,rfl⟩

-- spec: fn.accessor.restore
def held (old : Nat) : RestTransfer.Group :=
  ⟨any Nat,full old,safe _ _,[],[],addr 0,[]⟩

-- spec: fn.accessor.restore
def payload (old : Nat) : YieldPass.Source RestTransfer.Group :=
  ⟨.part (.direct (.parameter 0 .write)) (.field 0),held old,old⟩

-- spec: fn.accessor.restore
theorem replace (x : Nat) (xs : List Nat) (y : Nat) :
    (YieldEnd.pipeline RestTransfer.stage .exclusive (xs ++ [y])).check (payload x) =
      .ok ⟨x,y,[(addr 0,y)]⟩ :=
  (RestTransfer.last (payload x) xs y ((YieldOrigin.permitted ..).mp rfl)
    (xs := [(addr 0,y)]) ⟨rfl,rfl,⟨.write rfl .nil,rfl⟩,rfl⟩).1

-- spec: fn.accessor.restore
theorem put :
    (YieldEnd.pipeline RestTransfer.stage .exclusive [42]).check (payload 7) =
      .ok ⟨7,42,[(addr 0,42)]⟩ :=
  replace 7 [] 42

-- spec: fn.accessor.restore
theorem no_replace (x : A) :
    (stage (any A) (full x)).check ⟨.parent,[],[(addr 0,none)]⟩ =
      .error (.inl (.inr ())) := moved _ _ _ List.mem_cons_self

-- spec: fn.accessor.restore
theorem old_contents :
    (YieldEnd.pipeline RestTransfer.stage .exclusive [42]).check (payload 7) ≠
      .ok ⟨7,42,[(addr 0,7)]⟩ := by rw [put]; simp

-- spec: fn.accessor.restore
theorem old_result :
    (YieldEnd.pipeline RestTransfer.stage .exclusive [42]).check (payload 7) ≠
      .ok ⟨42,42,[(addr 0,42)]⟩ := by rw [put]; simp

-- spec: fn.accessor.restore
theorem no_full : ¬ ∃ v, (none : Option Nat) = some v := by simp

-- spec: fn.accessor.restore
theorem branch : (getOrPut (some 41) 9).parts ≠ (full 9).parts := by
  intro h; cases h

-- spec: fn.accessor.restore
theorem discard {V S : Type} (invoke : CoreDrop.Invoke V S)
    (env : Option DropStatus.Contract → S) (v : V) (k : Nat) :
    ¬ DropGeneric.Uniform invoke env v k ⟨true,.unrestricted⟩ (.lose .ignore) :=
  YieldReceipts.ignored invoke env v k

open YieldPublic YieldPublish

-- spec: fn.accessor.restore
theorem no_relation :
    let first : TupleValues.World := ⟨fun _ => 7,fun _ => 42,fun _ => 42⟩
    let other : TupleValues.World := ⟨fun _ => 7,fun _ => 9,fun _ => 42⟩
    let self : YieldFacts.Fact := ⟨.gives,0,equation (.ref ⟨.slot 0,true⟩) (.ref ⟨.slot 0,true⟩)⟩
    emit first (observation 7) .release [self] = emit other (observation 7) .release [self] ∧
    emit first (observation 7) .release [packet true] ≠
      emit other (observation 7) .release [packet true] := by
  exact ⟨rfl,by intro h; cases h⟩

end Reference.Validity.RestSlots
