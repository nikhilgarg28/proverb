import Reference.Validity.JoinLoopCases

namespace Reference.Validity.JoinTargetCases
open JoinTarget JoinRegion JoinCases JoinHead JoinFrame VersionPath

-- spec: elab.join
def nested (n : Nat) : Place := ⟨0,[0,n]⟩

-- spec: elab.join
def order := [root,x,nested 0,nested 1,y]

-- spec: elab.join
def write (steps : List Step) : Write := ⟨0,true,.field 0 [] :: steps⟩

-- spec: elab.join
theorem truncated :
    listing order [write [.element,.field 2 []]] = [x] ∧
    listing order [write [.range]] = [x] ∧
    listing order [write [.payload,.field 0 []]] = [x] ∧
    listing order [write [.merged,.field 1 []]] = [x] := ⟨rfl,rfl,rfl,rfl⟩

-- spec: elab.join
theorem prefix_order :
    listing order [write [.field 1 []],write [.field 0 []],write [.field 1 []]] =
      [nested 0,nested 1] ∧
    listing order [write [.field 1 []],write [],write [.field 0 []]] = [x] ∧
    listing order [write [],⟨0,false,[.field 1 []]⟩] = [root] ∧
    listing order [write [],⟨0,true,[]⟩] = [root] := ⟨rfl,rfl,rfl,rfl⟩

-- spec: elab.join core.check.join core.check.loop
def sibling := {layout with dependencies := [nested 0]}

-- spec: elab.join core.check.join core.check.loop
theorem dependency :
    listing order [write [.field 0 [0]]] = [root] ∧
    declare sibling (nested 0) = .error () ∧ declare sibling ⟨0,[0,0,1]⟩ = .error () ∧
    declare sibling x = .ok 2 ∧ declare sibling root = .ok 8 ∧
    declare sibling (nested 1) = .ok 2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: elab.join core.check.join core.check.loop
theorem independent_sibling :
    JoinView.observe (point 0 1) [x] y = .original (some (.rigid 1)) ∧
    JoinView.observe (point 0 1) [root] y = .projection root [1] ∧
    JoinView.observe (point 0 1) [nested 0] x = .patched (some (.rigid 0)) [nested 0] ∧
    border [nested 0] (nested 1) = true ∧ border [nested 0] y = true ∧
    border [nested 0] ⟨0,[1,0]⟩ = false := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.join core.check.loop
theorem bad_scope :
    form layout ⟨[x],[.ref (.content 1)]⟩ = .error () ∧
    form layout ⟨[x],[.ref (.arg 0)]⟩ = .error () ∧
    form layout ⟨[x],[.rigid 0,.ref (.arg 1)]⟩ = .error () ∧
    declare {layout with snapshot := fun _ => none} y = .error () := ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.JoinTargetCases
