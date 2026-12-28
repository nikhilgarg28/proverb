import Reference.Validity.BodySite
import Reference.Validity.SignatureCases

namespace Reference.Validity.BodyCases
open OpeningAccess OpeningRecord BodyContext BodyLookup BodySite
open NameCases (root child)
open DependencyCases (owner application before callerAt)
open EquationCases (x y goal)

-- spec: logic.unfold.context logic.unfold.lookup
def decl (home : Home) (blockId : Nat) (traitId : Option Nat) : Member :=
  ⟨⟨home,8,blockId,[0]⟩,blockId,traitId,.named 0 2 [x],true⟩

-- spec: logic.unfold.lookup logic.unfold.context
def body (home : Home) : Request :=
  {application false with origin := ⟨home,.member owner⟩}

-- spec: logic.unfold.lookup logic.unfold.context logic.unfold.helpers
def path (r : Request) : Path := ⟨.original,⟨true,true,[some r]⟩⟩

-- spec: logic.unfold.lookup logic.unfold.context
def imported (h : Home) : Path :=
  ⟨.alias 9 (.imported h 10 (.exported root .original)),(path (body h)).resolved⟩

-- spec: logic.unfold.context
theorem identities :
    let aliasT := TypeHead.alias 4 (.alias 5 (.named 0 2 [y]))
    let m := decl root 1 none
    form {m with receiver := aliasT} = .ok (callerAt root) ∧
    form {m with receiver := .tuple [x,y]} = .ok ⟨root,some (.tuple 2)⟩ ∧
    form {m with receiver := .primitive 2} = .ok ⟨root,some (.primitive 2)⟩ ∧
    form {m with receiver := .builtin 2 []} = .ok ⟨root,some (.builtin 2)⟩ ∧
    form {m with placed := false} = .error () := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.context logic.unfold.lookup
theorem blocks (a b : Option Nat) :
    let m := decl root 8 b
    let p := path (body root)
    form (decl root 2 a) = form m ∧
    atPath (.member m) p = .ok before ∧
    atPath (.lexical (.member m)) p = .ok before ∧
    atPath (.member {m with receiver := .alias 2 m.receiver}) p = .ok before :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.context logic.unfold.lookup
theorem direction :
    let p := path (body root)
    let q := imported child
    let grand := Home.mk 0 [1,3]
    atPath (.member (decl child 3 none)) p = .ok before ∧
    atPath (.member (decl child 3 (some 2))) (imported root) = .ok before ∧
    atPath (.member (decl grand 3 none)) p = .ok before ∧
    atPath (.member (decl root 3 none)) q = .error () ∧
    atPath (.member (decl ⟨0,[2]⟩ 3 none)) q = .error () ∧
    atPath (.member (decl ⟨1,[]⟩ 3 none)) p = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.context logic.unfold.lookup logic.unfold.helpers
theorem other :
    let wrong := TypeHead.named 0 3 [x]
    let p := path (body root)
    atPath (.member {decl root 8 none with receiver := wrong}) p = .error () ∧
    atPath (.member {decl child 8 none with receiver := wrong}) p = .error () ∧
    atPath (.member {decl root 8 none with receiver := .named 1 2 [x]}) p = .error () ∧
    atPath (.member {decl root 8 none with receiver := .primitive 2}) p = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem helper :
    let s := Place.member (decl root 8 none)
    let p := path (body root)
    atPath (.free root) p = .error () ∧
    atPath (.nested s root) p = .error () ∧
    atPath (.release (.traitDefault root) owner) p = .error () ∧
    atPath (.called (.free root) (callerAt root)) p = .error () ∧
    atPath (.free ⟨1,[]⟩) p = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.context logic.unfold.lookup
theorem instances :
    let a := body root
    let b := Request.mk 3 a.origin (DependencyCases.property false) (goal _) (fun _ => y)
    let p := Place.member (decl root 2 none)
    atPath p (path a) = .ok before ∧
    atPath p (path b) = .ok ⟨3,5,⟨.app (.leaf (.name 3)) y,EquationCases.call 1 y y⟩⟩ ∧
    before.equation.left ≠ EquationPattern.Expr.app (.leaf (.name 3)) y :=
  ⟨rfl,rfl,by decide⟩

-- spec: logic.unfold.lookup
theorem earlier_checks :
    let r := body root
    let c := callerAt root
    let failed := {r with context := {r.context with application := fun _ => false}}
    lookup c ⟨false,true,[some r]⟩ = .error () ∧
    lookup c ⟨true,false,[some r]⟩ = .error () ∧
    lookup c ⟨true,true,[some r, some (body child)]⟩ = .error () ∧
    lookup c ⟨true,true,[some r,none]⟩ = .error () ∧
    lookup c ⟨true,true,[some failed]⟩ = .error () ∧
    lookup c ⟨true,true,[some {r with origin := ⟨root,.indirect⟩}]⟩ = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.BodyCases
