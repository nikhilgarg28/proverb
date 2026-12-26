import Proverb.GenericTypes

namespace Proverb.Generics

/-- Matching retains all ordinary type identity. Index obligations are
collected separately: they do not choose an implementation. -/
structure Match where
  types : Types := []
  indices : Indices := []
  /-- True only while the left term still belongs to the implementation's
  binder scope. Repeated bindings are already caller terms. -/
  equalities : List (Bool × Term × Term) := []
  deriving Inhabited

def matchIndex (variables : List String) (pat value : Term) (m : Match) : Match :=
  match pat with
  | .var n =>
    if variables.contains n then
      match m.indices.lookup n with
      | none => {m with indices := m.indices ++ [(n,value)]}
      | some old => {m with equalities := m.equalities ++ [(false,old,value)]}
    else {m with equalities := m.equalities ++ [(false,pat,value)]}
  | _ => {m with equalities := m.equalities ++ [
      ((termVariables pat).any variables.contains,pat,value)]}

def matchIndices (variables : List String) (ps vs : List Term) (m : Match) : Option Match :=
  if ps.length != vs.length then none else
    some ((ps.zip vs).foldl (fun m (p,v) => matchIndex variables p v m) m)

mutual
partial def matchType (parameters logical : List String) (pat value : Ty) (m : Match) : Option Match :=
  match pat,value with
  | .param n, t =>
    if parameters.contains n then
      match m.types.lookup n with
      | none => some {m with types := m.types ++ [(n,t)]}
      | some old => matchType [] [] old t m
    else if pat == value then some m else none
  | .apply n ts is, .apply q us js => do
    if n != q then none else do
      let m ← matchTypes parameters logical ts us m
      matchIndices logical is js m
  | .named n, .named q => if n == q then some m else none
  | .indexed n is, .indexed q js =>
    if n == q then matchIndices logical is js m else none
  | .perm n i, .perm q j => if n == q then some (matchIndex logical i j m) else none
  | .ptr t, .ptr u | .slice t, .slice u => matchType parameters logical t u m
  | .array t n, .array u q => if n == q then matchType parameters logical t u m else none
  | .fnPtr ps r, .fnPtr qs s => do
    if ps.map (·.1) != qs.map (·.1) then none else
      matchTypes parameters logical (r :: ps.map (·.2)) (s :: qs.map (·.2)) m
  | .externFn ps r, .externFn qs s => do
    if ps.map (·.1) != qs.map (·.1) then none else
      matchTypes parameters logical (r :: ps.map (·.2)) (s :: qs.map (·.2)) m
  | _,_ => if pat == value then some m else none
partial def matchTypes (parameters logical : List String) (ps vs : List Ty) (m : Match) : Option Match :=
  match ps,vs with
  | [],[] => some m
  | p::ps,v::vs => do
    let m ← matchType parameters logical p v m
    matchTypes parameters logical ps vs m
  | _,_ => none
end

def matchApplication (d : ImplDecl) (a : TraitApplication) : Option Match := do
  if d.application.name != a.name then none else do
    let m ← matchTypes (d.parameters.map (·.name)) d.indices
      (d.application.receiver :: d.application.types) (a.receiver :: a.types) {}
    matchIndices d.indices d.application.indices a.indices m

/-- Explicit rewrites, in source order. Merely knowing an equality does not
silently install it as a type rewrite. -/
def rewriteIndex (rewrites : List (Term × Term)) (t : Term) : Term :=
  (rewrites.foldl (fun t (a,b) => (Term.replace a b t).eval) t.eval).eval

def indexConstraints (rewrites : List (Term × Term)) (m : Match) : Bool :=
  m.equalities.all fun (pattern,a,b) =>
    rewriteIndex rewrites (if pattern then a.substMany m.indices else a) == rewriteIndex rewrites b

structure Selection where
  implementation : ImplDecl
  substitution : Match
  deriving Inhabited

/-- A unique structural candidate is selected before its indices/bounds are
checked. Failure never falls through to another implementation. -/
def select (p : Program) (a : TraitApplication) : Except String Selection := do
  let candidates := p.impls.filterMap fun d =>
    (matchApplication d a).map fun m => ({implementation := d, substitution := m} : Selection)
  match candidates with
  | [s] => pure s
  | [] => throw s!"no implementation of {a.name} matches the receiver and ordinary arguments"
  | _ => throw s!"ambiguous implementations of {a.name}"

private def u32 : Ty := .int 32
private def owned (i : Term) : Ty := .apply "Owned" [] [i]
private def tagged (self : Ty) (i : Term) : TraitApplication :=
  {name := "Tagged",receiver := self,indices := [i]}
private def ownTag : ImplDecl := {
  name := "owned-tag"
  indices := ["a"]
  application := tagged (owned (.var "a")) (.var "a") }

#guard (matchApplication ownTag (tagged (owned (.const "x")) (.const "x"))).isSome
#guard ((matchApplication ownTag (tagged (owned (.const "x")) (.const "y"))).map
  (indexConstraints [])).getD true == false
-- A checked explicit rewrite can establish index identity. Names alone cannot.
#guard ((matchApplication ownTag (tagged (owned (.const "x")) (.const "y"))).map
  (indexConstraints [(.const "x",.const "y")])).getD false
-- Receiver + trait arguments determine parameters together.
private def family : ImplDecl := {
  name := "family"
  parameters := [{name := "T"}]
  application := {name := "Family",receiver := .named "S",types := [.param "T"]} }
#guard ((matchApplication family {name := "Family",receiver := .named "S",types := [u32]}).bind
  fun m => m.types.lookup "T") == some u32
-- Equal ordinary parameters stay equal, independently of logical erasure.
#guard (matchTypes ["T"] [] [.param "T",.param "T"] [u32,.bool] {}).isNone
#guard ((matchTypes ["T"] [] [.param "T",.param "T"]
  [owned (.const "x"),owned (.const "y")] {}).map (indexConstraints [])).getD true == false

-- A caller's `b` is not the implementation's distinct binder named `b`.
private def capture : ImplDecl := {
  name := "capture",indices := ["a","b"]
  application := {name := "F",receiver := owned (.var "a"),indices := [.var "a",.var "b"]} }
#guard ((matchApplication capture {
  name := "F"
  receiver := owned (.var "b")
  indices := [.const "X",.const "X"]}).map (indexConstraints [])).getD true == false

end Proverb.Generics
