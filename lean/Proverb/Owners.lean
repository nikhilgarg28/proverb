import Proverb.GenericEnvironment

/-! # No type owns itself (`types.owner.circle`)

A type leads to its parts and to what a claim to memory in it owns. A way that
passes a shared claim and an open one could tie a value into a circle
that nobody ends. The check goes over the declarations: what a declaration
leads to is worked out once, for its parameters, and an instance puts its
arguments in. -/
namespace Proverb.Generics

/-- What a way has passed. -/
structure Passed where
  shared : Bool := false
  opened : Bool := false
  deriving Repr, BEq, Inhabited

def Passed.join (a b : Passed) : Passed := ⟨a.shared || b.shared, a.opened || b.opened⟩

/-- A declaration, or the associated type that an implementation defines. -/
inductive OwnerNode where
  | type (name : String)
  | definition (implementation member : String)
  deriving Repr, BEq, Inhabited

/-- Where the ways out of a type end. -/
inductive OwnerEnd where
  | node (n : OwnerNode)
  | parameter (position : Nat)
  /-- an associated type of what the declaration is given, or a claim that
  such a thing settles -/
  | projection (t : Ty)
  /-- a claim that does not say what it owns -/
  | everyType
  deriving Repr, BEq, Inhabited

abbrev Ways := List (OwnerEnd × Passed)
abbrev WayTable := List (String × Ways)

private def through (by_ : Passed) (ways : Ways) : Ways := ways.map fun (e,b) => (e,by_.join b)
private def merge (a b : Ways) : Ways := a ++ (b.filter (!a.contains ·)).eraseDups

private def names (d : GenericStructDecl) : List String := d.parameters.map (·.name)

/-- The ways out of a type that a declaration writes. `seen` has the
associated types that are being looked up. -/
partial def ways (p : Program) (table : WayTable) (s : Scope) (parameters : List String)
    (seen : List Ty) : Ty → Ways
  | .param n => match parameters.findIdx? (· == n) with
    | some i => [(.parameter i,{})]
    | none => []
  | .array t _ | .slice t => ways p table s parameters seen t
  | t@(.apply n args is) => Id.run do
    let mut all := [(.node (.type n),{})]
    let some d := p.genericStructs.find? (·.definition.name == n) | return all
    if d.isClaim then
      let some c := claimed p s d.right args |
        return if nodes t > reachLimit then [(.everyType,⟨true,true⟩)] else [(.projection t,{})]
      let by_ : Passed := {shared := c.shared,opened := c.opened}
      let some t := c.names | return [(.everyType,by_)]
      return through by_ (ways p table s parameters seen t)
    for (e,passed) in (table.lookup n).getD [] do
      let found := match e with
        -- `circles` goes on from the declaration itself
        | .node _ | .everyType => []
        | .parameter i => ((args[i]?).map (ways p table s parameters seen)).getD []
        | .projection t => ways p table s parameters seen (subst ((names d).zip args) (d.indices.zip is) t)
      all := merge all (through passed found)
    return all
  | t@(.assoc name _ _ _ member _) => Id.run do
    -- one that leads to itself with arguments that grow leads to whatever
    -- an implementation of its trait defines for it
    if nodes t > reachLimit || seen.length > reachLimit then
      return (p.impls.filter fun i => i.application.name == name &&
        i.associated.any (·.name == member)).map fun i => (.node (.definition i.name member),{})
    let .assoc name receiver types indices member own := t | return []
    let app : TraitApplication := {name,receiver,types,indices}
    let .ok (.implementation chosen) := evidence p s app | return [(.projection t,{})]
    let here := (.node (.definition chosen.implementation.name member),{})
    if seen.contains t then return [here]
    let some value := chosen.implementation.associated.find? (·.name == member) | return [here]
    let m := chosen.substitution
    return merge [here] (ways p table s parameters (t :: seen)
      (subst m.types (value.indices.zip own ++ m.indices) value.value))
  -- a pointer owns nothing, and neither does a function
  | _ => []

/-- Whether a permission has a claim to memory as a part. -/
private partial def holdsClaim (p : Program) (d : GenericStructDecl) (seen : List String := []) : Bool :=
  !seen.contains d.definition.name && d.definition.fields.any fun
    | (_,.apply n _ _) => (p.genericStructs.find? (·.definition.name == n)).any fun u =>
      u.isClaim || u.right == .arguments && holdsClaim p u (d.definition.name :: seen)
    | _ => false

/-- The ways out of a declaration by its own fields. -/
private def ownWays (p : Program) (table : WayTable) (d : GenericStructDecl) : Ways :=
  let s : Scope := {parameters := d.parameters,bounds := d.bounds}
  let fields := d.definition.fields.foldl (init := []) fun all (_,t) =>
    merge all (ways p table s (names d) [] t)
  -- a claim is worked out where it is written
  if d.isClaim then []
  -- what runs may own its own handle, by something that it shares
  else if d.right == .handle then
    merge fields ((List.range d.parameters.length).map fun i => (.parameter i,⟨true,true⟩))
  else if d.right == .arguments && !holdsClaim p d then
    merge fields ((List.range d.parameters.length).map fun i => (.parameter i,{}))
  else fields

partial def wayTable (p : Program) (table : WayTable := []) : WayTable :=
  let next := p.genericStructs.map fun d =>
    (d.definition.name,merge ((table.lookup d.definition.name).getD []) (ownWays p table d))
  if next == table then table else wayTable p next

/-- The declarations and implementations that lead back to themselves by a
shared claim and an open one. -/
def circles (p : Program) : List OwnerNode :=
  let p := if p.reached.isSome then p else withReached p
  let table := wayTable p
  let edges : List (OwnerNode × Ways) :=
    table.map (fun (n,ws) => (.type n,ws)) ++ p.impls.flatMap fun i => i.associated.map fun a =>
      let s : Scope := {parameters := i.parameters,bounds := i.bounds}
      (.definition i.name a.name,ways p table s (i.parameters.map (·.name)) [] a.value)
  let all := edges.map (·.1)
  -- one step on from what is reached so far
  let step (reached : List (OwnerNode × Passed)) := reached.flatMap fun (n,passed) =>
    ((edges.lookup n).getD []).flatMap fun (e,more) => match e with
      | .node m => [(m,passed.join more)]
      | .everyType => all.map fun m => (m,passed.join more)
      | _ => []
  all.filter fun n => Id.run do
    let mut reached := [(n,({} : Passed))]
    -- a shortest way passes each node at most once for each of the four
    -- things it may have passed
    for _ in [:4 * all.length + 1] do
      let more := (step reached).eraseDups.filter (!reached.contains ·)
      if more.isEmpty then break
      reached := reached ++ more
    return reached.contains (n,{shared := true,opened := true})

end Proverb.Generics
