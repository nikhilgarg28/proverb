import Proverb.Owners

/-! Cases for `types.class.send` and `types.owner.circle`. -/
namespace Proverb.ThreadClassLitmus
open Generics

private def u32 : Ty := .int 32
private def t : Ty := .param "T"
private def of (n : String) (args : List Ty := []) : Ty := .apply n args []
private def held (n : String) (own : Bool := true) : TypeParameter := {name := n,discard := false,send := !own}

private def data (name : String) (fields : List Ty) (parameters : List String := []) : GenericStructDecl := {
  parameters := parameters.map held
  definition := {name,fields := fields.zipIdx.map fun (f,i) => (toString i,f)}}

/-- A permission that is no claim: a right to its type argument. -/
private def permission (name : String) : GenericStructDecl := {data name [] ["T"] with right := .arguments}

private def pair (a b : Ty) : Ty := of "Pair" [a,b]
private def claim (corp state : Ty) : Ty := of "Claim" [corp,u32,state]

/-- The types of std that the rules speak about. A state is named for the
claim that it is the state of. -/
private def std : List GenericStructDecl := [
  {data "OneThread" [] with oneThread := true},
  data "Current" [of "OneThread"],
  data "Option" [t] ["T"],
  data "Pair" [.param "A",.param "B"] ["A","B"],
  {data "Claim" [] ["K","I","S"] with right := .state},
  {data "Holding" [] ["S","K"] with right := .stake},
  data "Heap" [],data "Counted" [],data "Locks" [],data "Own" [],
  data "Birth" [],
  data "Full" [] ["T"],data "Owns" [] ["T"],data "Waits" [] ["T"],data "Lock" [] ["T"],data "Silent" [],
  data "Box" [.ptr t,claim (of "Heap") (of "Full" [t])] ["T"],
  data "Arc" [.ptr t,claim (of "Counted") (of "Owns" [t])] ["T"],
  data "Rc" [.ptr t,claim (of "Counted") (of "Owns" [t]),of "OneThread"] ["T"],
  data "Weak" [claim (of "Counted") (of "Waits" [t])] ["T"],
  data "Mutex" [.ptr t,claim (of "Locks") (of "Lock" [t])] ["T"]]

private def ownerTraits : List TraitDecl :=
  let over := ["K","I"].map (held · false)
  [{name := "Over",parameters := over,associated := [{name := "Of",send := false}]},
   {name := "Sole",parameters := over},{name := "Still",parameters := over},
   {name := "Exact"},{name := "SendOnly"}]

private def says (trait : String) (state corp : Ty) (names : Option Ty := none) (bounds : List TraitApplication := []) : ImplDecl := {
  name := s!"{trait} {match state with | .apply n _ _ => n | _ => "any"}"
  parameters := match state with | .apply _ [_] _ => [held "T" false] | .param n => [held n false] | _ => []
  application := {name := trait,receiver := state,types := [corp,u32]},bounds
  associated := names.toList.map fun value => {name := "Of",value}}
private def vouches (trait corp : String) : ImplDecl :=
  {name := s!"{trait} {corp}",application := {name := trait,receiver := of corp}}

private def stdImpls : List ImplDecl := [
  vouches "Exact" "Heap",vouches "SendOnly" "Counted",vouches "SendOnly" "Locks",
  says "Over" (of "Full" [t]) (of "Heap") (some t),says "Sole" (of "Full" [t]) (of "Heap"),
  says "Over" (of "Owns" [t]) (of "Counted") (some (pair t (of "Birth"))),says "Still" (of "Owns" [t]) (of "Counted"),
  says "Over" (of "Waits" [t]) (of "Counted") (some (of "Birth")),says "Still" (of "Waits" [t]) (of "Counted"),
  says "Over" (of "Lock" [t]) (of "Locks") (some t),says "Sole" (of "Lock" [t]) (of "Locks")]

private def program (more : List GenericStructDecl) (traits : List TraitDecl := [])
    (impls : List ImplDecl := []) : Program :=
  {genericStructs := std ++ more,traits := ownerTraits ++ traits,impls := stdImpls ++ impls}

private def sends (p : Program) (t : Ty) (parameters : List TypeParameter := []) : Option Bool :=
  let p := withReached p
  (hasSend p (p.reached.getD []) {parameters} t).toOption

private def base := program [
  data "Chain" [u32,of "Option" [of "Box" [of "Chain"]]],
  data "Ring" [of "Option" [of "Box" [of "Ring"]],of "Option" [of "Rc" [u32]]],
  data "Grows" [t,.ptr (of "Grows" [of "Option" [t]])] ["T"],
  data "Tag" [] ["T"],
  permission "Right",
  data "Any" [claim (.param "K") (.param "S")] ["K","S"]]

#guard sends base u32 == some true
#guard sends base (of "Current") == some false
#guard sends base (of "Box" [u32]) == some true
-- a container lacks it where what it holds does
#guard sends base (of "Box" [of "Current"]) == some false
#guard sends base (of "Arc" [of "Rc" [u32]]) == some false
#guard sends base (.ptr (of "Current")) == some false
-- a claim reaches what its state names, if its Corp vouches for it
#guard sends base (claim (of "Heap") (of "Full" [u32])) == some true
#guard sends base (claim (of "Heap") (of "Full" [of "Current"])) == some false
#guard sends base (claim (of "Counted") (of "Waits" [of "Current"])) == some true
-- one whose state doesn't say, or says it for another Corp only
#guard sends base (claim (of "Heap") (of "Silent")) == some false
#guard sends base (claim (of "Heap") (of "Owns" [u32])) == some false
#guard sends base (claim (of "Counted") (of "Silent")) == some true
-- a Corp that vouches for nothing
#guard sends base (claim (of "Own") (of "Full" [u32])) == some false
-- a bare stake doesn't say, but all of `Counted` has `Send`
#guard sends base (of "Holding" [u32,of "Heap"]) == some false
#guard sends base (of "Holding" [u32,of "Counted"]) == some true
#guard sends base (.array (of "Current") 2) == some false
-- a function that takes one holds none
#guard sends base (.fnPtr [(.shr,of "Current")] .unit) == some true
-- a type that holds itself behind a pointer has an answer
#guard sends base (of "Chain") == some true
#guard sends base (of "Ring") == some false
#guard sends base (of "Grows" [u32]) == some true
#guard sends base (of "Grows" [of "Current"]) == some false
-- a parameter that no part mentions does not count
#guard sends base (of "Tag" [of "Current"]) == some true
-- a permission that is no claim
#guard sends base (of "Right" [u32]) == some true
#guard sends base (of "Right" [of "Current"]) == some false
-- a claim whose state is a parameter is looked up where that is filled in
#guard sends base (of "Any" [of "Heap",of "Full" [u32]]) == some true
#guard sends base (of "Any" [of "Heap",of "Full" [of "Current"]]) == some false
#guard sends base (of "Any" [of "Heap",of "Silent"]) == some false
#guard sends base (of "Any" [of "Heap",.param "S"]) [held "S"] == some false
-- a Corp may vouch for some of its claims only
private def kept (t : Ty) : Ty := claim (of "Kept" [t]) (of "Silent")
private def withKept := program [data "Kept" [] ["T"],data "Keeper" [kept t] ["T"],data "Mine" [kept (of "Mine")]] []
  [{name := "SendOnly Kept",parameters := [held "T" false],application := {name := "SendOnly",receiver := of "Kept" [t]}}]
#guard sends withKept (kept u32) == some true
#guard sends withKept (kept (of "Current")) == some false
#guard sends withKept (of "Keeper" [u32]) == some true
#guard sends withKept (of "Keeper" [of "Current"]) == some false
#guard sends withKept (of "Mine") == some true
-- parameters go by their marks
#guard sends base (of "Box" [t]) [held "T"] == some false
#guard sends base (of "Box" [t]) [held "T" false] == some true

private def link (own : Bool) : TraitDecl :=
  {name := "Linked",associated := [{name := "Link",send := !own}]}
private def linked (n : String) (receiver value : Ty) : ImplDecl :=
  {name := n,application := {name := "Linked",receiver},associated := [{name := "Link",value}]}
private def linkOf (receiver : Ty) : Ty := .assoc "Linked" receiver [] [] "Link" []
private def bounded (d : GenericStructDecl) : GenericStructDecl :=
  {d with bounds := [{name := "Linked",receiver := .param "S"}]}

private def withLinks := program [
    data "One" [],data "Two" [],
    bounded (data "Joint" [linkOf (.param "S")] ["S"]),
    bounded (data "Wrap" [.param "S"] ["S"]),
    bounded (data "Runs" [linkOf (.param "S"),.ptr (of "Runs" [of "Wrap" [.param "S"]])] ["S"])]
  [link true] [linked "one" (of "One") u32,linked "two" (of "Two") (of "Current")]

-- an associated type is looked up where an argument fixes it
#guard sends withLinks (of "Joint" [of "One"]) == some true
#guard sends withLinks (of "Joint" [of "Two"]) == some false
-- one whose arguments grow without end has no `Send`
#guard sends withLinks (of "Runs" [of "One"]) == some false

private def refused (more : List GenericStructDecl) (traits : List TraitDecl := [])
    (impls : List ImplDecl := []) : List OwnerNode := circles (program more traits impls)

private def node : Ty := of "Node"
private def opt (t : Ty) : Ty := of "Option" [t]
private def shared (t : Ty) : Ty := of "Arc" [t]
private def locked (t : Ty) : Ty := of "Mutex" [t]

-- std itself
#guard refused [] == []
#guard refused [data "Node" [opt (shared (locked node))]] == [.type "Node"]
-- by both fields, one after the other
#guard refused [data "Node" [opt (shared node),opt (locked node)]] == [.type "Node"]
-- nothing in it can change
#guard refused [data "Node" [opt (shared node)]] == []
-- each link has one owner
#guard refused [data "Node" [opt (locked node)]] == []
#guard refused [data "Node" [opt (of "Box" [node])]] == []
#guard refused [data "Node" [opt (of "Weak" [locked node])]] == []
-- by way of a generic type of the program's own
#guard refused [data "Cell" [shared (locked t)] ["T"],data "Node" [of "Cell" [node]]] ==
  [.type "Node"]
-- by way of another declaration, which is then refused as well
#guard refused [data "Node" [shared (of "Other")],data "Other" [locked node]] ==
  [.type "Node",.type "Other"]
-- a pointer owns nothing
#guard refused [data "Node" [.ptr (shared (locked node))]] == []

private def joint := bounded (data "Joint" [opt (linkOf (.param "S"))] ["S"])

-- the implementation closes the way, and nothing else does
#guard refused [data "Key" [],joint] [link true]
    [linked "key" (of "Key") (shared (locked (of "Joint" [of "Key"])))] ==
  [.definition "key" "Link"]
#guard refused [data "Key" [],joint] [link true] [linked "key" (of "Key") (shared (of "Joint" [of "Key"]))] ==
  []

-- a bare stake of the Heap leads to every type, but what it owns can't change
#guard refused [data "Raw" [of "Holding" [u32,of "Heap"]]] == []
#guard refused [data "Raw" [of "Holding" [u32,of "Counted"]]] == [.type "Raw"]
-- a state that doesn't say
#guard refused [data "Raw" [claim (of "Counted") (of "Silent")]] == [.type "Raw"]
-- one that is not known leads to itself where it is filled in
private def any := data "Any" [claim (.param "K") (.param "S")] ["K","S"]
#guard refused [any] == []
#guard refused [any,data "Node" [of "Any" [of "Counted",of "Owns" [locked node]]]] == [.type "Node"]
#guard refused [any,data "Node" [of "Any" [of "Heap",of "Full" [locked node]]]] == []
-- a permission that is no claim is neither shared nor open, and one with a
-- claim in it is no more than its parts
#guard refused [permission "Right",data "Node" [of "Right" [locked node]]] == []
#guard refused [{data "Part" [claim (of "Counted") (of "Waits" [t])] ["T"] with right := .arguments},
  data "Node" [of "Part" [shared (locked node)]]] == []
#guard refused [permission "Right",data "Node" [of "Right" [shared (locked node)]]] == [.type "Node"]

-- the handle of a thread that gives a `T`
private def running : GenericStructDecl := {data "Running" [.ptr t] ["T"] with right := .handle}
#guard refused [running,data "Node" [of "Option" [of "Running" [node]]]] == [.type "Node"]
#guard refused [running,data "Node" [of "Running" [u32]]] == []

end Proverb.ThreadClassLitmus
