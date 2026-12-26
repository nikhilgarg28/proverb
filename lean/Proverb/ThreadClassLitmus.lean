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

private def permission (name : String) (sole still : Bool := false) (bare : Bool := false) : GenericStructDecl :=
  {data name [] ["T"] with over := .arguments,sole,still,bare}

/-- The types of std that the rules speak about, as they will be declared. -/
private def std : List GenericStructDecl := [
  {data "OneThread" [] with oneThread := true},
  data "Current" [of "OneThread"],
  data "Option" [t] ["T"],
  permission "Grant" (sole := true) (still := true),
  data "Box" [.ptr t,of "Grant" [t]] ["T"],
  permission "Counted" (still := true),
  data "Arc" [.ptr t,of "Counted" [t]] ["T"],
  data "Rc" [.ptr t,of "Counted" [t],of "OneThread"] ["T"],
  permission "Lock" (sole := true),
  data "Mutex" [.ptr t,of "Lock" [t]] ["T"],
  permission "Watch" (bare := true),
  data "Weak" [.ptr t,of "Watch" [t]] ["T"],
  {data "Unknown" [] with over := .everyType}]

private def program (more : List GenericStructDecl) (traits : List TraitDecl := [])
    (impls : List ImplDecl := []) : Program := {genericStructs := std ++ more,traits,impls}

private def sends (p : Program) (t : Ty) (parameters : List TypeParameter := []) : Option Bool :=
  (hasSend p (reachTable p) {parameters} t).toOption

private def base := program [
  data "Chain" [u32,of "Option" [of "Box" [of "Chain"]]],
  data "Ring" [of "Option" [of "Box" [of "Ring"]],of "Option" [of "Rc" [u32]]],
  data "Grows" [t,.ptr (of "Grows" [of "Option" [t]])] ["T"],
  data "Tag" [] ["T"]]

#guard sends base u32 == some true
#guard sends base (of "Current") == some false
#guard sends base (of "Box" [u32]) == some true
-- a container lacks it where what it holds does
#guard sends base (of "Box" [of "Current"]) == some false
#guard sends base (of "Arc" [of "Rc" [u32]]) == some false
#guard sends base (.ptr (of "Current")) == some false
-- a permission reaches what it is over
#guard sends base (of "Grant" [of "Current"]) == some false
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
-- a permission that does not say what it is over
#guard sends base (of "Unknown") == some false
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

-- std itself. `Unknown` could lead to itself, since it doesn't say.
#guard refused [] == [.type "Unknown"]
#guard refused [data "Node" [opt (shared (locked node))]] == [.type "Unknown",.type "Node"]
-- by both fields, one after the other
#guard refused [data "Node" [opt (shared node),opt (locked node)]] == [.type "Unknown",.type "Node"]
-- nothing in it can change
#guard refused [data "Node" [opt (shared node)]] == [.type "Unknown"]
-- each link has one owner
#guard refused [data "Node" [opt (locked node)]] == [.type "Unknown"]
#guard refused [data "Node" [opt (of "Box" [node])]] == [.type "Unknown"]
#guard refused [data "Node" [opt (of "Weak" [locked node])]] == [.type "Unknown"]
-- by way of a generic type of the program's own
#guard refused [data "Cell" [shared (locked t)] ["T"],data "Node" [of "Cell" [node]]] ==
  [.type "Unknown",.type "Node"]
-- by way of another declaration, which is then refused as well
#guard refused [data "Node" [shared (of "Other")],data "Other" [locked node]] ==
  [.type "Unknown",.type "Node",.type "Other"]
-- a pointer owns nothing
#guard refused [data "Node" [.ptr (shared (locked node))]] == [.type "Unknown"]

private def joint := bounded (data "Joint" [opt (linkOf (.param "S"))] ["S"])

-- the implementation closes the way, and nothing else does
#guard refused [data "Key" [],joint] [link true]
    [linked "key" (of "Key") (shared (locked (of "Joint" [of "Key"])))] ==
  [.type "Unknown",.definition "key" "Link"]
#guard refused [data "Key" [],joint] [link true] [linked "key" (of "Key") (shared (of "Joint" [of "Key"]))] ==
  [.type "Unknown"]

end Proverb.ThreadClassLitmus
