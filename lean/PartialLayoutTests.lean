import Proverb.CoreSpec.Protection
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Shares
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Lists
import Proverb.CoreSpec.Exact

open Proverb.CoreSpec Proverb.CoreSpec.Kernel

private def slot (t : Ty) : Ty := .named "std::heap::Slot" [t] [] []
private def named (s : String) : Ty := .named s [] [] []
private def original : StructDecl :=
  { name := "S", plain := true, fields := [("x", .bool), ("y", .array .char (.lit 2))] }
private def companion : StructDecl :=
  { name := "P", plain := true, partialOf := some "S"
    fields := [("x", slot .bool), ("y", .array (slot .char) (.lit 2))] }

def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers
    (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let e : EnumDecl :=
    { name := "std::heap::Slot", union := true, plain := true
      typeParams := [{ name := "T" }]
      variants := [("Uninit", []), ("Init", [.param "T"])] }
  let program (a b : StructDecl) : Program := { base with enums := [e], structs := [a,b] }
  let p := program original companion
  let check (q : Program) (ok : Bool) : IO Unit := do
    let portable ← IO.ofExcept (q.reread base.exported)
    match portable.withSnapshots.check with
    | .ok _ => unless ok do throw (IO.userError "forged partial link accepted")
    | .error err => unless !ok && err.detail == "invalid partial struct layout" do
        throw (IO.userError s!"unexpected verdict {err}")
  check p true
  for d in [ { companion with partialOf := some "Missing" },
             { companion with partialOf := some "P" },
             { companion with typeParams := [{name := "T"}] },
             { companion with fields := companion.fields.reverse },
             { companion with fields := companion.fields.take 1 },
             { companion with fields := [("x", slot .char), ("y", slot (.array .char (.lit 2)))] },
             { companion with fields := [("x", slot .bool), ("y", .array (slot .char) (.lit 3))] },
             { companion with align := some (.lit 64) },
             { companion with fixedLayout := true },
             { companion with cAbi := true },
             { companion with coerceField := some 0 },
             { companion with proofs := ["x"] } ] do
    check (program original d) false
  let nested (arg : Ty) : Program := { p with structs := [
    {original with typeParams := [{name := "T"}]},
    {companion with typeParams := [{name := "T"}]},
    {original with name := "Outer", fields := [("inner", .named "S" [.bool] [] [])]},
    {companion with
      name := "OuterPartial"
      partialOf := some "Outer"
      fields := [("inner", .named "P" [arg] [] [])]}] }
  check (nested .bool) true
  check (nested .char) false
  let params : List Kernel.TyParam := [{name := "N", const := true}]
  let aligned := {original with typeParams := params, align := some (.param "N")}
  let other := {companion with typeParams := params, align := some (.param "N")}
  check (program aligned other) true
  check (program aligned {other with align := some (.lit 64)}) false
  let pass : StructDecl := { name := "Pass", fields := [], phantom := true, plain := true }
  for t in [named "Pass", .named "Tag" [] [.var "x"] [], .logical (.ty (c "Nat")) .plain] do
    let a := {original with fields := [("x", .bool), ("y", t)]}
    let b := {companion with fields := [("x", slot .bool), ("y", slot t)]}
    if Protection.linkOk {p with structs := [a,b,pass]} b then
      throw (IO.userError "linked a permission, dependent or logical field")
  check {p with enums := [{e with union := false}]} false
  check (program {original with fields := [], partialOf := some "P"} {companion with fields := []}) false
  let (a,b) := (named "S",named "P")
  for (t,u) in [(a,b),(b,a)] do
    unless (Protection.record p none t u).isSome do throw (IO.userError "pair refused")
    unless (Protection.record p none t (named "Other")).isNone do throw (IO.userError "third type")
    unless (Storage.bytesOf p t).toOption == some (12,4) do throw (IO.userError "wrong layout")
  for d in [{original with linear := true}, {original with drop := some "drop"},
            {original with «sealed» := some "vault"}, {original with phantom := true},
            {original with cell := some .bool}] do
    unless (Protection.record (program d companion) (some "other") a b).isNone do
      throw (IO.userError "opened a protected record")
  IO.println "partial layouts checked"
