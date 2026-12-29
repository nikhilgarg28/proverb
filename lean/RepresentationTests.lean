import Proverb.CoreSpec.Protection

open Proverb.CoreSpec Proverb.CoreSpec.Kernel
open Proverb.CoreSpec.Kernel.Protection

private def named (name : String) : Ty := .named name [] [] []
private def word : Ty := .int 32 false false
private def header : StructDecl :=
  { name := "Header", fixedLayout := true, plain := true,
    fields := [("kind", .int 8 false false), ("id", word)] }

private def barriers (base : Program) : Bool := Id.run do
  let inspect := fun d m => record {base with structs := [d]} m (named "Header")
  unless inspect header none == some [] do return false
  for d in [{header with plain := false}, {header with linear := true},
            {header with phantom := true}, {header with cAbi := true},
            {header with drop := some "empty"}, {header with fixedLayout := false},
            {header with sealed := some "vault"}] do
    if (inspect d none).isSome then return false
  unless inspect {header with sealed := some "vault"} (some "vault") == some [] do return false
  return true

private def nested (base : Program) : Bool := Id.run do
  let decl (name : String) (ty : Ty) : StructDecl :=
    {name, fixedLayout := true, plain := true, coerceField := some 0,
     fields := [("n", ty), ("h", .logical (.ty (eq (image base ty) (.var "n") (.var "n"))) .plain)],
     proofs := ["h"]}
  let inner := named "Inner"
  let outer := named "Outer"
  let P := {base with structs := [decl "Inner" word, decl "Outer" inner]}
  let K := logic P
  let some step := MatchParts.compare P none [] word outer | return false
  -- The outer condition must be quantified over the proof just
  -- checked, never over an arbitrary value of Inner.
  let some (some built,[first,.pi required _]) :=
    MatchParts.conditions K P none false MatchParts.takes step word outer (some (.var "x"))
    | return false
  return first == required && built.binders.length == 2

private def samples : Bool := Id.run do
  let mut seed := 187
  for n in [:1024] do
    let mut expected : List (Nat × Ty) := []
    let mut fields : List Field := []
    for i in [:n % 47] do
      seed := (seed * 1664525 + 1013904223) % 4294967296
      let kind := seed % 11
      let t : Ty := match kind with
        | 0 => .bool
        | 1 => .logical (.ty (c "Nat")) .plain
        | 2 => .ptr (named "OneThread")
        | 3 => .array (named "Ticket") (.lit 0)
        | 4 => named "Claim"
        | 5 => named "Grant"
        | 6 => named "Ref"
        | 7 => named "OneThread"
        | 8 => named "Atomic"
        | 9 => named "Pinned"
        | _ => .param "T"
      fields := fields ++ [(toString i,t)]
      if kind ≥ 2 then expected := expected ++ [(i,t)]
    unless select 0 fields == some expected do return false
    let bad := ("bad", CTy.externFn [] CTy.bool)
    let cut := n % (fields.length + 1)
    if (select 0 (fields.take cut ++ [bad] ++ fields.drop cut)).isSome then return false
  return true

def main : IO UInt32 := do
  let env ← Proverb.ProofKernel.initial
  let P : Program := {env}
  unless barriers P do IO.println "FAIL nominal barriers"; return 1
  unless nested P do IO.println "FAIL nested proof witnesses"; return 1
  unless samples do IO.println "FAIL ordered occurrences"; return 1
  IO.println "ok: nominal barriers, nested proof witnesses, 1024 plans and 1024 refusals"
  return 0
