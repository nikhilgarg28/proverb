/-
The chapter 13 checker over the proof kernel (`CoreSpec.Kernel`), on the
programs of `CoreSpec.KernelLitmus`, each against the rule it expects.

  lake exe test-core-spec-kernel [part of a program's name]
-/
import Proverb.CoreSpec.Syntax
import Proverb.CoreSpec.ByteOrder
import Proverb.CoreSpec.Context
import Proverb.CoreSpec.Rules
import Proverb.CoreSpec.Lemmas
import Proverb.CoreSpec.Examples
import Proverb.CoreSpec.Exec
import Proverb.CoreSpec.ExecExamples
import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.Prim
import Proverb.CoreSpec.Run
import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Layout
import Proverb.CoreSpec.IRRun
import Proverb.CoreSpec.Shares
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Lists
import Proverb.CoreSpec.Exact
import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.PrimRunLitmus
import Proverb.CoreSpec.GenericRunLitmus
import Proverb.CoreSpec.MemRunLitmus
import Proverb.CoreSpec.MemBlockLitmus
import Proverb.CoreSpec.CellLitmus
import Proverb.CoreSpec.StaticMutLitmus
import Proverb.CoreSpec.ReinterpretLitmus
import Proverb.CoreSpec.AtomicLitmus
import Proverb.CoreSpec.StaticLitmus
import Proverb.CoreSpec.ConstParamLitmus
import Proverb.CoreSpec.TraitValueLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Print
import Proverb.CoreSpec.TermStore
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

-- spec: core.check.trait
private def overlapHead (binder : String) (receiver argument : Ty) : Impl :=
  {trait := "Relation", witness := .var "w", typeParams := [{name := binder}], ty := receiver, args := [argument]}

-- Both declarations admit Relation<char, bool>, regardless of their order.
run_cmd do
  let P : Program := { env := ← Lean.getEnv }
  let (i, j) := (overlapHead "T'" (.param "T'") .bool, overlapHead "T" .char (.param "T"))
  unless i.overlaps P j && j.overlaps P i do throwError "one type has two implementations of Relation"

private def u32Snaps : TypeDecls :=
  { snaps := [{ name := "Row", isStruct := true, variants := [("mk", .ofList [("value", .scalar (intTy 32 false))])] },
      { name := "Slot", isStruct := false
        variants := [("Empty", .nil), ("Full", .ofList [("0", .scalar (intTy 32 false))])] }] }

-- A projection can recover its field shape from a fully applied element
-- read. An unapplied bound, unrelated function or missing field cannot.
private def indexedRow (name : String) (args : List KTm) : KTm :=
  let row := Shape.named "Row" .nil
  apps (c name [1]) ([.shapeTy row, .var "xs", .nat 0] ++ args)

private def fieldKnown (row : KTm) (field : String) : Bool :=
  match shapeOf u32Snaps [] [] (.field row field) with
  | .ok s => s == Shape.scalar (intTy 32 false)
  | .error _ => false

#guard fieldKnown (indexedRow "List.get" [.var "h"]) "value"
#guard !fieldKnown (indexedRow "List.get" []) "value"
#guard !fieldKnown (indexedRow "List.get" [.var "h"]) "missing"
#guard !fieldKnown (indexedRow "List.modify" [.var "h"]) "value"

-- The source projection used by the shared model cannot stand in for
-- Core's proof-bearing read of an element of a u32[4].
run_cmd do
  let K := logic (Integers.withIntegers {env := ← Lean.getEnv})
  let source := K.part (.var "xs") (.elem (.nat 0))
  let core := K.elem (.array (.int 32 false false) (.lit 4)) (.var "xs") (.nat 0) (.var "h")
  unless source == .unrepresented "an element of a sequence, read by elem" &&
      source != core && core.anyVar (· == "h") do
    throwError "expected an unrepresented source projection and a proof-bearing Core read"

-- Float bit conversion has no proof parameter and never changes width.
private def bitsOK (a b : Ty) : Bool :=
  intrinsicOk .floatBits (primSig .floatBits [a] b)

#guard [32, 64].all fun w =>
  bitsOK (.float w) (.int w false false) && bitsOK (.int w false false) (.float w)
#guard !bitsOK (.float 32) (.int 64 false false)
#guard !bitsOK (.int 32 true false) (.float 32)
#guard !bitsOK (.float 64) (.int 64 false true)
#guard !bitsOK (.float 16) (.int 16 false false)
#guard !bitsOK (.float 32) (.float 32)

-- A write through a payload (`core.check.call.part`): a case on the value
-- whose arm for the variant written rebuilds it from the written payload,
-- every other arm rebuilding its variant unchanged; a field of a value
-- with that field replaced is the new value.
private def payloadShape : Shape := .named "Slot" .nil

#guard withPayload u32Snaps 1 payloadShape (.var "p") "Full" (fun x => .setField x "0" (.var "n")) ==
  .cases payloadShape (.var "p") (.lam (.shapeTy payloadShape) (.shapeTy payloadShape)) 1 (.ofList
    [.variant payloadShape "Empty" (.ofList []),
     .lam (.shapeTy (.scalar (intTy 32 false))) (.variant payloadShape "Full" (.ofList [.var "n"]))])
#guard withPayload u32Snaps 1 payloadShape (.var "p") "Empty" id ==
  .cases payloadShape (.var "p") (.lam (.shapeTy payloadShape) (.shapeTy payloadShape)) 1 (.ofList
    [.variant payloadShape "Empty" (.ofList []),
     .lam (.shapeTy (.scalar (intTy 32 false))) (.variant payloadShape "Full" (.ofList [.bound 0]))])
#guard partOf {} (.setField (.var "r") "0" (.var "n")) (.field "0") == .var "n"
#guard partOf {} (.setField (.var "r") "1" (.var "n")) (.field "0") == .field (.var "r") "0"

-- Mirror the Rust admission test against Lean's native kernel. Packing
-- succeeds only when the record lives above the payload universe.
private def semanticRecordChecks (env : Lean.Environment) : Bool := Id.run do
  let record := Proverb.ProofKernel.Term.constant "Record" []
  let decl : Proverb.ProofKernel.Inductive := {
    name := "Record", params := 0, type := .sort 2
    ctors := [⟨"Record.mk", .pi (.sort 1) (.pi (.bound 0) record)⟩] }
  let pack := fun ty x => Proverb.ProofKernel.Term.app (.app (.constant "Record.mk" []) ty) x
  let value := pack (.constant "Nat" []) (.constant "Nat.zero" [])
  let ok := fun d term => (Proverb.ProofKernel.check env {
    inductives := [d], term, type := record }).isOk
  let ext := fun us => (Proverb.ProofKernel.check env {
    term := .constant "funext" us, type := Proverb.ProofKernel.mapExtType 2 }).isOk
  -- A large carrier is an index only. The claim stays small and changing
  -- the issuer still changes its type (Rust proof_kernel::inductive).
  let claim : Proverb.ProofKernel.Inductive := {
    name := "Claim", params := 2, type := .pi (.sort 2) (.pi (.sort 1) (.sort 1))
    ctors := [⟨"Claim.mk", .pi (.sort 2) (.pi (.sort 1)
      (.app (.app (.constant "Claim" []) (.bound 1)) (.bound 0)))⟩] }
  let indexed := fun name issuer =>
    Proverb.ProofKernel.Term.app (.app (.constant name []) (.sort 1)) (.constant issuer [])
  let checks := fun term type => (Proverb.ProofKernel.check env {
    inductives := [claim], term, type }).isOk
  unless checks (indexed "Claim" "Nat") (.sort 1) &&
      checks (indexed "Claim.mk" "Nat") (indexed "Claim" "Nat") &&
      !checks (indexed "Claim.mk" "Nat") (indexed "Claim" "Bool") &&
      !checks (.sort 1) (.sort 1) do return false
  return ext [1, 2] && !ext [1, 1] && !ext [] && ok decl value && !ok decl (pack record value) &&
    !ok { decl with type := .sort 1 } value &&
    !ok { decl with ctors := [⟨"Record.mk", .pi (.sort 2) record⟩] } value

-- The run-time shape is all that Core asks of a memory operation: its
-- contract is its declaration's. A claim passed to an offset or a borrow
-- has no run-time part, whatever its type is called.
private def memShapeChecks : Bool := Id.run do
  let claim := MemRunLitmus.permission
  let phantom : Ty → Bool := (· == claim)
  for op in [MemOp.via, MemOp.viaMut, MemOp.offset] do
    let sig := MemRunLitmus.memSig op
    let some mode := (sig.params[1]?).map (·.2.1) | return false
    let byValue := { sig with params := sig.params.map fun (x, m, t) =>
      if t == claim then (x, .val, t) else (x, m, t) }
    let wrongWay := { sig with params := sig.params.map fun (x, m, t) =>
      if t == claim then (x, if mode == .shr then .mut else .shr, t) else (x, m, t) }
    unless memOpOk op sig phantom && !memOpOk op sig (fun _ => false) &&
        !memOpOk op byValue phantom && !memOpOk op wrongWay phantom do
      return false
  if memOpOk .freshEmpty (MemRunLitmus.memSig .freshEmpty) phantom then return false
  let read := MemRunLitmus.memSig .transmute
  let slice := {read with
    typeParams := [{name := "U"}]
    params := [("x", .shr, .slice (.int 8 false false))]}
  if !memOpOk .transmute slice phantom ||
      memOpOk .transmute {slice with params := [("x", .shr, .slice (.int 16 false false))]} phantom ||
      !memOpOk .transmute read phantom ||
      memOpOk .transmute {read with ret := .owned (.param "T")} phantom ||
      !memOpOk .transmute {read with params := [("x", .val, .param "T")]} phantom ||
      memOpOk .transmute {read with params := [("x", .mut, .param "T")]} phantom then return false
  return memOpOk .ptrCast (MemRunLitmus.memSig .ptrCast) phantom

-- Run raw memory operations independently of the contracts. Check byte
-- scaling, erasure of the permission, and rejection past the last slot.
open MemRunLitmus (alloc let_ op p_ un freeP) in
private def offsetRun (base : Program) (i : Int) : Program :=
  let E := MemRunLitmus.u32
  let g := MemRunLitmus.permission
  let T := GenericRunLitmus.T
  let advance : Sig := { typeParams := [{name := "T"}], params := [("p", .val, .ptr T)],
                         ret := .owned (.ptr T) }
  let step : S :=
    let_ "g" g (.struct g [] []) <|
    let_ "q" (.ptr T) (GenericRunLitmus.call "offset" [T] [p_ "p", .shr (loc "g"), .val (un i)]) <|
    let_ "bytes" (.ptr MemRunLitmus.u8) (GenericRunLitmus.call "cast" [T, MemRunLitmus.u8] [p_ "q"]) <|
    let_ "back" (.ptr T) (GenericRunLitmus.call "cast" [MemRunLitmus.u8, T] [p_ "bytes"]) <|
    .ret (.copy (loc "back")) []
  let body : S :=
    alloc "p" E 4 8 <|
    let_ "q" (.ptr E) (GenericRunLitmus.call "advance" [E] [p_ "p"]) <|
    if i == 2 then freeP "p" <| .ret (GenericRunLitmus.int 0 32 false) [] else
    op "s" "store" E [p_ "p", .val (GenericRunLitmus.int 3 32 false)] <|
    op "t" "store" E [p_ "q", .val (GenericRunLitmus.int 9 32 false)] <|
    let_ "x" E (GenericRunLitmus.call "load" [E] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "x")) []
  let P := MemRunLitmus.program base E E body
  { P with
    fns := ("cast", MemRunLitmus.memSig .ptrCast) :: ("advance", advance) :: ("offset", MemRunLitmus.memSig .offset) :: P.fns
    bodies := ("advance", step) :: P.bodies }

-- Erased calls do not acquire a shared ABI when one argument is
-- generic. Both a statically sized result and a dynamic destination
-- must disappear, as for a proof step in std::vec::pack_run.
open MemRunLitmus (let_) in
private def erasedCalls (base : Program) : Program :=
  let t := GenericRunLitmus.T
  let u := GenericRunLitmus.u32
  let call := GenericRunLitmus.call
  let proofStep : Sig := { typeParams := [{ name := "T" }], ret := .owned t, erased := true }
  let unitStep : Sig := { proofStep with ret := .owned (.tuple []) }
  let relay : Sig := { typeParams := [{ name := "T" }], ret := .owned u }
  let body : S :=
    let_ "unit" (.tuple []) (call "unit_step" [t] []) <|
    let_ "gone" t (call "proof_step" [t] []) <|
    .ret (GenericRunLitmus.int 42 32 false) []
  let start : S :=
    let_ "result" u (call "relay" [.tuple []] []) <|
    .ret (.move (loc "result")) []
  { base with
    fns := [("main", { ret := .owned u }), ("relay", relay),
            ("proof_step", proofStep), ("unit_step", unitStep)] ++ base.fns
    bodies := [("main", start), ("relay", body)] }

-- The tag is the value stored through the recovered pointer and then
-- read through the original pointer. Neither address nor allocation
-- number is compared across the two machines.
open MemRunLitmus (alloc let_ op p_ un freeP) in
private def taggedRun (base : Program) (mask digit : Nat) : Program :=
  let E := MemRunLitmus.usize
  let T := GenericRunLitmus.T
  let option (t : Ty) : Ty := .named "foundation::option::Option" [.ptr t] [] []
  let O : EnumDecl := {
    name := "foundation::option::Option", typeParams := [{ name := "T" }],
    variants := [("Some", [T]), ("None", [])], plain := true }
  let W : StructDecl := {
    name := "foundation::mem::Tagged",
    typeParams := [{ name := "T" }, { name := "M", const := true }],
    fields := [("word", option T)], plain := true }
  let args : List Ty := [E, .const (.lit mask)]
  let word : Ty := .named W.name args [] []
  let body : S :=
    alloc "p" E 8 8 <|
    let_ "o" (option E) (.variant (option E) "Some" [.copy (loc "p")] []) <|
    let_ "word" word (GenericRunLitmus.call "mark" args [p_ "o", .val (un digit)]) <|
    let_ "bits" E (GenericRunLitmus.call "bits" args [p_ "word", .val (un mask)]) <|
    let_ "back" (option E) (GenericRunLitmus.call "clear" args [p_ "word", .val (un mask)]) <|
    .case (.move (loc "back")) "h" [
      ("Some", some ["q"],
        op "w" "store" E [p_ "q", p_ "bits"] <|
        let_ "x" E (GenericRunLitmus.call "load" [E] [p_ "p"]) <|
        freeP "p" <| .ret (.copy (loc "x")) []),
      ("None", some [], freeP "p" <| .ret (un 0) [])]
  let P := MemRunLitmus.program base E E body
  { P with
    enums := O :: P.enums, structs := W :: P.structs
    fns := [("mark", MemRunLitmus.memSig .tagSet), ("bits", MemRunLitmus.memSig .tagBits),
      ("clear", MemRunLitmus.memSig .tagClear)] ++ P.fns }

-- One word, once stored as a number and once as a pointer. Compare
-- addresses inside each run, whose allocation bases need not agree.
open MemRunLitmus (alloc let_ p_ un freeP) in
private def commonRun (base : Program) (pointer : Bool) : Program :=
  let E := MemRunLitmus.usize
  let W : EnumDecl := {
    name := "Word", union := true, plain := true, fixedLayout := true, typeParams := [],
    variants := [("Num", [E]), ("Obj", [.ptr E])] }
  let word : Ty := .named W.name [] [] []
  let source := if pointer then "Obj" else "Num"
  let field := if pointer then "p" else "n"
  let body : S :=
    alloc "p" E 8 8 <|
    let_ "n" E (GenericRunLitmus.call "address" [E] [p_ "p"]) <|
    let_ "w" word (.variant word source [.copy (loc field)] []) <|
    let_ "r" E (GenericRunLitmus.call "readWord" [word, E] [.shr (loc "w"), .val (un 0)]) <|
    let_ "delta" E (GenericRunLitmus.call "subSize" [] [p_ "r", p_ "n"]) <|
    freeP "p" <| .ret (.copy (loc "delta")) []
  let P := MemRunLitmus.program base E E body
  { P with
    enums := W :: P.enums
    fns := [("readWord", MemRunLitmus.memSig .common), ("address", MemRunLitmus.memSig .ptrAddress),
      ("subSize", MemRunLitmus.sizeOp .sub)] ++ P.fns }

-- Distinct synthetic regions can erase to the same pointer. The shared
-- address permits empty transfers but never a single byte of storage.
private def emptyTransfer (word bytes : Nat) : IRRun.M Unit := do
  let ir : Erase.IProgram := {word, statics := [], structs := [], enums := [], functions := []}
  let ptr : IRRun.M Run.Loc := do
    let img ← IRRun.value ir ⟨#[], #[]⟩ (.ptr (.int 8 false)) .emptyPtr
    IRRun.asLoc (← IRRun.scalarOf img)
  let a ← ptr
  let b ← ptr
  unless a.block == b.block && a.off == 0 && b.off == 0 do
    IRRun.stuck "inconsistent synthetic pointer"
  IRRun.writeImage a (← IRRun.readImage b bytes)

-- The tags of `= -1` and `= 5`, stored as the declared integer and read
-- back as the variants they stand for.
private def negativeTag (word bits : Nat) (signed : Bool) : Bool :=
  let ir : Erase.IProgram := {
    word, statics := [], structs := [], functions := []
    enums := [("Sign", [("Neg", []), ("Five", [])])]
    tags := [("Sign", .int bits signed)], tagValues := [("Sign", [2 ^ bits - 1, 5])] }
  [0, 1].all fun v =>
    let back : IRRun.M Nat := do IRRun.variantOf ir (.enum "Sign") (← IRRun.enumImage ir "Sign" v [])
    match back {fuel := 100} with
    | .ok (w, _) => w == v
    | _ => false

-- Rounding is internal to System. The client gets exactly nine bytes
-- and authority to return one live allocation at its base.
private def systemCycle (word trial : Nat) : IRRun.M Unit := do
  let ir : Erase.IProgram := {word, statics := [], structs := [], enums := [], functions := []}
  let request (n : Nat) : IRRun.M Run.Loc := do
    let op := Erase.IValue.tryAlloc (.integer word false n) (.integer word false 64)
    let img ← IRRun.value ir ⟨#[], #[]⟩ (.ptr (.int 8 false)) op
    IRRun.asLoc (← IRRun.scalarOf img)
  let absent ← request (2 ^ word - 1)
  unless ← IRRun.isNull absent do IRRun.stuck "expected null"
  let p ← request 9
  let _ ← IRRun.readImage p 9
  match trial with
  | 0 => IRRun.systemFree p
  | 1 => discard (IRRun.readImage p 10)
  | 2 => IRRun.systemFree (IRRun.offsetBy p 1)
  | 3 => IRRun.systemFree absent
  | _ => IRRun.systemFree p *> IRRun.systemFree p

private def systemChecks (word : Nat) : Bool :=
  let mem : IRRun.Mem := {fuel := 100}
  (systemCycle word 0 mem matches .ok _) &&
  (systemCycle word 1 mem matches .error (.stuck "a read outside its block")) &&
  [2, 3, 4].all fun i =>
    systemCycle word i mem matches .error (.stuck "free without a live System allocation")

-- Exercise the source machine as well as its erased IR. Allocation
-- failure has no payload and a successful return retires exactly once.
private def sourceSystem (P : Program) (trial : Nat) : Run.M Unit := do
  let word : Int → Run.M Run.Binding := fun n => do
    let l ← Run.alloc [.int n]
    pure (Run.Binding.at l (.int P.usize false true) none)
  let align ← word 64
  let .ret [.tag 1, .empty] ← Run.memOp P .reserveSystem [] [← word (2 ^ P.usize - 1), align]
    | Run.stuck "missing allocation failure"
  let .ret [.tag 0, .ptr b 0] ← Run.memOp P .reserveSystem [] [← word 9, align]
    | Run.stuck "missing System pointer"
  let _ ← Run.machineRange P MemRunLitmus.u8 ⟨b, 0⟩ (if trial == 1 then 10 else 9)
  let ptr := Run.Binding.at (← Run.alloc [.ptr b (if trial == 2 then 1 else 0)]) (.ptr MemRunLitmus.u8) none
  discard (Run.memOp P .returnSystem [] [ptr])
  if trial == 3 then discard (Run.memOp P .returnSystem [] [ptr])

private def sourceSystemChecks (P : Program) : Bool :=
  (sourceSystem P 0 {fuel := 100} matches .ok _) &&
  (sourceSystem P 1 {fuel := 100} matches .error (.stuck "a memory operation outside its block")) &&
  (sourceSystem P 2 {fuel := 100} matches .error (.stuck "free of a pointer the allocator did not give")) &&
  (sourceSystem P 3 {fuel := 100} matches .error (.stuck "free of a retired block"))

/-- Decode deliberately nonzero padding and a sparse tag in either
byte order. An invalid scalar or tag must stop the reference run. -/
private def representationChecks (P : Program) (big : Bool) : Bool := Id.run do
  let byte := MemRunLitmus.u8
  let word := MemRunLitmus.u32
  let packet : Ty := .named "Packet" [] [] []
  let tag : EnumDecl :=
    { name := "Packet", tag := some byte, tagValues := [17, 253],
      variants := [("Empty", []), ("Pair", [.bool, word])] }
  let P := { P with enums := tag :: P.enums, bigEndian := big }
  let bytes (n : Nat) : Ty := .array byte (.lit n)
  let data := [1, 2, 3, 4].map Run.Cell.int
  let expected : Int := if big then 0x01020304 else 0x04030201
  let .ok [.int n] := Run.transmute P (bytes 4) word data | return false
  if n != expected then return false
  let .ok [.int 1, .int 2, .int 3, .int 4] := Run.transmute P word (bytes 4) [.int n] | return false
  let frame (t v : Int) : List Run.Cell :=
    [t, 255, 255, 255, v, 255, 255, 255].map Run.Cell.int ++ data
  let .ok [.tag 1, .bool true, .int payload] := Run.transmute P (bytes 12) packet (frame 253 1)
    | return false
  if payload != expected then return false
  unless Run.transmute P (bytes 12) packet (frame 17 2) matches .ok (.tag 0 :: _) do return false
  for (t, v) in [(1, 1), (253, 2)] do
    unless (Run.transmute P (bytes 12) packet (frame t v) matches .error _) do return false
  for bits in [0, 0x80000000, 0x7f800000, 0xff800000, 0x7fc01234, 0x7f801234] do
    let .ok f := Run.transmute P word (.float 32) [.int bits] | return false
    let .ok [.int out] := Run.transmute P (.float 32) word f | return false
    if out != bits then return false
  return (Run.transmute P byte word [.int 0] matches .error _) &&
    (Run.transmute P word .char [.int 0xd800] matches .error _) &&
    (Run.transmute P word .char [.int 0x110000] matches .error _) &&
    (Run.transmute P (bytes 0) (.tuple []) [] matches .ok [])

private def syntheticRange (P : Program) (n : Nat) : Run.M Unit := do
  let .ret [.ptr a 0] ← Run.memOp P .freshEmpty [] [] | Run.stuck "missing synthetic pointer"
  let .ret [.ptr b 0] ← Run.memOp P .freshEmpty [] [] | Run.stuck "missing synthetic pointer"
  if a == b then Run.stuck "reused synthetic identity"
  let _ ← Run.machineRange P MemRunLitmus.u32 ⟨a, 0⟩ 0
  if n == 2 then
    discard (Run.environment "free" [[.ptr a 0]])
  let _ ← Run.machineRange P MemRunLitmus.u8 ⟨b, 0⟩ n

private def emptyChecks (word : Nat) : Bool :=
  let mem : IRRun.Mem := {fuel := 100}
  (emptyTransfer word 0 mem matches .ok _) &&
  (emptyTransfer word 1 mem matches .error (.stuck "a read outside its block"))

-- A wrapper requires its source's item snapshot to be the parameter's
-- snapshot, then exposes that same snapshot as its associated output.
private def wrapperChecks (env : Lean.Environment) : Bool :=
  let field := "$assoc_snapshot:Item"
  let snap (t : KTm) : Ty := .logical (.ty t) .plain
  let bound (t : KTm) : Kernel.Bound :=
    { trait := "Source", bindings := [(field, snap t)] }
  let source (t : KTm) : Impl := {
    name := "source", ty := .bool, trait := "Source", witness := .var "source"
    assocTys := [(field, snap t)] }
  let wrap (a i : Ty) : Ty := .named "Wrap" [a, i] [] []
  let wrapper : Impl := {
    name := "wrapper"
    typeParams := [{ name := "A" }, { name := "I", bounds := [bound (.var "A")] }]
    ty := wrap (.param "A") (.param "I"), trait := "Source", witness := .var "wrapper"
    assocTys := [(field, snap (.var "A"))] }
  let u32 : Ty := .int 32 false false
  let test (inner outer : KTm) :=
    checkEvidence { env, impls := [source inner, wrapper] }
      (.impl "wrapper" [u32, .bool] [] [.impl "source" [] [] []]) (wrap u32 .bool) (bound outer)
  let s := intTy 32 false
  test s s && !test (c "Nat") s && !test s (c "Nat")

-- The same type name must not select two entries in D, including
-- an enum through one lookup and a union through another.
private def dataNamesOk (base : Program) : Bool :=
  let kinds : List (String → Program → Program) := [
    fun n p => { p with structs := {name := n, fields := [], plain := true} :: p.structs },
    fun n p => { p with enums := {name := n, variants := [("Some", [.bool])]} :: p.enums },
    fun n p => { p with enums := {name := n, variants := [("Other", [.char])], union := true} :: p.enums }]
  kinds.all fun first => kinds.all fun second =>
    let p := first "Item" base
    ((second "OtherModule::Item" p).check matches .ok _) &&
    match (second "Item" p).check with
    | .error e => e.rule == "core.syntax.decls" && e.decl == "Item" &&
        e.detail == "duplicate type declaration"
    | .ok _ => false

/-- Whether `P` is refused, however it is compiled, since it has a run-time
type that is declared with a number that is no alignment. -/
def misaligned (P : Program) : Bool :=
  [Erase.Specialization.alwaysSpecialize, .alwaysShare].all fun policy =>
    match Erase.link P policy with
    | .ok _ => false
    | .error e => e.message.endsWith "is not a power of two of at most 2^28"

-- Each endpoint has its own kernel-checked bounds proof. Only the relation
-- between the two intervals distinguishes the overlap case.
private def splitRange (lo hi : Nat) : Place KTm KTy :=
  .range (loc "a") (ixc lo) (ixc hi)
    (apps (c "And.intro") [natLe (.nat lo) (.nat hi), natLe (.nat hi) (.nat 4),
      embed (numeralLe lo hi), embed (numeralLe hi 4)])

section
open Proverb.CoreSpec.ListLemmas
private def four : PList Nat := .Cons 1 (.Cons 2 (.Cons 3 (.Cons 4 .Nil)))
example : splice four 1 3 (.Cons 7 (.Cons 8 .Nil)) =
    .Cons 1 (.Cons 7 (.Cons 8 (.Cons 4 .Nil))) := rfl
example : splice four 2 2 (.Cons 7 .Nil) = four := rfl
example : splice four 1 2 (.Cons 7 (.Cons 8 .Nil)) =
    .Cons 1 (.Cons 7 (.Cons 3 (.Cons 4 .Nil))) := rfl
example : splice (splice four 0 2 (.Cons 9 (.Cons 8 .Nil))) 2 4 (.Cons 7 (.Cons 6 .Nil)) =
    .Cons 9 (.Cons 8 (.Cons 7 (.Cons 6 .Nil))) := rfl
end

/-- Exercise the parts table separately from the runtime and check
that ordinary snapshots never inherit the bound of a real loan. -/
private def partsChecks (base : Program) : Bool := Id.run do
  let word : Ty := .int 32 false false
  let W : Ty := .named "Metres" [] [] []
  let decl : StructDecl := { name := "Metres", plain := true, fields := [("n", word)], coerceField := some 0 }
  let P := {base with structs := [decl]}
  let sealedP := {P with structs := [{decl with sealed := some "inside"}]}
  unless MatchParts.compare P none [] word W matches some (.field false .same) do return false
  if (MatchParts.compare sealedP none [] word W).isSome then return false
  let row : Ty := .array W (.lit 3)
  let grid : Ty := .slice row
  let flat : Ty := .slice word
  unless MatchParts.compare P none [] grid flat matches some (.group true (.lit 3) (.field true .same)) do
    return false
  if (MatchParts.compare P none [] (.array row (.lit 2)) (.array word (.lit 5))).isSome then return false
  let K := logic P
  let x : KTm := .var "x"
  let σ : Inst KTm KTy := {types := [("A", .slice (.array word (.lit 3))), ("B", flat)]}
  let p := MatchParts.relation P MatchParts.takes (.slice (.array word (.lit 3))) flat [x]
  -- The two exact types and the snapshot must occupy the same slots
  -- as in a written call, even when the source is a slice.
  let some (_, args) := MatchParts.call p [] | return false
  unless args.length == 17 && args[16]? == some x &&
      args[4]? == some (exactTerm P (.slice (.array word (.lit 3)))) &&
      args[12]? == some (exactTerm P flat) do return false
  let check := fun loan => K.partsEntry loan none [] σ (.ty p)
  unless check true == .ty (c "True") && check false != .ty (c "True") && check false != .ty p do return false
  let q := MatchParts.relation P MatchParts.takes word W [.bound 0]
  let σ : Inst KTm KTy := {types := [("B", W), ("C", .bool), ("A", word)]}
  let dom := image P word
  return K.partsEntry false none [] σ (.ty (.pi dom q)) == .ty (.pi dom (c "True"))

-- Logical equality collapses NaNs but retains signed zero and the
-- distinction between NaN and infinity. The snapshot keeps every bit.
private def floatChecks (P : Program) (width inf : Nat) : Bool := Id.run do
  let snap (bits : Nat) := intConst bits width false
  let model (bits : Nat) := KTm.app (modelFn P (.float width)) (snap bits)
  let sign := 2 ^ (width - 1)
  let nan := inf + 1
  let other := sign + inf + 17
  let agrees (a b : KTm) := (sameIn P [] a b).isOk
  let .ok (ty, _) := typeOfIn P [] (model nan) | return false
  return agrees ty (intTy width false) && agrees (model nan) (model other) &&
    !agrees (snap nan) (snap other) && !agrees (model 0) (model sign) &&
    !agrees (model inf) (model nan) && agrees (model inf) (snap inf) &&
    agrees (model (inf + sign)) (snap (inf + sign))

-- Testing only String literals cannot exercise failure of the invariant.
-- Type-check the proof carried by a text snapshot on raw byte lists.
private def textChecks (base : Program) : Bool :=
  let byte := intTy 8 false
  let accepts := fun (bytes : List Nat) =>
    let xs := bytes.foldr (fun b rest =>
      apps (c "List.Cons" [1]) [byte, intConst (Int.ofNat b) 8 false, rest]) (KTm.app (c "List.Nil" [1]) byte)
    (check base [] (refl (c "Nat") (.nat 0)) (.ty (textValid xs))).isOk
  let good := [[], [65], [0xc2, 0x80], [0xe0, 0xa0, 0x80], [0xf4, 0x8f, 0xbf, 0xbf]]
  let bad := [[0xc0, 0x80], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80], [0xe0, 0xaf], [0x80]]
  good.all accepts && !bad.any accepts

-- Evaluate the comparisons in a concrete common_at goal directly.
-- The oracle below checks each byte independently. It never needs a
-- billion-element test value.
private def offsetValue : KTm → Nat
  | .nat n => n
  | .app (.app (.const "Nat.mod" _) a) b => offsetValue a % offsetValue b
  | .app (.app (.const "Nat.sub" _) a) b => offsetValue a - offsetValue b
  | _ => 0

private def rangeHolds : KTm → Bool
  | .app (.app (.app (.const "Eq" _) _) a) b => offsetValue a == offsetValue b
  | .app (.app (.const "Nat.le" _) a) b => offsetValue a <= offsetValue b
  | .app (.app (.const "And" _) a) b => rangeHolds a && rangeHolds b
  | .app (.app (.const "Or" _) a) b => rangeHolds a || rangeHolds b
  | _ => false

private def commonSparse : Bool := Id.run do
  let count := 1_000_000_000
  let size := count * 8
  let slot : Common.Ranges := { data := [(0,1), (4,8)] }
  let repeated := slot.repeatSparse 8 size
  let withEnds := ((Common.Ranges.full 2).add repeated 2).add (.full 2) (size+2)
  let joined := withEnds.meet (.full (size+4)) 8
  for n in [1:12] do
    for base in [0, 1234567, size - 32] do
      for i in [0:40] do
        let o := i + base
        let expected := (List.range n).all fun j =>
          let k := o+j
          k < 2 || (if k >= size+2 then k < size+4 else (k-2)%8 == 0 || (k-2)%8 >= 4)
        if ((joined.readable n false (.nat o)).any rangeHolds) != expected then return false
  let word : Common.Ranges := { words := [0] }
  let addresses := (word.repeatSparse 8 size).meet (.full size) 8
  for o in [0, 1, 7, 8, size-9, size-8, size-7, size] do
    if (addresses.readable 8 false (.nat o)).any rangeHolds then return false
    if (addresses.readable 8 true (.nat o)).any rangeHolds != (o % 8 == 0 && o < size) then return false
  return true

private def structuralClassDepth (P : Program) : Bool :=
  let P := {P with scope := [{name := "T", maybeLinear := true}]}
  let nest := fun (t : Ty) => (List.range 100).foldl (fun u _ => .tuple [.bool, .array u (.lit 1)]) t
  [(.bool, true), (.param "T", false)].all fun (leaf, expected) =>
    let t := nest leaf
    isCopy P t == expected && isPlain P t == expected && isDiscardF P 64 t == expected
/-- Three paths to Shared. Its duplicate queue entries must not hide Base. -/
private def sharedSupertraits (env : Lean.Environment) : Bool :=
  let decl (name : String) (parents : List String) : TraitDecl :=
    {name, interface := .lam (.sort 1) boolTy, supers := parents.map fun p => {trait := p}}
  let P : Program := {env, traits := [decl "Root" ["Left", "Middle", "Right"],
    decl "Left" ["Shared"], decl "Middle" ["Shared"], decl "Right" ["Shared"],
    decl "Shared" ["Parent"], decl "Parent" ["Base"], decl "Base" []]}
  let root : Kernel.Bound := {trait := "Root"}
  let path := fun name => P.pathTo (.param "T") [root] (·.trait == name)
  P.check.isOk &&
    (P.closureAt (.param "T") root).map (·.trait) == ["Root", "Left", "Middle", "Right", "Shared", "Parent", "Base"] &&
    path "Base" == some (0, [0, 0, 0, 0]) && (path "Missing").isNone

-- Acyclicity of actual witnesses is separate from the search rank.
-- Neither the inner premise nor the second declaration can be skipped.
run_cmd do
  let named := fun m => Ev.impl m [] [] []
  let i : Impl :=
    {name := "i", trait := "X", ty := .bool, witness := star,
     supers := [.impl "via" [] [] [named "j"]]}
  let j : Impl := {name := "j", trait := "Y", ty := .bool, witness := star}
  let P : Program := {env := ← Lean.getEnv, impls := [i,j]}
  unless P.foundedOk.isOk do throwError "an independent premise was refused"
  let Q := {P with impls := [i, {j with argumentEvidence := [named "i"]}]}
  unless (Q.foundedOk matches .error {rule := "core.check.trait.acyclic", ..}) do
    throwError "a transitive witness cycle escaped the check"

-- RFC 0089 G6: the two open dictionaries are distinct. Both routes
-- close to the same witness, including the nested premise of the blanket.
run_cmd do
  let u : Ty := .param "U"
  let q : TyParam := {name := "U", bounds := ["A", "B"]}
  let a : Impl := {name := "a", trait := "A", ty := .bool, witness := star}
  let b : Impl :=
    {name := "via", trait := "B", ty := .param "T", typeParams := [{name := "T", bounds := ["A"]}],
     witness := star, assocTys := [("Out", .char)]}
  let P : Program := {env := ← Lean.getEnv, scope := [q], impls := [a,b]}
  let direct := Ev.bound u 1 []
  let via := Ev.impl "via" [u] [] [.bound u 0 []]
  let out := fun e => CTy.assoc "B" "Out" [u] [] [e]
  unless provesBound P direct u "B" && provesBound P via u "B" &&
      normTy P (out direct) == out direct && normTy P (out via) == .char do
    throwError "a bound cannot reveal the blanket output"
  let ea := Ev.impl "a" [] [] []
  let eb := Ev.impl "via" [.bool] [] [ea]
  let close := P.substEv [("U", .bool)] [] [("U", [ea,eb])] [q]
  unless close direct == some eb && close via == some eb do
    throwError "evidence disagrees after substitution"

/-- Generate a chain of distinct traits with independently varying
argument widths. Close its last edge back to a random earlier declaration
in the mutant. Reversing declaration order must not affect the answer. -/
private def randomBlanket (base : Program) (seed : Nat) (mutant : Bool) : Program := Id.run do
  let next := fun n : Nat => (1664525 * n + 1013904223) % 4294967296
  let n := 2 + next seed % 7
  let name := fun i : Nat => s!"Link{i}"
  let mut traits := []
  let mut impls := []
  let mut rng := next (next seed)
  for i in [:n] do
    let tr : TraitDecl := {name := name i, params := ["X"], interface := flagTrait.interface}
    traits := tr :: traits
    let dst := if i + 1 < n then i + 1 else rng % (n - 1)
    rng := next rng
    let arg := (List.range (rng % 5)).foldl (fun t _ => CTy.ptr t) (.param "X" : Ty)
    let bounds : List Kernel.Bound :=
      if i + 1 < n || mutant then [{trait := name dst, args := [arg]}] else []
    let imp : Impl :=
      {name := s!"link{i}", trait := name i, ty := .param "T", args := [.param "X"],
       typeParams := [{name := "T", bounds}, {name := "X"}], witness := star}
    impls := imp :: impls
  return {base with traits := traits ++ base.traits, impls := (if seed % 2 == 0 then impls else impls.reverse) ++ base.impls}

/-- Run in the focused test as well as in the normal suite. The filtered
runner otherwise prints its verdicts without checking them. -/
private def checkBlankets (base : Program) : IO Bool := do
  let mut good := true
  for seed in [:32] do
    for mutant in [false, true] do
      let got := match (randomBlanket base seed mutant).check with
        | .ok _ => "ok"
        | .error e => e.rule
      if got != (if mutant then "core.check.impl.founded" else "ok") then
        good := false
        IO.println s!"FAIL blanket seed {seed}, mutant {mutant}: {got}"
  IO.println s!"blanket 0244, 32 generated chains and 32 cycles: {if good then "ok" else "FAIL"}"
  return good

/-- With an argument, only the programs whose name contains it, each with
what the checker says about it. -/
def main (args : List String) : IO UInt32 := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  if args.isEmpty || args.head? == some "blanket 0244" then
    unless ← checkBlankets base do return 1
  if let some text := args.head? then
    for (name, P) in KernelLitmus.programs base do
      if (name.splitOn text).length > 1 then
        IO.println (match P.check with
          | .ok _ => s!"{name}: ok"
          | .error e => s!"{name}: {e}")
    return 0
  let P := withDecls base
  -- for functions checked on their own, without `Program.check`
  let snapped := P.withSnapshots
  let mut bad := 0
  -- values.drop.union. Selecting the empty arm by value consumes a
  -- Slot<T> even at T: ?Discard. Change only the evidence in the control.
  let linear : Kernel.TyParam := { name := "T", maybeLinear := true }
  let decl := { slotDecl true with typeParams := [linear] }
  for want in ["Empty", "Full"] do
    let sig : Sig := { typeParams := [linear], params := [("s", .val, slot (.param "T"))]
                       needs := [{ name := "h", ty := slotIs (.var "T") (v "s") want }]
                       ret := .owned (.tuple []) }
    let body : S := .selectVal (.move (loc "s")) "Empty" (v "h") "g" [] (.ret (.const .unit) [])
    let t : TraitCase :=
      { name := want, enums := [decl], fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)]
        sig, body, expect := if want == "Empty" then "ok" else "core.check.select" }
    let got := match (traitProgram P t).check with
      | .ok _ => "ok"
      | .error e => e.rule
    if got != t.expect then
      IO.println s!"FAIL empty slot with evidence for {want}: {got}"
      bad := bad + 1
  -- partial.drop: open the owned record, select the proved field and
  -- consume its payload. The same evidence cannot select the other arm.
  let elem : Ty := slot (.param "T")
  let holder : Kernel.StructDecl :=
    { name := "Holder", typeParams := [{ name := "T" }], fields := [("s", elem)], plain := true }
  for full in [false, true] do
    for correct in [true, false] do
      let variant := if full then "Full" else "Empty"
      let fact := if full == correct then "Full" else "Empty"
      let sig : Sig := { typeParams := [{ name := "T" }]
                         params := [("r", .val, .named "Holder" [.param "T"] [] [])]
                         needs := [{ name := "h", ty := slotIs (.var "T") (.field (v "r") "s") fact }]
                         ret := .owned (.tuple []) }
      let body : S := .unpack (loc "r") (.selectVal (.move (.field (loc "r") "s")) variant
        (v "h") "g" (if full then ["x"] else [])
        (if full then ignoreBody else .ret (.const .unit) []))
      let t : TraitCase := { name := variant, enums := [slotDecl true], structs := [holder]
                             fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)]
                             sig, body, expect := if correct then "ok" else "core.check.select" }
      let got := match (traitProgram P t).check with
        | .ok _ => "ok"
        | .error e => e.rule
      if got != t.expect then
        IO.println s!"FAIL field cleanup {variant} with {fact}: {got}"
        bad := bad + 1
  -- partial.slot.repeat: a fresh call and move for each element,
  -- including no call for zero. Never duplicate a non-Copy result.
  let E := slot .bool
  let make : Sig := { params := [], ret := .owned E }
  let makeBody : S := .var "s" E (.assign (loc "s") (.variant E "Empty" [] []) (.ret (.move (loc "s")) []))
  for n in [0, 1, 2, 5] do
    let A : Ty := .array E (.lit n)
    let xs := (List.range n).map fun i => s!"x{i}"
    let done : S := .var "a" A (.assign (loc "a")
      (.array E (xs.map fun x => .move (loc x))) (.ret (.move (loc "a")) []))
    let body := xs.foldr (fun x rest => Stmt.var x E (.assign (loc x)
      (.call { callee := .fn "make", types := [] } [] [] [] []) rest)) done
    let t : TraitCase := { name := "fresh", enums := [slotDecl true], sig := { params := [], ret := .owned A }
                           fns := [("pair_get", pairGetSig), ("make", make)]
                           bodies := [("pair_get", pairGetBody), ("make", makeBody)], body, expect := "ok" }
    if let .error e := (traitProgram P t).check then
      IO.println s!"FAIL fresh repeat {n}: {e}"
      bad := bad + 1
    if n > 1 then
      let dup : S := .var "x" E (.assign (loc "x")
        (.call { callee := .fn "make", types := [] } [] [] [] [])
        (.var "a" A (.assign (loc "a") (.array E (List.replicate n (.move (loc "x"))))
          (.ret (.move (loc "a")) []))))
      if let .ok _ := (traitProgram P { t with body := dup }).check then
        IO.println s!"FAIL moved one initializer result {n} times"
        bad := bad + 1
  unless floatChecks base 32 0x7f800000 && floatChecks base 64 0x7ff0000000000000 do
    IO.println "FAIL floating snapshot or logical model"
    bad := bad + 1
  unless commonSparse do
    IO.println "FAIL common bytes of a sparse array"
    bad := bad + 1
  unless textChecks base do
    IO.println "FAIL UTF-8 validity of a text snapshot"
    bad := bad + 1
  unless partsChecks base do
    IO.println "FAIL parts comparison or slice bound"
    bad := bad + 1
  -- Each call spends one unit of fuel. Even with no cells, a Z takes
  -- three calls (main, drop<T>, Z's destructor), also inside a wrapper.
  let z : Ty := .named "Z" [] [] []
  let wrapper : Ty := .named "Wrapper" [] [] []
  let endZ : Sig := { params := [("self", .mut, z)], ret := .owned (.tuple []), dropDef := true }
  for nested in [false, true] do
    let body : S := if nested then
        .var "x" wrapper (.assign (loc "x") (.struct wrapper [("z", .move (loc "z"))] [])
          (ignoreBody wrapper))
      else ignoreBody z
    let init : S := .var (if nested then "z" else "x") z
      (.assign (loc (if nested then "z" else "x")) (.struct z [] []) body)
    let sample : Program := Exact.withExactTypes {
      env := env
      structs := [{ name := "Z", fields := [], drop := some "endZ" },
                  { name := "Wrapper", fields := [("z", z)] }]
      fns := [("main", { ret := .owned (.tuple []) }), ("drop", dropPrimSig), ("endZ", endZ)]
      bodies := [("main", init), ("endZ", .ret (.const .unit) [])] }
    unless sample.check.isOk && (Run.run sample "main" 2 matches .outOfFuel) &&
        (Run.run sample "main" 3 matches .returned []) do
      IO.println s!"FAIL zero-size destructor (nested = {nested})"
      bad := bad + 1
  unless structuralClassDepth base do
    IO.println "FAIL structural Copy, plain or Discard classification"
    bad := bad + 1
  -- Three instantiations of B precede the edge that decides each case.
  let b : TraitDecl := { name := "B", params := ["T"], interface := .lam (.sort 1) (strictTrait []).interface }
  let bs : List Bound := ([.bool, .ptr .bool, .ptr (.ptr .bool)] : List Ty).map fun t =>
    { trait := "B", args := [t] }
  let x (last : Bound) : TraitDecl := { strictTrait (bs ++ [last]) with name := "X" }
  let cycle : Program := { env, traits := [b, x "Y", { strictTrait (bs.concat "X") with name := "Y" }] }
  unless (cycle.check matches .error { rule := "core.check.trait", .. }) do
    IO.println "FAIL missed supertrait cycle X → Y → X"
    bad := bad + 1
  let valid : Program := { env, traits := [b, x "Z", { strictTrait [] with name := "Z" }] }
  let recv : Ty := .param "T"
  unless valid.closureAt recv "X" == ({ trait := "X" } :: bs.concat "Z") &&
      valid.pathTo recv ["X"] (·.trait == "Z") == some (0, [3]) do
    IO.println "FAIL missed supertrait Z after three bounds on B"
    bad := bad + 1
  -- The arguments of G grow in three ways, so its applications are exponentially many.
  let g : TraitDecl := { b with name := "G", supers := ([.ptr (.param "T"), .ptr (.ptr (.param "T")), .slice (.param "T")] : List Ty).map fun t => { trait := "G", args := [t] } }
  let fillers := (List.range 10).map fun i => { strictTrait [] with name := s!"L{i}" }
  let bounded : StructDecl := { name := "S", typeParams := [{ name := "A", bounds := [{ trait := "G", args := [.bool] }] }], fields := [("x", .bool)] }
  let growing : Program := { env, traits := fillers ++ [g], structs := [bounded] }
  unless (growing.check matches .error { rule := "core.check.trait", .. }) do
    IO.println "FAIL a cycle whose arguments grow in several ways"
    bad := bad + 1
  unless sharedSupertraits env do
    IO.println "FAIL inherited bounds through shared supertraits"
    bad := bad + 1
  unless systemChecks 32 && systemChecks 64 &&
      sourceSystemChecks {base with pointerWidth? := some 32} && sourceSystemChecks {base with pointerWidth? := some 64} do
    IO.println "FAIL fallible System allocation or retirement"
    bad := bad + 1
  unless [8, 16, 32, 64].all fun bits => negativeTag 64 bits true && negativeTag 32 bits false do
    IO.println "FAIL the variant of a negative tag"
    bad := bad + 1
  unless emptyChecks 32 && emptyChecks 64 &&
      (syntheticRange base 0 {fuel := 100} matches .ok _) &&
      (syntheticRange base 2 {fuel := 100} matches .error (.stuck "free of a pointer the allocator did not give")) &&
      (syntheticRange base 1 {fuel := 100} matches .error (.stuck "a memory operation outside its block")) do
    IO.println "FAIL synthetic zero-byte region"
    bad := bad + 1
  let erased := erasedCalls base
  let returns42 : Run.Outcome → Bool
    | .returned [.int 42] => true
    | _ => false
  unless returns42 (Run.run erased "main") &&
      (match Erase.link erased with | .ok ir => returns42 (IRRun.run ir) | .error _ => false) &&
      (match Erase.link erased .alwaysShare with | .ok ir => returns42 (IRRun.run ir) | .error _ => false) do
    IO.println "FAIL erased call in a generic function"
    bad := bad + 1
  for (mask, digit) in [(7, 5), (2^63, 2^63), (5, 4)] do
    let marked := taggedRun base mask digit
    let reads : Run.Outcome → Bool
      | .returned [.int n] => n == (digit : Int)
      | _ => false
    unless reads (Run.run marked "main") &&
        (match Erase.link marked with | .ok ir => reads (IRRun.run ir) | .error _ => false) &&
        (match Erase.link marked .alwaysShare with | .ok ir => reads (IRRun.run ir) | .error _ => false) do
      IO.println s!"FAIL tagged memory access with mask {mask}"
      bad := bad + 1
  for pointer in [true, false] do
    let word := commonRun base pointer
    let isZero : Run.Outcome → Bool
      | .returned [.int 0] => true
      | _ => false
    let t : Ty := .named "Word" [] [] []
    unless (Common.atRange word none t MemRunLitmus.usize (.nat 0)).isSome &&
        (Common.atRange word none t (.int 8 false false) (.nat 0)).isNone &&
        isZero (Run.run word "main") &&
        (match Erase.link word with | .ok ir => isZero (IRRun.run ir) | .error _ => false) &&
        (match Erase.link word .alwaysShare with | .ok ir => isZero (IRRun.run ir) | .error _ => false) do
      IO.println s!"FAIL common word of a union (pointer = {pointer})"
      bad := bad + 1
  let displaced := offsetRun base 1
  let first : Run.Outcome → Bool
    | .returned [.int 3] => true
    | _ => false
  unless first (Run.run displaced "main") &&
      (match Erase.link displaced with | .ok ir => first (IRRun.run ir) | .error _ => false) &&
      (match Erase.link displaced .alwaysShare with | .ok ir => first (IRRun.run ir) | .error _ => false) &&
      (Run.run (offsetRun base 2) "main" matches .stuck "a memory operation outside its block") do
    IO.println "FAIL pointer displacement or permission erasure"
    bad := bad + 1
  let growing := traitProgram P growingValue
  let stopped := Erase.everLarger "Held is used at ever larger types"
  unless (growing.check matches .ok _) &&
      (match Erase.link growing with | .ok _ => false | .error e => e.message == stopped) do
    IO.println "FAIL erasure of a struct that holds itself at larger arguments"
    bad := bad + 1
  unless dataNamesOk { env } do
    IO.println "FAIL data type declaration names"
    bad := bad + 1
  unless wrapperChecks env do
    IO.println "FAIL generic implementation snapshot bindings"
    bad := bad + 1
  unless representationChecks base false && representationChecks base true do
    IO.println "FAIL transmute representation, byte order or validity"
    bad := bad + 1
  unless memShapeChecks do
    IO.println "FAIL run-time shape of a memory operation that takes a claim"
    bad := bad + 1
  -- The memory runs are of checked programs: the run-time machine is told
  -- nothing the checker would not have proved.
  for (name, R) in MemRunLitmus.programs base do
    if let .error e := R.check then
      IO.println s!"FAIL {name}: {e}"
      bad := bad + 1
  for ((_, _, _, want), (name, R)) in CellLitmus.runs.zip ((CellLitmus.programs base).drop CellLitmus.cases.length) do
    let gives (r : Run.Outcome) : Bool := match r with
      | .returned [.int v] => v == want
      | _ => false
    unless R.check.isOk && gives (Run.run R "main") &&
        ([Erase.link R, Erase.link R .alwaysShare].all fun
          | .ok ir => gives (IRRun.run ir)
          | .error _ => false) do
      IO.println s!"FAIL {name}"
      bad := bad + 1
  for ((n, ds, sig, body, want)) in CellLitmus.sharedCases do
    let R := CellLitmus.sharedProgram base ds sig body
    let got := match R.check with
      | .ok _ => "ok"
      | .error e => e.rule
    if got != want then
      IO.println s!"FAIL shared statics, {n}: {got}, not {want}"
      bad := bad + 1
    if want == "ok" then
      let gives (r : Run.Outcome) : Bool := r matches .returned [.int 10]
      unless gives (Run.run R "main") &&
          ([Erase.link R, Erase.link R .alwaysShare].all fun
            | .ok ir => gives (IRRun.run ir)
            | .error _ => false) do
        IO.println s!"FAIL shared statics, {n}: another result"
        bad := bad + 1
  for (name, R) in (CellLitmus.programs base).drop (CellLitmus.cases.length + CellLitmus.runs.length + CellLitmus.sharedCases.length) do
    unless R.check matches .error { rule := "core.check.prim", .. } do
      IO.println s!"FAIL {name}"
      bad := bad + 1
  unless semanticRecordChecks env do
    IO.println "FAIL semantic record universe boundary"
    bad := bad + 1
  -- A generic iterator item can pair a position with an element whose
  -- own model differs from its representation. Check both field orders.
  let wrapped := { P with structs := ownWrap :: P.structs, definitions := P.definitions ++ [wrapModelDef] }.withSnapshots
  for item in ([.tuple [u8, wrapOf u8], .tuple [wrapOf u8, u8]] : List Ty) do
    if let .error e := typeOfIn wrapped [] (modelFn wrapped item) then
      IO.println s!"FAIL tuple containing an own model: {e}"
      bad := bad + 1
  -- A nested shared loan keeps each original place in the overlap check.
  -- The postcondition observes the second leaf inside the first component.
  let nested : Sig := { params := [("t", .shr, .tuple [boolPair, .bool])], ret := .owned .bool
                        gives := [("pf", .ty (eq boolTy (v "result") (.field (.field (v "t") "0") "1")))] }
  let grouped := { snapped with fns := ("nested", nested) :: P.fns }
  for (shape, expected) in [([0,0,2,0,2], "ok"), ([0,0,0,2,2], "core.check.call"),
                            ([0,0,2], "core.check.place-tuple"), ([0,0,4], "core.check.place-tuple")] do
    let arg := Arg.group [loc "a", loc "b", loc "a"] shape
    let got := match checkFn grouped (tupleMainSig (v "y")) (tupleMainBody "nested" arg "r") with
      | .ok _ => "ok"
      | .error e => e.rule
    unless got == expected do
      IO.println s!"FAIL nested shared places {shape}: expected {expected}, got {got}"
      bad := bad + 1
  -- The grouped places remain distinct through execution and erasure.
  let nestedRead : Sig := { params := [("g", .shr, .tuple [boolPair, .bool])], ret := .owned .bool }
  let leaf : S := .ret (.copy (.field (.field (loc "g") "0") "1")) []
  let entry : Sig := { ret := .owned .bool }
  let entryBody : S :=
    .var "a" .bool <| .var "b" .bool <| .var "r" .bool <|
    .assign (loc "a") (.use (.const (.bool false))) <|
    .assign (loc "b") (.use (.const (.bool true))) <|
    .assign (loc "r") (.call { callee := .fn "nested" }
      [.group [loc "a", loc "b", loc "a"] [0,0,2,0,2]] [] [] []) <|
    .ret (.copy (loc "r")) []
  let sample : Program := { env, fns := [("main",entry), ("nested",nestedRead)]
                            bodies := [("main",entryBody), ("nested",leaf)] }
  let good : Run.Outcome → Bool
    | .returned [.bool true] => true
    | _ => false
  unless sample.check.isOk && good (Run.run sample "main") &&
      (match Erase.link sample with | .ok ir => good (IRRun.run ir) | .error _ => false) do
    IO.println "FAIL nested shared tuple execution"
    bad := bad + 1
  -- A proof between two places takes no place of its own: `t.2` is `b`.
  let proved : Ty := .tuple [.bool, .logical (.ty (eq boolTy (.bound 0) (.bound 0))) .plain, .bool] [1]
  let provedArg := Arg.group [loc "a", loc "b"] [0,0,2] [[apps (c "Eq.refl" [1]) [boolTy, c "Bool.false"]]]
  let third : S := .var "r" .bool <|
    .assign (loc "r") (.call { callee := .fn "last" } [.shr (loc "g")] [] [] []) <| .ret (.copy (loc "r")) []
  let provedSample : Program :=
    { sample with
      fns := [("main", entry), ("nested", { nestedRead with params := [("g", .shr, proved)] }),
        ("last", { nestedRead with params := [("g", .shr, proved)] })]
      bodies := [("main",
          .var "a" .bool <| .var "b" .bool <| .var "r" .bool <|
          .assign (loc "a") (.use (.const (.bool false))) <|
          .assign (loc "b") (.use (.const (.bool true))) <|
          .assign (loc "r") (.call { callee := .fn "nested" } [provedArg] [] [] []) <|
          .ret (.copy (loc "r")) []),
        ("nested", third), ("last", .ret (.copy (.field (loc "g") "2")) [])] }
  if let .error e := provedSample.check then IO.println s!"places with a proof: {e.rule}"
  unless provedSample.check.isOk && good (Run.run provedSample "main") &&
      (match Erase.link provedSample with | .ok ir => good (IRRun.run ir) | .error _ => false) do
    IO.println "FAIL execution of places with a proof"
    bad := bad + 1
  let locked : StructDecl := { name := "Locked", fields := [("x", .bool)], sealed := some "app::vault", linear := true }
  let access := oracle { P with structs := locked :: P.structs }
  let canOpen := access.destructible (.named "Locked" [] [] [])
  unless canOpen (some "app::vault") && canOpen (some "app::vault::child") &&
      !canOpen (some "app::vault2") && !canOpen none &&
      !access.destructible .bool none && access.destructible (.tuple []) none do
    IO.println "FAIL destruct visibility"
    bad := bad + 1
  -- Unit is allowed as a result only. Check the oracle directly, since
  -- a separate check at the entry could otherwise mask a constant answer.
  unless (oracle P).complete .bool && !(oracle P).complete (.tuple []) do
    IO.println "FAIL foreign completeness"
    bad := bad + 1
  for target in [32, 64] do
    for width in [32, 64] do
      let test := sliceLengthAt width
      let program := traitProgram { P with pointerWidth? := some target } test
      let ok := match program.check with
        | .ok _ => target == width
        | .error e => target != width && e.rule == "core.check.assign"
      unless ok do bad := bad + 1
      IO.println s!"{if ok then "ok " else "FAIL"} {test.name} on a {target}-bit target"
  let split : Sig := { params := [("a", .mut, .array u32 (.lit 4))]
                       ret := .places [(true, .slice u32), (true, .slice u32)] }
  for (mid, start) in [(0, 0), (2, 2), (4, 4), (3, 2)] do
    let pieces := [splitRange 0 mid, splitRange start 4]
    for ps in [pieces, pieces.reverse] do
      let ok := match checkFn snapped split (.retPlaces ps []) with
        | .ok _ => mid == start
        | .error e => mid > start && e.rule == "core.check.accessor-def"
      unless ok do bad := bad + 1
      IO.println s!"{if ok then "ok " else "FAIL"} split [0,{mid}) [{start},4)"
  for (i, lo, hi, expected) in [(0, 1, 4, true), (3, 0, 3, true), (0, 0, 4, false), (2, 0, 3, false)] do
    let e : Place KTm KTy := .elem (loc "a") (ixc i) (embed (numeralLe (i + 1) 4))
    let mixed := { split with ret := .places [(true, u32), (true, .slice u32)] }
    let ok := match checkFn snapped mixed (.retPlaces [e, splitRange lo hi] []) with
      | .ok _ => expected
      | .error err => !expected && err.rule == "core.check.accessor-def"
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} element {i} and [{lo},{hi})"
  for t in cases ++ arithCases ++ elemCases do
    let (got, rule) := match checkFn snapped t.sig t.body with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} {t.name}: {got}"
  -- Type keys (`logic.typeid`): a type without logical indices has one,
  -- distinct types have distinct ones (`Kernel.typeIdOf_inj` proves it).
  let key (t : Kernel.Ty) := Kernel.typeIdOf (fun _ => .var "d") t
  let typed (t : Kernel.Ty) (of : Kernel.Ty := t) :=
    Kernel.checkEvidence P (.impl Kernel.typedImplName [of] [] []) t { trait := "Typed" }
  for (name, ok) in [
      ("u32 is Typed", typed (.int 32 false false)),
      ("a type is Typed by its own structure alone", !typed (.int 32 false false) (of := .bool)),
      ("a tuple of typed types is Typed", typed (.tuple [.bool, .ptr .char])),
      ("a type with a logical index is not Typed",
        !typed (.named "Locked" [] [.nat 0] [])),
      ("a parameter without the bound is not Typed", !typed (.param "T") && !typed (.ptr (.param "T"))),
      ("u32 and u64 have different keys",
        (key (.int 32 false false)).isSome && key (.int 32 false false) != key (.int 64 false false)),
      ("u32 and i32 have different keys", key (.int 32 false false) != key (.int 32 true false)),
      ("two named types have different keys",
        (key (.named "A" [] [] [])).isSome && key (.named "A" [] [] []) != key (.named "B" [] [] [])),
      ("an argument is part of a key",
        key (.named "A" [.bool] [] []) != key (.named "A" [.char] [] [])),
      ("a type with a logical index has no key", (key (.named "A" [] [.nat 0] [])).isNone)] do
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} type keys, {name}"
  -- A Phantom type has no runtime representation (`erase.phantom`); a
  -- struct not declared Phantom keeps its own, even with only unit fields.
  let tokP (phantom : Bool) : Kernel.Program :=
    { P with structs := P.structs ++ [{ name := "Tok0", fields := [("_seal", .tuple [])], plain := true, phantom }] }
  let tok : Kernel.Ty := .named "Tok0" [] [] []
  for (name, ok) in [
      ("a Phantom struct erases", match Erase.rty (tokP true) tok with
        | .ok .erased => true | _ => false),
      ("a struct not declared Phantom keeps its type", match Erase.rty (tokP false) tok with
        | .ok (.named "Tok0" [] []) => true | _ => false),
      ("a Phantom struct in a tuple erases", match Erase.rty (tokP true) (.tuple [tok, .bool]) with
        | .ok (.tuple [.erased, .bool]) => true | _ => false)] do
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} erasure, {name}"
  -- Mutate all uses of the tuple type together so ordinary type equality
  -- cannot detect an omitted, misclassified, duplicate or out-of-range position.
  for ps in [[], [0, 2], [1, 2], [2, 2], [2, 3]] do
    let some t := (depTupleCasesAt ps)[1]? | throw (IO.userError "missing tuple proof case")
    let ok := match Kernel.checkFn (traitProgram P t) t.sig t.body with
      | .error e => e.rule == "types.tuple.dependent"
      | .ok _ => false
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} tuple proof positions {ps}"
  -- The body never inspects p. Its signature alone must be checked.
  for ps in [[], [0], [1]] do
    let t : TraitCase := { name := "tuple parameter", expect := if ps.isEmpty then "ok" else "types.tuple.dependent"
                           sig := { params := [("p", .val, .tuple [.bool] ps)] }
                           body := .ret (.const .unit) [] }
    let rule := match (traitProgram P t).check with
      | .error e => e.rule
      | .ok _ => "ok"
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} tuple parameter proof positions {ps}: {rule}"
  for ps in [[2], [], [0], [0, 2]] do
    let some t := (depTupleCasesAt ps)[5]? | throw (IO.userError "missing tuple parameter case")
    let t := { t with body := .ret (.const .unit) [] }
    let rule := match (traitProgram P t).check with
      | .error e => e.rule
      | .ok _ => "ok"
    let ok := rule == (if ps == [2] then "ok" else "types.tuple.dependent")
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} unused dependent tuple {ps}: {rule}"
  for t in traitCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} trait members, {t.name}: {got}"
  for t in layoutCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} layout, {t.name}: {got}"
  for t in logicFormCases P ++ unknownCases P do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} unknown types, {t.name}: {got}"
  for t in exactCases P do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} exact types, {t.name}: {got}"
  for t in sizeCases ++ conditionCases ++ openAlignCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} size, {t.name}: {got}"
  for t in lengthCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} size, {t.name}: {got}"
  for t in machineCases ++ alignCases do
    let Q := machineProgram P t
    let (got, rule) := match Q.check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    -- The run gives the number the proof was told, by the byte layout of
    -- the source types and by that of the erased ones.
    let erased := [Erase.Specialization.alwaysSpecialize, .alwaysShare].map fun policy =>
      match Erase.link Q policy with
      | .ok ir => IRRun.run ir
      | .error e => .stuck e.message
    let runs := t.expect != "ok" || (if t.built then Run.run Q "main" :: erased else [Run.run Q "main"]).all fun
      | .returned [.int n] => n == Int.ofNat t.n
      | _ => false
    let runs := runs && (t.expect != "ok" || t.built || misaligned Q)
    let ok := rule == t.expect && runs
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} layout of a target, {t.name}: {got}{if runs then "" else ", and another number at run time"}"
  for t in extCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} memory prelude, {t.name}: {got}"
  for t in orderCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} admission order, {t.name}: {got}"
  for t in repeatedVariantCases ++ staticCases ++ primCases ++ joinCases ++ keepCases ++ dropCases ++ foreignCases ++ foreignObjectCases ++ foreignEnumCases ++ scopeCases ++ signatureNameCases ++ fieldNameCases ++ exclusiveScopeCases ++ keyedScopeCases ++ clearCases ++ consumeCases ++ copyCases ++ permStructCases ++ classCases ++ transportCases ++ erasedPhantomCases ++ bindCases ++ returnedResultCases ++ depTupleCases ++ placeProofCases ++ dropDefCases ++ dropContractCases ++ listCases ++ propCases ++ arrayLengthCases ++ boundCases ++ seqCases ++ replaceCases ++ unionCases ++ CellLitmus.cases ++ appliedCases ++ closedCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} statics and primitives, {t.name}: {got}"
  for (group, P, t, returned) in ConstParamLitmus.cases.map ("const parameters", P, ·) ++
      MemBlockLitmus.cases.map ("mem blocks", P, ·) ++
      StaticMutLitmus.cases.map ("static muts", P, ·) ++
      (ReinterpretLitmus.cases P).map ("reinterpretation", P, ·, none) ++
      AtomicLitmus.cases.map ("atomics", P, ·) ++
      StaticLitmus.cases.map ("statics", P, ·) ++
      ConstParamLitmus.narrowCases.map ("const parameters", ConstParamLitmus.narrow P, ·) do
    let Q := traitProgram P t
    let (got, rule) := match Q.check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    -- the checked program and its erased form return the same
    let returns (n : Int) : Run.Outcome → Bool
      | .returned [.int m] => n == m
      | _ => false
    let ran := match returned with
      | none => true
      | some n => returns n (Run.run Q "main") &&
          [Erase.link Q, Erase.link Q .alwaysShare].all fun
            | .ok ir => returns n (IRRun.run ir)
            | .error _ => false
    let ok := rule == t.expect && ran
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} {group}, {t.name}: {got}{if ran then "" else ", and its run differs"}"
  for t in ConstParamLitmus.oddCases do
    let Q := traitProgram (withDecls base) t
    let ok := Q.check.isOk && misaligned Q
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} not built, {t.name}"
  for t in AtomicLitmus.notBuilt do
    let Q := traitProgram P t
    let ok := Q.check.isOk && !(Erase.link Q).isOk
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} not built, {t.name}"
  for t in filledCases do
    let (got, rule) := match checkFn snapped t.sig t.body with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} holes filled, {t.name}: {got}"
  for t in fillCases do
    let got := fillFn snapped t.sig t.body
    let ok := match got, t.expect with
      | .ok fs, .ok want => fs.length == want.length && (fs.zip want).all fun ((a, b) : (Nat × KTm) × (Nat × KTm)) => a.1 == b.1 && toString (Lean.toJson a.2) == toString (Lean.toJson b.2)
      | .error e, .error r => e.rule == r
      | _, _ => false
    unless ok do bad := bad + 1
    let shown := match got with
      | .ok fs => s!"fills {fs.map fun (e : Nat × KTm) => (e.1, toString (Lean.toJson e.2))}"
      | .error e => toString e
    IO.println s!"{if ok then "ok " else "FAIL"} holes, {t.name}: {shown}"
  -- A substituted method bound can still contain a projection. Only
  -- the implementation at the projected argument supplies evidence.
  let srcTy : Ty := .named "Origin" [] [] []
  let worker : Ty := .named "Worker" [] [] []
  let srcEv : Ev := .impl "src" [] [] []
  let workEv : Ev := .impl "work" [] [] []
  let proj : Ty := .assoc "Source" "Value" [srcTy] [] [srcEv]
  for width in [8, 16, 32, 64] do
    let value : Ty := .int width false false
    let named (n : String) : StructDecl := { name := n, fields := [], plain := true }
    let program := { P with structs := P.structs ++ [named "Origin", named "Worker"], impls := [
        { name := "src", ty := srcTy, trait := "Source", witness := .var "s", assocTys := [("Value", value)] },
        { name := "work", ty := worker, trait := "Operation", args := [value], witness := .var "w" }] }
    -- A caller cannot supply an unrelated type for a projection, even
    -- if that type satisfies all of the method's own bounds; nor leave out
    -- the evidence for what the default asks beyond the trait.
    let hidden : TyParam := { name := "$where0" }
    let member : FnSig KTm KTy := { typeParams := [hidden] }
    let source : TraitDecl :=
      { name := "Source", interface := .var "source", assocs := ["Value"], members := [("get", member)],
        defaults := [("get", "defaultGet")] }
    let own : Bound := { trait := "Source", bindings := [("Value", .param "$where0")] }
    let get (more : List Bound) : FnSig KTm KTy :=
      { typeParams := [{ name := "Self", maybeLinear := true, bounds := own :: more }, hidden] }
    let refined (more : List Bound) := { program with traits := [source], fns := [("defaultGet", get more)] }
    let call (actual : Ty) (evidence : List Ev) : Target KTm KTy :=
      { callee := .member "Source" [srcTy] "get" [], types := [actual], evidence }
    for actual in [value, worker] do
      unless (oracle (refined [])).memberBounds [] (call actual [srcEv]) == (actual == value) do
        IO.println s!"FAIL receiver equality at width {width}"
        bad := bad + 1
    let marked := refined [{ trait := "Marked" }]
    let marked := { marked with impls := marked.impls ++
      [{ name := "mark", ty := srcTy, trait := "Marked", witness := .var "m" }] }
    for (evidence, want) in [([srcEv, .impl "mark" [] [] []], true), ([srcEv], false),
        ([srcEv, workEv], false), ([], false)] do
      unless (oracle marked).memberBounds [] (call value evidence) == want do
        IO.println s!"FAIL evidence for a default's own requirement at width {width}"
        bad := bad + 1
    let member : FnSig KTm KTy := { typeParams := [{ name := "F", bounds := [
      { trait := "Operation", args := [.assoc "Source" "Value" [.param "Self"] [] []] }] }] }
    let applied := substSig program [("Self", srcTy)] [{ name := "Self", bounds := [{ trait := "Source" }] }]
      member [] [("Self", [srcEv])]
    unless (applied.typeParams.flatMap (·.bounds) |>.flatMap (·.args)) == [value] do
      IO.println s!"FAIL member substitution at width {width}"
      bad := bad + 1
    for arg in [proj, .int width true false] do
      let accepted := (oracle program).proves [] workEv worker { trait := "Operation", args := [arg] }
      unless accepted == (arg == proj) do
        IO.println s!"FAIL projected method bound at width {width}"
        bad := bad + 1
  -- Test termination by form (RFC 0044) and finite types (RFC 0045)
  -- separately so subsequent program checks cannot mask their verdicts.
  let wrap (T : Ty) : Ty := .named "Wrap" [T] [] []
  let tp : Ty := .param "T"
  let src : Bound := { trait := "Src" }
  let impl0 : Impl := { ty := wrap tp, trait := "Tr", witness := .var "w" }
  -- Mirrored in chapter13/founded.rs. Count occurrences when comparing
  -- the whole goal after a receiver tie.
  let boundCase (receiver headArg boundArg : Ty) : Program :=
    { P with impls := [{ impl0 with ty := receiver, args := [headArg], typeParams := [{ name := "T", bounds := [{ trait := "Tr", args := [boundArg] }] }] }] }
  let formCases : List (String × Program × String) := [
    ("receiver tie and smaller goal", boundCase tp (wrap tp) tp, "ok"),
    ("smaller goal repeats a parameter", boundCase tp (wrap (.param "U")) tp, "core.check.impl.founded"),
    ("equal goals", boundCase tp tp tp, "core.check.impl.founded"),
    ("smaller receiver with larger arguments", boundCase (wrap tp) tp (wrap (wrap tp)), "ok"),
    ("bound on a part", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Tr" }] }] }] }, "ok"),
    ("bound on a fresh parameter", { P with impls := [{ impl0 with typeParams := [{ name := "T" }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "core.check.impl.founded"),
    ("bound on a parameter a binding fixes", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", .param "U")] }] }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "ok"),
    ("bound on an associated type through two bindings", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", .param "U")] }] }, { name := "U", bounds := [{ trait := "Src", bindings := [("Item", .param "V")] }] }, { name := "V", bounds := [{ trait := "Tr" }] }] }] }, "ok"),
    ("binding to a type over a fresh parameter", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", wrap (.param "U"))] }] }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "core.check.impl.founded"),
    ("binding to an associated type", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", .assoc "Src" "Item" [tp] [] [])] }] }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "core.check.impl.founded"),
    ("associated type of a fixed parameter", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", .param "U")] }] }, { name := "U", bounds := [{ trait := "Tr" }] }], assocTys := [("N", .assoc "Src" "Item" [.param "U"] [] [])] }] }, "core.check.impl.founded.assoc"),
    ("head names an associated type", { P with impls := [{ impl0 with ty := .assoc "Src" "Item" [tp] [] [], typeParams := [{ name := "T" }] }] }, "core.check.impl.founded"),
    ("associated type of a part", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [src] }], assocTys := [("N", .assoc "Src" "Item" [tp] [] [])] }] }, "ok"),
    ("associated type of a larger type", { P with impls := [{ impl0 with typeParams := [{ name := "T" }], assocTys := [("N", .assoc "Tr" "N" [wrap (wrap tp)] [] [])] }] }, "core.check.impl.founded.assoc"),
    ("nested associated type", { P with impls := [{ impl0 with typeParams := [{ name := "T" }], assocTys := [("N", .assoc "Tr" "N" [.assoc "Src" "Item" [tp] [] []] [] [])] }] }, "core.check.impl.founded.assoc")]
  for (name, Q, want) in formCases do
    let rule := match Q.foundedOk with | .ok _ => "ok" | .error e => e.rule
    let ok := rule == want
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} termination by form, {name}: {rule}"
  let chain (held : Ty) : StructDecl := { name := "Chain", fields := [("next", held)] }
  let pairDecl : StructDecl := { name := "Pair", typeParams := [{ name := "A" }, { name := "B" }], fields := [("a", .param "A"), ("b", .param "B")] }
  let boxed : StructDecl := { name := "Boxed", typeParams := [{ name := "T" }], fields := [("at", .ptr (.param "T"))] }
  let holder : StructDecl := { name := "Holder", typeParams := [{ name := "T" }], fields := [("out", .assoc "Shape" "Out" [.param "T"] [] [])] }
  let finiteCases : List (String × Program × String) := [
    ("holds itself", { P with structs := [chain (.named "Chain" [] [] [])] }, "types.decl.finite"),
    ("behind a pointer", { P with structs := [chain (.ptr (.named "Chain" [] [] []))] }, "ok"),
    ("through an argument", { P with structs := [pairDecl, chain (.named "Pair" [u8, .named "Chain" [] [] []] [] [])] }, "types.decl.finite"),
    ("argument behind a pointer", { P with structs := [boxed, chain (.named "Boxed" [.named "Chain" [] [] []] [] [])] }, "ok"),
    ("through an associated type", { P with structs := [holder], impls := [{ ty := u8, trait := "Shape", witness := .var "w", assocTys := [("Out", .named "Holder" [u8] [] [])] }] }, "types.decl.finite"),
    ("associated type elsewhere", { P with structs := [holder], impls := [{ ty := u8, trait := "Shape", witness := .var "w", assocTys := [("Out", u8)] }] }, "ok")]
  for (name, Q, want) in finiteCases do
    let rule := match Q.finiteOk with | .ok _ => "ok" | .error e => e.rule
    let ok := rule == want
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} finite types, {name}: {rule}"
  -- `cases` on an enum value reduces to its variant's arm on the payload,
  -- and on a variable it is a term of the result type.
  let nat := KTm.const "Nat" []
  let natTy : Ty := .logical (.ty nat) .plain
  let natEq (a b : KTm) := KTm.app (.app (.app (.const "Eq" [1]) nat) a) b
  -- The types in evidence are read under the context of the use
  -- (`core.level.check`), also where they are arguments of an implementation.
  let ofParam : Impl := { name := "all", ty := .param "T", trait := "Marked", witness := .var "m", typeParams := [{ name := "T" }] }
  let naming : Ev := .impl "all" [.logical (.ty (natEq (.var "k") (.var "k"))) .plain] [] []
  let used := { P with impls := [ofParam] }
  unless evidenceLevelsOk used [("k", .ty nat)] naming && !evidenceLevelsOk used [] naming do
    IO.println "FAIL evidence that names a logical parameter of its use"
    bad := bad + 1
  -- What holds a function pointer has no snapshot type either, and its other
  -- parts keep their levels.
  let callback : Ty := .fnPtr [.val] [.bool] .bool
  let large : Ty := .logical (.ty (.sort 1)) .plain
  for (name, T, want) in [("a function pointer", callback, true),
      ("a tuple with one", .tuple [callback, .bool], true),
      ("an array of them", .array callback (.lit 2), true),
      ("a handle to one", .static callback, true),
      ("a tuple with one in a part", .tuple [.tuple [], .tuple [callback, natTy]], true),
      ("one beside a large type", .tuple [callback, large], false),
      ("a handle to a large type", .static large, false),
      ("a tuple with a large type", .tuple [.bool, large], false)] do
    unless levelsOk P [] [{ name := "T" }] [T] == want do
      IO.println s!"FAIL the level of {name}"
      bad := bad + 1
  let pairTy : Ty := .named "Pair" [] [] []
  let P := { P with
    enums := [{ name := "Opt", variants := [("None", []), ("Some", [natTy])] }]
    structs := [
      { name := "Pair", fields := [("a", natTy), ("b", .named "Opt" [] [] [])] },
      { name := "Grid", fields := [("rows", .array pairTy (.lit 1))] },
      { name := "Checked", proofs := ["check"]
        fields := [("count", natTy), ("check", .logical (.ty (natEq (.var "count") (.nat 42))) .plain)] },
      { name := "Near", indices := [("n", .ty nat)], proofs := ["check"]
        fields := [("count", natTy), ("check", .logical (.ty (natEq (.var "count") (.var "n"))) .plain)] }] }.withSnapshots
  let opt := Shape.named "Opt" .nil
  let casesOf (t : KTm) := KTm.cases opt t (.lam (.shapeTy opt) nat) 1
    (.cons (.nat 0) (.cons (.lam nat (.app (.app (.const "Nat.add" []) (.bound 0)) (.nat 1))) .nil))
  let eqTy (a b : KTm) := KTy.ty (.app (.app (.app (.const "Eq" [1]) nat) a) b)
  let refl (a : KTm) := KTm.app (.app (.const "Eq.refl" [1]) nat) a
  let some5 := KTm.variant opt "Some" (.cons (.nat 5) .nil)
  let none := KTm.variant opt "None" .nil
  let casesChecks : List (String × Bool) := [
    ("cases on Some", (check P [] (refl (.nat 6)) (eqTy (casesOf some5) (.nat 6))).toBool),
    ("cases on None", (check P [] (refl (.nat 0)) (eqTy (casesOf none) (.nat 0))).toBool),
    ("cases on Some is not 5", !(check P [] (refl (.nat 5)) (eqTy (casesOf some5) (.nat 5))).toBool),
    ("cases on a variable", (check P [("o", .snap opt)] (casesOf (.var "o")) (.ty nat)).toBool)]
  -- `model t : R` of struct and enum values reduces to the model
  -- inductive's constructors at the fields' models, nested ones too.
  let kpi (d b : Proverb.ProofKernel.Term) := Proverb.ProofKernel.Term.pi d b
  let kapp (f a : Proverb.ProofKernel.Term) := Proverb.ProofKernel.Term.app f a
  let kc (n : String) := Proverb.ProofKernel.Term.constant n []
  let optT (t : Proverb.ProofKernel.Term) := kapp (kc "Opt.model") t
  let Pm := { P with inductives := P.inductives ++ [
    { name := "Opt.model", params := 1, type := kpi (.sort 1) (.sort 1),
      ctors := [{ name := "Opt.model.None", type := kpi (.sort 1) (optT (.bound 0)) },
        { name := "Opt.model.Some", type := kpi (.sort 1) (kpi (.bound 0) (optT (.bound 1))) }] },
    { name := "Pair.model", params := 0, type := .sort 1,
      ctors := [{ name := "Pair.model.mk", type := kpi (kc "Nat") (kpi (optT (kc "Nat")) (kc "Pair.model")) }] },
    { name := "Grid.model", params := 0, type := .sort 1,
      ctors := [{ name := "Grid.model.mk", type := kpi (kapp (.constant "List" [1]) (kc "Pair.model")) (kc "Grid.model") }] }] }
  let pair := Shape.named "Pair" .nil
  let optNat := KTm.app (.const "Opt.model" []) nat
  let pairM := KTm.const "Pair.model" []
  let someM (v : KTm) := KTm.app (.app (.const "Opt.model.Some" []) nat) v
  let eqAt (T a b : KTm) := KTy.ty (.app (.app (.app (.const "Eq" [1]) T) a) b)
  let reflAt (T a : KTm) := KTm.app (.app (.const "Eq.refl" [1]) T) a
  let pairV := KTm.record pair (.cons (.nat 1) (.cons some5 .nil))
  let pairWant := KTm.app (.app (.const "Pair.model.mk" []) (.nat 1)) (someM (.nat 5))
  -- a struct with an array field: the list of its elements' models
  -- (`types.logical.model.structural`)
  let pairS := KTm.shapeTy pair
  let grid := Shape.named "Grid" .nil
  let gridM := KTm.const "Grid.model" []
  let rowsV := apps (c "PSigma.mk" [1, 0]) [listTy pairS, arrayRange pairS (.nat 1),
    apps (c "List.Cons" [1]) [pairS, pairV, .app (c "List.Nil" [1]) pairS], reflAt nat (.nat 1)]
  let gridV := KTm.record grid (.cons rowsV .nil)
  let gridWant := KTm.app (.const "Grid.model.mk" [])
    (apps (c "List.Cons" [1]) [pairM, pairWant, .app (c "List.Nil" [1]) pairM])
  let casesChecks := casesChecks ++ [
    ("model of an array field", (check Pm [] (reflAt gridM gridWant) (eqAt gridM (.model gridV gridM) gridWant)).toBool),
    ("model of an array field of a variable", (check Pm [("g", .snap grid)] (.model (.var "g") gridM) (.ty gridM)).toBool),
    ("model of an array field is not the empty list", !(check Pm [] (reflAt gridM (.app (.const "Grid.model.mk" []) (.app (c "List.Nil" [1]) pairM))) (eqAt gridM (.model gridV gridM) (.app (.const "Grid.model.mk" []) (.app (c "List.Nil" [1]) pairM)))).toBool),
    ("model of Some", (check Pm [] (reflAt optNat (someM (.nat 5))) (eqAt optNat (.model some5 optNat) (someM (.nat 5)))).toBool),
    ("model of a nested struct", (check Pm [] (reflAt pairM pairWant) (eqAt pairM (.model pairV pairM) pairWant)).toBool),
    ("model of a variable", (check Pm [("o", .snap pair)] (.model (.var "o") pairM) (.ty pairM)).toBool),
    ("model under a binder", (check Pm [] (.lam (.shapeTy pair) (.model (.bound 0) pairM)) (.ty (.pi (.shapeTy pair) pairM))).toBool),
    ("model at the wrong type", !(check Pm [("o", .snap pair)] (.model (.var "o") optNat) (.ty optNat)).toBool)]
  -- a record with a proof field that mentions the field before it, as a
  -- bound variable: the snapshot is a dependent product, the proof in
  -- `Prop` (`types.logical.snapshot`)
  let eqNat (a b : KTm) := KTm.app (.app (.app (.const "Eq" [1]) nat) a) b
  let checked := Shape.named "Checked" .nil
  let checkedV (n : Nat) := KTm.record checked (.cons (.nat n) (.cons (refl (.nat 42)) .nil))
  let r := KTm.var "r"
  let casesChecks := casesChecks ++ [
    ("a record with a proof field", (check P [] (checkedV 42) (.snap checked)).toBool),
    ("a record whose proof is of another value", !(check P [] (checkedV 41) (.snap checked)).toBool),
    ("a proof field proves its proposition at the record's fields",
      (check P [("r", .snap checked)] (.field r "check") (eqTy (.field r "count") (.nat 42))).toBool),
    ("a proof field under a binder", (check P [] (.lam (.shapeTy checked) (.field (.bound 0) "check"))
      (.ty (.pi (.shapeTy checked) (eqNat (.field (.bound 0) "count") (.nat 42))))).toBool),
    ("a field's name is its record's, not a variable's",
      (check P [("count", .ty nat), ("r", .snap checked)] (.field r "check") (eqTy (.field r "count") (.nat 42))).toBool),
    ("a field's name does not prove a variable's proposition",
      !(check P [("count", .ty nat), ("r", .snap checked)] (.field r "check") (eqTy (.var "count") (.nat 42))).toBool),
    ("a variable named as a field is not the field",
      let near := Shape.named "Near" (.cons (.var "count") .nil)
      (check P [("count", .ty nat), ("r", .snap near)] (.field r "check")
        (eqTy (.field r "count") (.var "count"))).toBool),
    ("a record with a proof field is its fields rebuilt",
      (check P [("r", .snap checked)] (.app (.app (.const "Eq.refl" [1]) (.shapeTy checked)) r)
        (.ty (.app (.app (.app (.const "Eq" [1]) (.shapeTy checked)) r)
          (.record checked (.cons (.field r "count") (.cons (.field r "check") .nil)))))).toBool)]
  -- `cases` into a family over the value: a proof by cases on a run-time
  -- value, each arm proving the proposition at its variant.
  let boolT := KTm.const "Bool" []
  let tt := KTm.const "Bool.true" []
  let ff := KTm.const "Bool.false" []
  let eqB (a b : KTm) := KTm.app (.app (.app (.const "Eq" [1]) boolT) a) b
  let reflB (a : KTm) := KTm.app (.app (.const "Eq.refl" [1]) boolT) a
  let isSome (t : KTm) := KTm.cases opt t (.lam (.shapeTy opt) boolT) 1
    (.cons ff (.cons (.lam nat tt) .nil))
  let either (b : KTm) := KTm.app (.app (.const "Or" []) (eqB b tt)) (eqB b ff)
  let orIn (side : String) (b : KTm) (h : KTm) :=
    KTm.app (.app (.app (.const side []) (eqB b tt)) (eqB b ff)) h
  let byCases (noneArm someArm : KTm) (u : Nat) (t : KTm) :=
    KTm.cases opt t (.lam (.shapeTy opt) (either (isSome (.bound 0)))) u
      (.cons noneArm (.cons someArm .nil))
  let noneArm := orIn "Or.inr" ff (reflB ff)
  let someArm := KTm.lam nat (orIn "Or.inl" tt (reflB tt))
  let casesChecks := casesChecks ++ [
    ("cases into a family over the value proves a proposition at each variant",
      (check P [("o", .snap opt)] (byCases noneArm someArm 0 (.var "o")) (.ty (either (isSome (.var "o"))))).toBool),
    ("cases into a family over the value: an arm proving another variant's case",
      !(check P [("o", .snap opt)] (byCases (orIn "Or.inl" tt (reflB tt)) someArm 0 (.var "o")) (.ty (either (isSome (.var "o"))))).toBool),
    ("cases into a family of propositions at the sort of types",
      !(check P [("o", .snap opt)] (byCases noneArm someArm 1 (.var "o")) (.ty (either (isSome (.var "o"))))).toBool)]
  for (name, ok) in casesChecks do
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok " else "FAIL"} {name}"
  let total := 2 + repeatedVariantCases.length + conditionCases.length + filledCases.length + fillCases.length + cases.length + arithCases.length + elemCases.length + traitCases.length + layoutCases.length + dropContractCases.length + (exactCases P).length + (unknownCases P).length + (logicFormCases P).length + sizeCases.length + lengthCases.length + machineCases.length + alignCases.length + openAlignCases.length + extCases.length + orderCases.length + staticCases.length + primCases.length + joinCases.length + keepCases.length + dropCases.length + foreignCases.length + foreignObjectCases.length + foreignEnumCases.length + scopeCases.length + signatureNameCases.length + fieldNameCases.length + exclusiveScopeCases.length + keyedScopeCases.length + clearCases.length + consumeCases.length + copyCases.length + permStructCases.length + classCases.length + transportCases.length + erasedPhantomCases.length + bindCases.length + returnedResultCases.length + depTupleCases.length + dropDefCases.length + listCases.length + propCases.length + arrayLengthCases.length + boundCases.length + seqCases.length + replaceCases.length + unionCases.length + ConstParamLitmus.cases.length + ConstParamLitmus.narrowCases.length + ConstParamLitmus.oddCases.length + MemBlockLitmus.cases.length + StaticMutLitmus.cases.length + (ReinterpretLitmus.cases P).length + StaticLitmus.cases.length + AtomicLitmus.cases.length + AtomicLitmus.notBuilt.length + 21 + placeProofCases.length + CellLitmus.cases.length + CellLitmus.runs.length + CellLitmus.shapes.length + CellLitmus.sharedCases.length + appliedCases.length + closedCases.length
  IO.println s!"\n{total - bad} of {total} programs behave as specified"
  let verdict {ε : Type} [ToString ε] (e : Except ε Unit) : String := match e with
    | .ok _ => "accept"
    | .error e => s!"reject ({e})"
  -- The JSON form: each program read back from its text is the same
  -- program and gets the same result, message included.
  let shared := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let all := KernelLitmus.programs shared
  let base := shared.exported
  -- each program independently, in parallel; the results read in order
  let survives (P : Program) : Bool :=
    match P.reread base with
    | .ok Q =>
      let e := P.exported
      (Lean.toJson Q.exported).compress == (Lean.toJson e).compress &&
        verdict Q.check == verdict P.check
    | .error _ => false
  let tasks := all.map fun (name, P) => (name, Task.spawn fun _ => survives P)
  let mut lost := 0
  for (name, t) in tasks do
    let same := t.get
    unless same do
      lost := lost + 1
      IO.println s!"FAIL {name}: the program read back from JSON differs"
  IO.println s!"{all.length - lost} of {all.length} programs survive the JSON form"
  pure (if bad == 0 && lost == 0 && all.length == filledCases.length + cases.length + arithCases.length + elemCases.length + traitCases.length + layoutCases.length + dropContractCases.length + (exactCases P).length + (unknownCases P).length + (logicFormCases P).length + sizeCases.length + lengthCases.length + machineCases.length + alignCases.length + openAlignCases.length + extCases.length + orderCases.length + staticCases.length + primCases.length + joinCases.length + keepCases.length + dropCases.length + foreignCases.length + foreignObjectCases.length + foreignEnumCases.length + scopeCases.length + signatureNameCases.length + fieldNameCases.length + exclusiveScopeCases.length + keyedScopeCases.length + clearCases.length + consumeCases.length + copyCases.length + permStructCases.length + classCases.length + transportCases.length + erasedPhantomCases.length + bindCases.length + returnedResultCases.length + depTupleCases.length + placeProofCases.length + dropDefCases.length + listCases.length + propCases.length + arrayLengthCases.length + boundCases.length + seqCases.length + replaceCases.length + unionCases.length + appliedCases.length + closedCases.length + conditionCases.length + repeatedVariantCases.length then 0 else 1)
