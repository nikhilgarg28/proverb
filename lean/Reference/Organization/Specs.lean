import Lean.Data.Json

/-! RFC 0051, module specs (chapter 51). A module written as `spec mod m` and
`impl mod m` is the module obtained by merging the two blocks; the rules here
only reject. This file decides, for one module with a spec, which rules a
program breaks, from a description of its two blocks after name resolution.

The description is what a reader of the source can see without types: what
each block declares, what each name written in the spec outside function
bodies resolves to, where each `unfold!` points, and what is written inside
the implementation that could reach other modules. Restated signatures are
compared here, after resolution, by the relation of `mod.spec.restate`.

The source generator of the differential test writes a program from the same
description, so the compiler's verdict on that program and this file's
verdict on the description must agree. -/
namespace Reference.Organization.Specs
open Lean

/-- Where a declaration is written, as seen from the spec being checked.
`impl` is anywhere textually inside the `impl mod` of this module or of a
module whose spec encloses this one, at any depth (`mod.spec.closed`). A
restated function or struct is declared by its spec, so its target is
`spec`. -/
inductive Origin where
  | spec
  | impl
  | outside
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- A type or a logical expression after resolution. -/
inductive Term where
  | decl (target : String)
  | bound (name : String)
  | app (head : Term) (args : List Term)
  /-- `unfold!(f(args))`, expanded when signatures are compared -/
  | unfold (fn : String) (args : List Term)
  | lit (text : String)
  deriving BEq, Repr, FromJson, ToJson, Inhabited

structure Param where
  name : String
  mode : String := ""
  ty : Term
  deriving BEq, Repr, FromJson, ToJson, Inhabited

structure Entry where
  name : Option String := none
  prop : Term
  deriving BEq, Repr, FromJson, ToJson, Inhabited

structure Generic where
  name : String
  bounds : List Term := []
  /-- the default written after `=` -/
  default : Option Term := none
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- A resolved function signature. -/
structure Sig where
  kind : String := "fn"
  trusted : Option String := none
  ext : Bool := false
  generics : List Generic := []
  params : List Param := []
  results : List Param := []
  needs : List Entry := []
  gives : List Entry := []
  wheres : List Term := []
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- A transparent alias or a logic body that `unfold!` opens, for comparing
restated signatures. Parameters are bound names. -/
structure Definition where
  name : String
  params : List String := []
  body : Term
  deriving BEq, Repr, FromJson, ToJson, Inhabited

inductive Block where
  | spec
  | impl
  deriving BEq, Repr, FromJson, ToJson, Inhabited

inductive Kind where
  | function
  | struct
  /-- every other declaration: always complete (`mod.spec.items`) -/
  | other
  deriving BEq, Repr, FromJson, ToJson, Inhabited

structure Field where
  name : String
  ty : Term
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- A declaration written directly in one of the two blocks. -/
structure Item where
  name : String
  kind : Kind
  block : Block
  /-- a visibility is written on it, on one of its fields, or on a member of
  an `impl` written directly in the block -/
  visibility : Bool := false
  sig : Option Sig := none
  /-- a function with a body; a struct whose field list does not end in `..` -/
  complete : Bool := true
  fields : List Field := []
  /-- `extern struct` -/
  ext : Bool := false
  /-- derives and classes written on it -/
  attributes : List String := []
  /-- a struct's generic parameters, with their classes, bounds and defaults -/
  generics : List Generic := []
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- A name written in the spec outside a function body (`mod.spec.closed`). -/
structure Reference where
  name : String
  target : Origin
  /-- a member found through a trait that only an implementation imports -/
  traitImportedInImpl : Bool := false
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- An `unfold!` written in the spec (`mod.spec.final`). -/
structure Unfold where
  fn : String
  /-- inside the body of a function that is not a logic function -/
  inRuntimeBody : Bool := false
  /-- where the opened function's body is written -/
  body : Origin
  /-- the opened body, written in a spec, names a declaration inside an
  implementation -/
  bodyNamesImpl : Bool := false
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- Something written anywhere inside the implementation that could be used
outside the module (`mod.spec.private`). `declared` says a spec declares it. -/
inductive Added where
  | traitImpl (trait : String) (traitOrigin : Origin) (headOrigin : Origin) (declared : Bool)
  | inherent (member : String) (typeOrigin : Origin) (wide : Bool) (declared : Bool)
  | trusted (fn : String) (declared : Bool)
  | cImport
  | pubExtern (name : String)
  | specMod (name : String)
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- A member of an `impl`: open (`;`) or with its body. -/
structure Member where
  name : String
  isOpen : Bool := false
  sig : Option Sig := none
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- An `impl` the spec declares, and the block of the implementation that
restates it, if one is written (`mod.spec.restate`). -/
structure DeclaredImpl where
  head : String
  isTrait : Bool := true
  members : List Member := []
  /-- the members the restating block writes; none: no such block -/
  restated : Option (List Member) := none
  /-- associated types the restating block writes -/
  restatedTypes : List String := []
  deriving BEq, Repr, FromJson, ToJson, Inhabited

/-- One module that has a `spec mod`, as the two blocks write it. -/
structure Module where
  name : String
  /-- a module of the standard library -/
  std : Bool := false
  /-- active `spec mod` blocks of this name in the parent -/
  specs : Nat := 1
  /-- active `impl mod` blocks of this name in the parent -/
  impls : Nat := 1
  implVisibility : Bool := false
  sameFile : Bool := false
  /-- a plain `mod` or `impl mod` written in the spec -/
  plainChildInSpec : Bool := false
  items : List Item := []
  /-- nested specs with an open item that the implementation does not
  complete with an `impl mod` -/
  nestedMissing : List String := []
  refs : List Reference := []
  unfolds : List Unfold := []
  added : List Added := []
  definitions : List Definition := []
  declaredImpls : List DeclaredImpl := []
  deriving Repr, FromJson, ToJson, Inhabited

/-- A broken rule, at a declaration or a name. -/
structure Violation where
  rule : String
  at_ : String
  deriving BEq, Repr, Inhabited

instance : ToJson Violation where
  toJson v := Json.arr #[Json.str v.rule, Json.str v.at_]

/-- In std, a function of the spec that is marked `trusted` is complete
without a body (`mod.spec.items`, `mod.std.trusted`). -/
def Module.trustedComplete (m : Module) : Module :=
  let trusted (sig : Option Sig) := m.std && (sig.bind (·.trusted)).isSome
  { m with
    items := m.items.map fun i =>
      if i.block == .spec && trusted i.sig then { i with complete := true } else i
    declaredImpls := m.declaredImpls.map fun d =>
      { d with members := d.members.map fun s =>
          if trusted s.sig then { s with isOpen := false } else s } }

/-! ## Restating (`mod.spec.restate`) -/

/-- Substitute terms for bound names. -/
partial def Term.subst (σ : List (String × Term)) : Term → Term
  | .bound n => (σ.lookup n).getD (.bound n)
  | .app h args => .app (h.subst σ) (args.map (·.subst σ))
  | .unfold f args => .unfold f (args.map (·.subst σ))
  | t => t

/-- Replace a written `unfold!` by the body it opens (one layer, RFC 0046),
and an alias by its target. -/
partial def Term.expand (defs : List Definition) : Term → Term
  | .unfold f args =>
    match defs.find? (·.name == f) with
    | some d => d.body.subst (d.params.zip (args.map (·.expand defs)))
    | none => .unfold f (args.map (·.expand defs))
  | .decl d =>
    match defs.find? (fun x => x.name == d && x.params.isEmpty) with
    | some x => x.body.expand defs
    | none => .decl d
  | .app h args => .app (h.expand defs) (args.map (·.expand defs))
  | t => t

/-- Rename the binders of a signature to their positions. -/
partial def Term.rename (σ : List (String × String)) : Term → Term
  | .bound n => .bound ((σ.lookup n).getD n)
  | .app h args => .app (h.rename σ) (args.map (·.rename σ))
  | .unfold f args => .unfold f (args.map (·.rename σ))
  | t => t

def Sig.binders (s : Sig) : List String :=
  s.generics.map (·.name) ++ s.params.map (·.name) ++ s.results.map (·.name) ++
    (s.needs ++ s.gives).filterMap (·.name)

/-- The signature with binders numbered and every written `unfold!` and alias
expanded. Entry names are kept: the restated entries have the same names. -/
def Sig.normal (defs : List Definition) (s : Sig) : Sig :=
  let σ := s.binders.zipIdx.map fun (n, i) => (n, s!"#{i}")
  let t := fun (x : Term) => (x.expand defs).rename σ
  { s with
    generics := s.generics.map fun g =>
      { name := "", bounds := g.bounds.map t, default := g.default.map t }
    params := s.params.map fun p => { p with name := "", ty := t p.ty }
    results := s.results.map fun p => { p with name := "", ty := t p.ty }
    needs := s.needs.map fun e => { e with prop := t e.prop }
    gives := s.gives.map fun e => { e with prop := t e.prop }
    wheres := s.wheres.map t }

def restates (defs : List Definition) (spec impl : Sig) : Bool :=
  spec.normal defs == impl.normal defs

/-! ## The rules -/

def violations (m : Module) : List Violation := Id.run do
  let m := m.trustedComplete
  let mut out : List Violation := []
  let v := fun (rule at_ : String) => Violation.mk rule at_
  -- mod.spec: one spec, at most one implementation, none without a spec
  if m.specs == 0 && m.impls > 0 then
    return [v "mod.spec" m.name]
  if m.impls > 1 then out := out ++ [v "mod.spec" m.name]
  -- mod.spec.syntax
  if m.implVisibility then out := out ++ [v "mod.spec.syntax" m.name]
  if m.sameFile then out := out ++ [v "mod.spec.syntax" m.name]
  if m.plainChildInSpec then out := out ++ [v "mod.spec.items" m.name]
  let specItems := m.items.filter (·.block == .spec)
  let implItems := m.items.filter (·.block == .impl)
  for i in specItems do
    if i.kind == .struct && i.ext && !i.complete then
      out := out ++ [v "mod.spec.items" i.name]
  -- mod.spec.closed
  for r in m.refs do
    if r.target == .impl || r.traitImportedInImpl then
      out := out ++ [v "mod.spec.closed" r.name]
  -- mod.spec.final: the limit on `unfold!`
  for u in m.unfolds do
    if !u.inRuntimeBody && (u.body == .impl || u.bodyNamesImpl) then
      out := out ++ [v "mod.spec.final" u.fn]
  -- an implementation writes no visibility (mod.spec.restate)
  for i in implItems do
    if i.visibility then out := out ++ [v "mod.spec.restate" i.name]
  for i in implItems do
    match specItems.find? (fun s => s.name == i.name) with
    | none => pure ()
    | some s =>
      if s.complete || s.kind != i.kind then
        -- mod.spec.final: a complete item is written once
        out := out ++ [v "mod.spec.final" i.name]
      else match s.kind, s.sig, i.sig with
        | .function, some a, some b =>
          if !restates m.definitions a b then out := out ++ [v "mod.spec.restate" i.name]
        | .struct, _, _ =>
          -- the same generic parameters, up to their names, then the
          -- listed fields first
          let header : Item → Sig := fun x =>
            { generics := x.generics, params := x.fields.map (fun f => Param.mk f.name "" f.ty) }
          let (a, b) := ((header s).normal m.definitions, (header i).normal m.definitions)
          let listed := a.params
          let prefixOk := listed.length <= b.params.length &&
            (b.params.take listed.length) == listed
          let names := s.fields.map (·.name) == (i.fields.take s.fields.length).map (·.name)
          if a.generics != b.generics || !prefixOk || !names || !i.attributes.isEmpty then
            out := out ++ [v "mod.spec.fields" i.name]
        | _, _, _ => pure ()
  -- declared `impl`s and the blocks that restate them
  for d in m.declaredImpls do
    let written := d.restated.getD []
    for w in written do
      match d.members.find? (·.name == w.name) with
      | none =>
        -- a trait member the declared `impl` leaves to the default
        if d.isTrait then out := out ++ [v "mod.spec.restate" w.name]
      | some s =>
        if !s.isOpen then out := out ++ [v "mod.spec.final" w.name]
        else match s.sig, w.sig with
          | some a, some b =>
            if !restates m.definitions a b then out := out ++ [v "mod.spec.restate" w.name]
          | _, _ => pure ()
    for t in d.restatedTypes do
      out := out ++ [v "mod.spec.restate" t]
    if m.impls > 0 then
      for s in d.members do
        if s.isOpen && !written.any (·.name == s.name) then
          out := out ++ [v "mod.spec.complete" s.name]
  -- mod.spec.private
  for a in m.added do
    match a with
    | .traitImpl t traitOrigin headOrigin declared =>
      if !declared && traitOrigin != .impl && headOrigin != .impl then
        out := out ++ [v "mod.spec.private" t]
    | .inherent member typeOrigin wide declared =>
      if !declared && typeOrigin != .impl && wide then
        out := out ++ [v "mod.spec.private" member]
    | .trusted f declared =>
      if !declared then out := out ++ [v "mod.spec.private" f]
    | .cImport => out := out ++ [v "mod.spec.private" "use"]
    | .pubExtern n => out := out ++ [v "mod.spec.private" n]
    | .specMod n => out := out ++ [v "mod.spec.private" n]
  -- mod.spec.complete: with an implementation, every open item is completed
  if m.impls > 0 then
    for s in specItems do
      if !s.complete && !implItems.any (fun i => i.name == s.name && i.kind == s.kind) then
        out := out ++ [v "mod.spec.complete" s.name]
    for n in m.nestedMissing do
      out := out ++ [v "mod.spec.complete" n]
  return out

/-- A module whose spec has an open item and which has no implementation is
incomplete: checking succeeds and reports it (`mod.spec.complete`). -/
def incomplete (m : Module) : Bool :=
  let m := m.trustedComplete
  m.impls == 0 && m.specs > 0 &&
    (m.items.any (fun i => i.block == .spec && !i.complete) ||
      m.declaredImpls.any (·.members.any (·.isOpen)))

/-! ## Examples, from `litmus-packages/module-specs` -/

private def u32 : Term := .decl "u32"
private def next : Sig :=
  { params := [⟨"x", "", u32⟩], results := [⟨"r", "", u32⟩],
    needs := [⟨none, .app (.decl "<") [.bound "x", .lit "100"]⟩],
    gives := [⟨none, .app (.decl "===") [.bound "r", .app (.decl "+") [.bound "x", .lit "1"]]⟩] }
private def arith (impl : Sig := next) : Module :=
  { name := "arith",
    items := [{ name := "next", kind := .function, block := .spec, sig := next, complete := false },
              { name := "next", kind := .function, block := .impl, sig := impl }] }

-- pair.accept
#guard violations (arith) == []
-- renamed-binders.accept: parameters and results renamed consistently
#guard violations (arith { next with
  params := [⟨"y", "", u32⟩], results := [⟨"s", "", u32⟩],
  needs := [⟨none, .app (.decl "<") [.bound "y", .lit "100"]⟩],
  gives := [⟨none, .app (.decl "===") [.bound "s", .app (.decl "+") [.bound "y", .lit "1"]]⟩] }) == []
-- contract-weaker.reject: `x <= 99` is not `x < 100`
#guard violations (arith { next with
  needs := [⟨none, .app (.decl "<=") [.bound "x", .lit "99"]⟩] }) ==
  [⟨"mod.spec.restate", "next"⟩]
-- trusted-in-implementation.reject and trusted-mark-missing.reject
#guard violations (arith { next with trusted := some "believe me" }) ==
  [⟨"mod.spec.restate", "next"⟩]
-- impl-without-spec.reject
#guard violations { name := "arith", specs := 0 } == [⟨"mod.spec", "arith"⟩]
-- two-implementations.reject
#guard violations { arith with impls := 2 } == [⟨"mod.spec", "arith"⟩]
-- client-before-implementation.accept: incomplete, reported, not an error
#guard violations { arith with impls := 0, items := arith.items.take 1 } == []
#guard incomplete { arith with impls := 0, items := arith.items.take 1 }
-- missing-implementation.reject
#guard violations { arith with items := arith.items.take 1 } == [⟨"mod.spec.complete", "next"⟩]
-- body-written-again.reject
#guard violations { name := "m", items := [
  { name := "f", kind := .function, block := .spec, sig := next },
  { name := "f", kind := .function, block := .impl, sig := next }] } ==
  [⟨"mod.spec.final", "f"⟩]
-- an `unfold!` in a restated signature is expanded before comparing
#guard restates [⟨"small", ["n"], .app (.decl "<") [.bound "n", .lit "100"]⟩]
  { params := [⟨"x", "", u32⟩], needs := [⟨none, .unfold "small" [.bound "x"]⟩] }
  { params := [⟨"y", "", u32⟩], needs := [⟨none, .app (.decl "<") [.bound "y", .lit "100"]⟩] }
-- hidden-fields.accept and listed-field-type-differs.reject
private def ring (implFields : List Field) (attrs : List String := []) : Module :=
  { name := "ring", items := [
    { name := "Stats", kind := .struct, block := .spec, complete := false,
      fields := [⟨"pushes", .decl "u64"⟩] },
    { name := "Stats", kind := .struct, block := .impl, attributes := attrs,
      fields := implFields }] }
#guard violations (ring [⟨"pushes", .decl "u64"⟩, ⟨"dropped", .decl "u64"⟩]) == []
#guard violations (ring [⟨"pushes", .decl "u32"⟩, ⟨"dropped", .decl "u64"⟩]) ==
  [⟨"mod.spec.fields", "Stats"⟩]
#guard violations (ring [⟨"pushes", .decl "u64"⟩] ["Copy"]) == [⟨"mod.spec.fields", "Stats"⟩]
-- implementation-shadows-spec-name.reject, member-lookup-through-implementation-import.reject
#guard violations { name := "m", refs := [⟨"Option", .impl, false⟩] } ==
  [⟨"mod.spec.closed", "Option"⟩]
#guard violations { name := "m", refs := [⟨"rank", .outside, true⟩] } ==
  [⟨"mod.spec.closed", "rank"⟩]
-- unfold-through-spec-body.reject, unfold-exports-implementation-name.reject,
-- and a runtime body in a spec may open what it likes
#guard violations { name := "m", unfolds := [⟨"a", false, .impl, false⟩] } ==
  [⟨"mod.spec.final", "a"⟩]
#guard violations { name := "m", unfolds := [⟨"limit", false, .spec, true⟩] } ==
  [⟨"mod.spec.final", "limit"⟩]
#guard violations { name := "m", unfolds := [⟨"small", true, .impl, false⟩] } == []
-- public-trait-for-private-type.accept, private-type-inside-head.reject,
-- private-spec-trait-impl-undeclared.reject, public-method-on-other-type.reject
#guard violations { name := "m", added := [.traitImpl "Tag" .spec .impl false] } == []
#guard violations { name := "m", added := [.traitImpl "Tag" .spec .outside false] } ==
  [⟨"mod.spec.private", "Tag"⟩]
#guard violations { name := "m", added := [.traitImpl "Rep" .spec .outside false] } ==
  [⟨"mod.spec.private", "Rep"⟩]
#guard violations { name := "m", added := [.traitImpl "Rank" .impl .spec false] } == []
#guard violations { name := "b", added := [.inherent "len" .outside true false] } ==
  [⟨"mod.spec.private", "len"⟩]
#guard violations { name := "b", added := [.inherent "len" .outside false false] } == []
-- extern-private.accept is not added surface; public-extern-in-child-module.reject is
#guard violations { name := "m", added := [.pubExtern "Pkt", .cImport, .trusted "z" false,
  .trusted "y" true] } ==
  [⟨"mod.spec.private", "Pkt"⟩, ⟨"mod.spec.private", "use"⟩, ⟨"mod.spec.private", "z"⟩]
-- extern-struct-open.reject
#guard violations { name := "m", impls := 0, items := [
  { name := "Header", kind := .struct, block := .spec, ext := true, complete := false }] } ==
  [⟨"mod.spec.items", "Header"⟩]

-- declared impls: items.accept, unlisted-default-supplied.reject,
-- restating-block-associated-type.reject, complete-member-written-again.reject,
-- open-member-missing.reject, inherent-impl.accept
private def area : Sig := { params := [⟨"self", "&", .decl "Self"⟩], results := [⟨"r", "", u32⟩] }
private def shapes (restated : Option (List Member)) (types : List String := [])
    (isTrait : Bool := true) : Module :=
  let d : DeclaredImpl :=
    { head := "impl Area for Square", isTrait := isTrait,
      members := [⟨"area", true, some area⟩, ⟨"half", false, some area⟩],
      restated := restated, restatedTypes := types }
  { name := "shapes", declaredImpls := [d] }
#guard violations (shapes (some [⟨"area", false, some area⟩])) == []
#guard violations (shapes (some [⟨"area", false, some area⟩, ⟨"double", false, some area⟩])) ==
  [⟨"mod.spec.restate", "double"⟩]
#guard violations (shapes (some [⟨"area", false, some area⟩, ⟨"double", false, some area⟩]) [] false) == []
#guard violations (shapes (some [⟨"area", false, some area⟩]) ["Out"]) == [⟨"mod.spec.restate", "Out"⟩]
#guard violations (shapes (some [⟨"area", false, some area⟩, ⟨"half", false, some area⟩])) ==
  [⟨"mod.spec.final", "half"⟩]
#guard violations (shapes none) == [⟨"mod.spec.complete", "area"⟩]
#guard violations (shapes (some [⟨"area", false, some { area with results := [⟨"r", "", .decl "u64"⟩] }⟩])) ==
  [⟨"mod.spec.restate", "area"⟩]
#guard incomplete { (shapes none) with impls := 0 }

/-! In std, a trusted declaration of the spec needs no body and is not
written again. Elsewhere it is open. -/
private def assumed (std : Bool) : Module :=
  { name := "assumed", std,
    items := [{ name := "next", kind := .function, block := .spec, complete := false,
                sig := some { next with trusted := some "believe me" } }] }
#guard violations (assumed true) == []
#guard violations (assumed false) == [⟨"mod.spec.complete", "next"⟩]
#guard violations { assumed true with
  items := (assumed true).items ++ (assumed true).items.map ({ · with block := .impl }) } ==
  [⟨"mod.spec.final", "next"⟩]
#guard !incomplete { assumed true with impls := 0 }

/-! ## The differential test's query -/

def answer (m : Module) : Json :=
  Json.mkObj [("violations", toJson (violations m)), ("incomplete", toJson (incomplete m))]

end Reference.Organization.Specs
