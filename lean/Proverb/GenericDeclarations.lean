import Proverb.GenericCalls

namespace Proverb.Generics

private def unique (description : String) (names : List String) : Except String Unit := do
  if names.eraseDups.length != names.length then throw s!"duplicate {description}"

def traitApplication (t : TraitDecl) : TraitApplication := {
  name := t.name
  receiver := .param "Self"
  types := t.parameters.map (fun a => .param a.name)
  indices := t.indices.map Term.var }

def traitParameters (t : TraitDecl) : List TypeParameter :=
  {name := "Self",discard := false,send := t.send} :: t.parameters

def traitScope (t : TraitDecl) : Scope := {
  parameters := traitParameters t
  bounds := traitApplication t :: t.bounds }

def implScope (d : ImplDecl) : Scope := {
  parameters := d.parameters
  bounds := d.bounds
  equalities := d.equalities }

def memberScope (parent : Scope) (m : GenericFnDecl) : Scope := {
  parent with
  parameters := parent.parameters ++ m.parameters
  bounds := parent.bounds ++ m.bounds
  equalities := parent.equalities ++ m.equalities }

def memberAt (t : TraitDecl) (a : TraitApplication) (m : GenericFnDecl) : GenericFnDecl :=
  let ts := ("Self",a.receiver) :: ((t.parameters.map (·.name)).zip a.types)
  let ls := t.indices.zip a.indices
  substituteParent ts ls m

private def functionBinders (f : FnDecl) : List String :=
  f.lparams ++ f.lresults ++ f.params.map (·.name) ++
    f.needs.map (·.name) ++ f.gives.map (·.1)

private def signatureNames (f : FnDecl) : List String :=
  functionBinders f ++ (f.params ++ f.needs).map (fun p => "final " ++ p.name)

private def parameterShape (p : Param) : Mode × Ty := (p.mode,p.ty)

private def typedContract (f : FnDecl) :=
  f.typedPostcondition.map fun post => (post.models,post.evidence,post.requirement,post.condition)

/-- G2 compares the declared contract, not an implication between contracts.
Only declaration substitution, associated normalization, and consistent binder
renaming are performed. The body is checked separately. -/
def exactSignature (p : Program) (parent : Scope) (expected actual : GenericFnDecl) : Except String Unit := do
  let e := expected.definition
  let a := actual.definition
  if e.permissionStep != a.permissionStep then
    throw "member implementation changes the trait member's execution mode"
  if expected.logical != actual.logical ||
      expected.parameters.length != actual.parameters.length ||
      (expected.parameters.map fun x => (x.copy,x.discard,x.send)) !=
        (actual.parameters.map fun x => (x.copy,x.discard,x.send)) ||
      e.params.length != a.params.length || e.needs.length != a.needs.length ||
      e.gives.length != a.gives.length || e.lparams.length != a.lparams.length ||
      e.lresults.length != a.lresults.length then
    throw "member signature has different parameters, modes, classes or logical results"
  let ts := (expected.parameters.map (·.name)).zip (actual.parameters.map fun x => Ty.param x.name)
  let ls := (signatureNames e).zip ((signatureNames a).map Term.var)
  let scope := memberScope parent actual
  let e ← normalizeSignature p scope (substFn ts ls e)
  let a ← normalizeSignature p scope a
  let eb := expected.bounds.map (substApplication ts ls)
  let ee := expected.equalities.map fun (x,y) => (subst ts ls x,subst ts ls y)
  if e.params.map parameterShape != a.params.map parameterShape ||
      e.needs.map parameterShape != a.needs.map parameterShape ||
      e.gives.map (·.2) != a.gives.map (·.2) || e.ret != a.ret ||
      e.retMode != a.retMode || e.needsP != a.needsP || e.givesP != a.givesP ||
      eb != actual.bounds || ee != actual.equalities || e.linkage != a.linkage ||
      typedContract e != typedContract a then
    throw "member signature must exactly match the trait declaration after substitution and renaming"

private def checkNames (parent : Scope) (m : GenericFnDecl) : Except String Unit := do
  unique "type parameter" (parent.parameters.map (·.name) ++ m.parameters.map (·.name))
  unique "function binder" ("result" :: signatureNames m.definition)

def checkSignature (p : Program) (s : Scope) (f : FnDecl) : Except String Unit := do
  for a in f.params ++ f.needs do wellFormed p s a.ty
  wellFormed p s f.ret
  for (_,t) in f.gives do wellFormed p s t

private def checkMember (p : Program) (parent : Scope) (m : GenericFnDecl) : Except String Unit := do
  checkNames parent m
  let s := memberScope parent m
  for b in m.bounds do applicationWellFormed p s b
  for (a,b) in m.equalities do
    wellFormed p s a
    wellFormed p s b
  checkSignature p s m.definition

/-- Resolved target identity always carries a supported concrete width,
including in ordinary signatures and unused stored fields. -/
partial def checkTargetWidth : Ty → Except String Unit
  | .targetInt w _ => if [32,64].contains w then pure () else throw "unsupported resolved pointer width"
  | .apply _ ts _ => ts.forM checkTargetWidth
  | .assoc _ self ts _ _ _ => checkTargetWidth self *> ts.forM checkTargetWidth
  | .ptr t | .array t _ | .slice t => checkTargetWidth t
  | .fnPtr ps r => (ps.map Prod.snd).forM checkTargetWidth *> checkTargetWidth r
  | .externFn ps r => (ps.map Prod.snd).forM checkTargetWidth *> checkTargetWidth r
  | _ => pure ()

/-- This pass validates all declarations, including unused implementations.
Bodies and logical totality are separate passes; none is accepted merely
because this pass establishes a dictionary's shape. Without `definedClasses`
it leaves out whether what types hold meets its declarations, and whether an
implementation's types have the classes their trait asks for: a type may lead
back to the declaration that holds it, and the question is then asked with the
rest of the declarations in place. -/
def checkDeclarations (p : Program) (definedClasses := true) : Except String Unit := do
  for f in p.fns do
    for t in f.ret :: ((f.params ++ f.needs).map (·.ty) ++ f.gives.map (·.2)) do checkTargetWidth t
  for d in p.structs do
    for (_,t) in d.fields do checkTargetWidth t
  for d in p.enums do
    for (_,ts) in d.variants do ts.forM checkTargetWidth
  for d in p.statics do checkTargetWidth d.ty
  unique "function declaration" (p.fns.map (·.name) ++ p.genericFns.map (·.definition.name))
  unique "type declaration" (p.structs.map (·.name) ++ p.enums.map (·.name) ++
    p.genericStructs.map (·.definition.name) ++ p.genericEnums.map (·.definition.name) ++
    p.genericPermissions.map (·.name))
  for d in p.genericPermissions do
    if (p.perms.lookup d.name).isSome then
      throw s!"duplicate permission type declaration: {d.name}"
    unique "permission type parameter" (d.parameters.map (·.name))
    unique "permission logical parameter" d.indices
    let scope : Scope := {parameters := d.parameters,bounds := d.bounds}
    for b in d.bounds do applicationWellFormed p scope b
  unless p.genericPermissions.isEmpty do
    let check scope ty := normalize p scope ty >>= checkRuntimeType p
    for d in p.structs do
      for (_,ty) in d.fields do check {} ty
    for d in p.enums do
      for (_,fields) in d.variants do fields.forM (check {})
    for d in p.statics do check {} d.ty
    for d in p.genericStructs do
      for (_,ty) in d.definition.fields do check {parameters := d.parameters, bounds := d.bounds} ty
    for d in p.genericEnums do
      for (_,fields) in d.definition.variants do
        fields.forM (check {parameters := d.parameters, bounds := d.bounds})
  unique "trait declaration" (p.traits.map (·.name))
  unique "implementation declaration" (p.impls.map (·.name))
  for f in p.genericFns do checkMember p {} f
  for d in p.genericStructs do
    unique "struct type parameter" (d.parameters.map (·.name))
    unique "struct logical parameter" d.indices
    unique "struct field" (d.definition.fields.map (·.1))
    let s : Scope := {parameters := d.parameters,bounds := d.bounds}
    for b in d.bounds do applicationWellFormed p s b
    if definedClasses then
      for (_,t) in d.definition.fields do wellFormed p s t
  for d in p.genericEnums do
    unique "enum type parameter" (d.parameters.map (·.name))
    unique "enum logical parameter" d.indices
    unique "enum variant" (d.definition.variants.map (·.1))
    let s : Scope := {parameters := d.parameters,bounds := d.bounds}
    for b in d.bounds do applicationWellFormed p s b
    if definedClasses then
      for (_,ts) in d.definition.variants do
        for t in ts do wellFormed p s t
  for t in p.traits do
    unique "trait type parameter" ((traitParameters t).map (·.name))
    unique "trait logical parameter" t.indices
    unique "associated declaration" (t.associated.map (·.name))
    unique "trait member" (t.members.map (·.definition.name))
    for a in t.associated do
      unique "associated logical parameter" (t.indices ++ a.indices)
      for b in a.bounds do applicationWellFormed p (traitScope t) b
    for b in t.bounds do applicationWellFormed p (traitScope t) b
    for m in t.members do checkMember p (traitScope t) m
  for d in p.impls do
    if let .param _ := d.application.receiver then
      throw s!"{d.name}: a general blanket implementation is not permitted"
    let some t := p.traits.find? (·.name == d.application.name) |
      throw s!"{d.name}: unknown trait {d.application.name}"
    unique "implementation type parameter" (d.parameters.map (·.name))
    unique "implementation logical parameter" d.indices
    unique "associated definition" (d.associated.map (·.name))
    unique "implementation member" (d.members.map (·.definition.name))
    if d.application.types.length != t.parameters.length ||
        d.application.indices.length != t.indices.length then
      throw s!"{d.name}: trait application has the wrong argument count"
    applicationWellFormed p (implScope d) d.application
    for b in d.bounds do applicationWellFormed p (implScope d) b
    let ts := ("Self",d.application.receiver) :: ((t.parameters.map (·.name)).zip d.application.types)
    let ls := t.indices.zip d.application.indices
    for b in t.bounds do discard <| evidence p (implScope d) (substApplication ts ls b)
    if d.associated.length != t.associated.length then
      throw s!"{d.name}: associated definitions do not match the trait"
    for a in t.associated do
      let some value := d.associated.find? (·.name == a.name) |
        throw s!"{d.name}: missing associated definition {a.name}"
      if value.indices.length != a.indices.length then
        throw s!"{d.name}::{a.name}: wrong logical parameter count"
      unique "associated logical parameter" (d.indices ++ value.indices)
      wellFormed p (implScope d) value.value
      if definedClasses && (a.copy || a.discard) then
        let c ← classes p (implScope d) [] value.value
        if a.copy && !c.copy then throw s!"{d.name}::{a.name}: Copy is required"
        if a.discard && !c.discard then throw s!"{d.name}::{a.name}: Discard is required"
      if a.send then requireSend p (implScope d) s!"{d.name}::{a.name}" value.value
      let ownArgs := value.indices.map Term.var
      let projection := Ty.assoc t.name d.application.receiver d.application.types
        d.application.indices a.name ownArgs
      for b in a.bounds do
        let b := substApplication ts (a.indices.zip ownArgs ++ ls) b
        let b := {
          b with
          receiver := replaceType projection value.value b.receiver
          types := b.types.map (replaceType projection value.value)}
        discard <| evidence p (implScope d) b
    for m in d.members do
      checkMember p (implScope d) m
      let some expected := t.members.find? (·.definition.name == m.definition.name) |
        throw s!"{d.name}: unknown trait member {m.definition.name}"
      exactSignature p (implScope d) (memberAt t d.application expected) m
      if m.definition.body.isNone then throw s!"{d.name}: an implementation member needs a checked body"
    for m in t.members do
      if m.definition.body.isNone && !(d.members.any (·.definition.name == m.definition.name)) then
        throw s!"{d.name}: missing required member {m.definition.name}"

private def signature (x : String) : GenericFnDecl := {
  definition := {
    name := "test"
    params := [{name := x,mode := .shr,ty := .int 32}]
    needsP := [Term.mk2 "lt" (.var x) (.nat 12)]
    givesP := [Term.mk2 "eq" (.var "result") (.var x)]
    ret := .int 32 } }

#guard (exactSignature {} {} (signature "x") (signature "renamed")).isOk
#guard !(exactSignature {} {} (signature "x")
  {signature "x" with definition := {(signature "x").definition with needsP := []}}).isOk
#guard !(exactSignature {} {} (signature "x")
  {signature "x" with definition := {(signature "x").definition with givesP := []}}).isOk
#guard !(exactSignature {} {} (signature "x")
  {signature "x" with definition := {(signature "x").definition with
    params := [{name := "x",mode := .val,ty := .int 32}]}}).isOk

end Proverb.Generics
