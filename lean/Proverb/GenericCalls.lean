import Proverb.GenericEnvironment

namespace Proverb.Generics

structure ResolvedCall where
  signature : FnDecl
  /-- Declaration selected for execution; never inferred from an expected result. -/
  implementation : String
  typeArguments : List Ty := []
  logicalArguments : List Term := []
  logical : Bool := false
  deriving Inhabited

def normalizeSignature (p : Program) (s : Scope) (f : FnDecl) : Except String FnDecl := do
  let params ← f.params.mapM fun a => do return {a with ty := ← normalize p s a.ty}
  let needs ← f.needs.mapM fun a => do return {a with ty := ← normalize p s a.ty}
  let gives ← f.gives.mapM fun (n,t) => do return (n,← normalize p s t)
  let ret ← normalize p s f.ret
  unless p.genericPermissions.isEmpty do
    for ty in ret :: ((params ++ needs).map (·.ty) ++ gives.map (·.2)) do
      checkRuntimeType p ty
  return {f with params,needs,gives,ret}

def instantiate (p : Program) (s : Scope) (f : GenericFnDecl)
    (args : List Ty) (indices : List Term) : Except String FnDecl := do
  let f := freshSignature f
    (s.parameters.map (·.name) ++ args.flatMap typeVariables)
    (indices.flatMap termVariables ++ args.flatMap indexVariables)
  for t in args do
    wellFormed p s t
    unless p.genericPermissions.isEmpty || f.logical || f.definition.permissionStep do
      checkRuntimeType p (← normalize p s t)
  let ts ← checkArguments p s f.parameters args
  if indices.length != f.definition.lparams.length then throw s!"{f.definition.name}: wrong logical argument count"
  let ls := f.definition.lparams.zip indices
  for bound in f.bounds do
    discard <| evidence p s (substApplication ts ls bound)
  for (a,b) in f.equalities do
    if (← normalize p s (subst ts ls a)) != (← normalize p s (subst ts ls b)) then
      throw s!"{f.definition.name}: an associated type equality is not established"
  normalizeSignature p s (substFn ts ls f.definition)

def resolveCall (p : Program) (s : Scope) : CallTarget → Except String ResolvedCall
  | .function name types indices => do
    let some f := p.genericFns.find? (·.definition.name == name) |
      throw s!"unknown generic function {name}"
    let signature ← instantiate p s f types indices
    return {
      signature
      implementation := name
      typeArguments := types
      logicalArguments := indices
      logical := f.logical}
  | .member app name types indices => do
    applicationWellFormed p s app
    let some traitDecl := p.traits.find? (·.name == app.name) | throw s!"unknown trait {app.name}"
    let traitArgs ← checkArguments p s traitDecl.parameters app.types
    if app.indices.length != traitDecl.indices.length then throw s!"{app.name}: wrong logical argument count"
    let some member := traitDecl.members.find? (·.definition.name == name) |
      throw s!"trait {app.name} has no member {name}"
    unless p.genericPermissions.isEmpty || member.logical || member.definition.permissionStep do
      for ty in app.receiver :: app.types do checkRuntimeType p (← normalize p s ty)
    let ts := ("Self",app.receiver) :: traitArgs
    let ls := traitDecl.indices.zip app.indices
    let method := substituteParent ts ls member
    let signature ← instantiate p s method types indices
    match ← evidence p s app with
    | .bound => return {
        signature
        implementation := app.name ++ "::" ++ name
        typeArguments := app.receiver :: app.types ++ types
        logicalArguments := app.indices ++ indices
        logical := member.logical }

    | .implementation selected =>
      let impl := selected.implementation
      let own := impl.members.find? (·.definition.name == name)
      if own.isNone && member.definition.body.isNone then
        throw s!"{impl.name}: missing member {name}"
      return {
        signature
        implementation := impl.name ++ "::" ++ name
        typeArguments := impl.parameters.map (fun x =>
          (selected.substitution.types.lookup x.name).getD (.param x.name)) ++ types
        logicalArguments := impl.indices.map (fun x =>
          (selected.substitution.indices.lookup x).getD (.var x)) ++ indices
        logical := member.logical }

/-- Interpreter instantiation of a previously checked declaration. The model
keeps type arguments for dispatch; this is not the development backend ABI. -/
def runtimeDefinition (p : Program) (target : CallTarget) : Except String FnDecl := do
  match target with
  | .function name types indices =>
    let some f := p.genericFns.find? (·.definition.name == name) |
      throw s!"unknown generic function {name}"
    if f.logical then throw "logical functions have no runtime entry"
    return substFn ((f.parameters.map (·.name)).zip types) (f.definition.lparams.zip indices) f.definition
  | .member app name types indices =>
    let app := {app with receiver := ← normalize p {} app.receiver, types := ← app.types.mapM (normalize p {})}
    let selected ← select p app
    let d := selected.implementation
    let some traitDecl := p.traits.find? (·.name == app.name) | throw "unknown trait"
    let some declared := traitDecl.members.find? (·.definition.name == name) | throw "unknown member"
    if declared.logical then throw "logical members have no runtime entry"
    if let some m := d.members.find? (·.definition.name == name) then
      let ts := (m.parameters.map (·.name)).zip types ++ selected.substitution.types
      let ls := m.definition.lparams.zip indices ++ selected.substitution.indices
      return substFn ts ls m.definition
    else
      let ts := (declared.parameters.map (·.name)).zip types ++
        ("Self",app.receiver) :: ((traitDecl.parameters.map (·.name)).zip app.types)
      let ls := declared.definition.lparams.zip indices ++ traitDecl.indices.zip app.indices
      return substFn ts ls declared.definition

private def identity : GenericFnDecl := {
  parameters := [{name := "T",discard := false}]
  definition := {
    name := "id"
    params := [{name := "x",mode := .val,ty := .param "T"}]
    ret := .param "T"
    body := some (.ret (.move (.loc "x")) [])} }

#guard ((resolveCall {genericFns := [identity]} {} (.function "id" [.int 32] [])).map
  (·.signature.ret)).toOption == some (.int 32)
#guard !(resolveCall {genericFns := [identity]} {} (.function "id" [] [])).isOk

end Proverb.Generics
