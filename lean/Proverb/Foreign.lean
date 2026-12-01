import Proverb.Syntax

namespace Proverb

/-- The conservative value subset of core format 0. Fuel rejects recursive
by-value aggregates. Permission fields are examined before erasure. -/
def foreignValue (p : Program) : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .int 32 | _ + 1, .bool => true
  | fuel + 1, .named n => match p.struct? n with
      | none => false
      | some d => d.linkage != .internal && d.copy && d.plain && !d.fields.isEmpty &&
          d.fields.all (fun (_, t) => foreignValue p fuel t)
  | _, _ => false

def checkForeign (p : Program) (f : FnDecl) : Except String Unit := do
  if f.linkage == .internal then return ()
  if f.body.isNone then
    if let .exported _ := f.linkage then throw "a named export must have a checked body"
    return ()
  if !f.lparams.isEmpty then throw "defined extern functions cannot have logical parameters"
  if !f.needs.isEmpty || !f.needsP.isEmpty then throw "defined extern functions cannot have a nonempty needs block"
  if !f.gives.isEmpty then throw "defined extern functions cannot return permissions"
  for a in f.params do
    if a.mode != .val then throw s!"extern parameter {a.name} must be passed by value"
    if !foreignValue p (p.structs.length + 1) a.ty then
      throw s!"extern parameter {a.name} is not a conservative C value type"
  if f.ret != .unit && !foreignValue p (p.structs.length + 1) f.ret then
    throw "extern result is not a conservative C value type"

/-- Publication is explicit and names cannot alias another approved entry. -/
def checkExportNames (p : Program) : Except String Unit := do
  let mut seen : List String := []
  for d in p.structs do
    if d.linkage != .internal && !foreignValue p (p.structs.length + 1) (.named d.name) then
      throw s!"{d.name}: extern type is not a conservative C value type"
    if let .exported name := d.linkage then
      if name.isEmpty || seen.contains name then throw s!"{d.name}: foreign export name is empty or duplicated"
      seen := name :: seen
  for d in p.enums do
    if d.linkage != .internal then throw s!"{d.name}: extern enum representation is not supported"
  for (name, ty) in p.typeExports do
    if !foreignValue p (p.structs.length + 1) ty then
      throw s!"{name}: published alias target is not a conservative C value type"
    if name.isEmpty || seen.contains name then throw s!"{name}: foreign export name is empty or duplicated"
    seen := name :: seen
  for f in p.fns do
    if let .exported name := f.linkage then
      if name.isEmpty || seen.contains name then
        throw s!"{f.name}: foreign export name is empty or duplicated"
      seen := name :: seen

end Proverb
