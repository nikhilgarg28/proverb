import Proverb.Syntax

namespace Proverb

/-- The conservative value subset of core format 0. Fuel rejects recursive
by-value aggregates. Permission fields are examined before erasure. -/
def foreignValue (p : Program) : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .int 32 | _ + 1, .bool => true
  | fuel + 1, .named n => match p.struct? n with
      | none => false
      | some d => d.linkage != .internal && d.copy && d.plain && d.invariants.isEmpty && !d.fields.isEmpty &&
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

end Proverb
