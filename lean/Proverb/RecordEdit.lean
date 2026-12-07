import Proverb.RuntimeModel

/-! Logical contents of a temporarily unpacked record. Each slot is either
initialized or moved out. Only packing all slots makes a whole model available
again. The ordinary Core ownership checker separately checks the actual places,
permissions and invariants. -/
namespace Proverb.RecordEdit
open RuntimeModel
abbrev LTerm := ProofKernel.Term

inductive Slot where
  | original
  | vacant
  | held (alias : String)
  | written (value : LTerm)
  deriving BEq

structure OpenRecord where
  parent : String
  destructured : Bool := false
  original : Option LTerm
  fields : List (String × Slot)
  readers : List (String × String) := []
  domains : List LTerm
  tail : LTerm
  markerValue : LTerm

def beginEdit (p : Program) (models : Models) (parent : String) (ty : Ty) (current : Option LTerm) :
    Except String OpenRecord := do
  let (shape,domains) ← structModel p models ty
  return {
    parent
    original := current
    fields := shape.fields.map fun (name,_) => (name,if current.isSome then .original else .vacant)
    domains
    tail := (marker shape.origin).1
    markerValue := (marker shape.origin).2
  }

/-- Crossing hypotheses shifts every stored term into the new context.
Slot ownership, field names and reader identities are unchanged. -/
def OpenRecord.underBinders (count : Nat) (r : OpenRecord) : OpenRecord :=
  let lift := RuntimeModel.shift count
  { r with
    original := r.original.map lift
    domains := r.domains.map lift
    tail := lift r.tail
    markerValue := lift r.markerValue
    fields := r.fields.map fun (name,slot) =>
      (name,match slot with | .written v => .written (lift v) | other => other) }

private def OpenRecord.value (r : OpenRecord) (i : Nat) : Slot → Except String LTerm
  | .original => do
    let some original := r.original | throw "open record has no original value"
    project r.domains r.tail original i
  | .vacant => throw "open record field has no value"
  | .held _ => throw "open record field is held exclusively"
  | .written v => pure v

private def OpenRecord.close (r : OpenRecord) : Except String LTerm := do
  unless r.readers.isEmpty do throw "cannot pack a record with an active field reader"
  let count := (r.fields.zipIdx.foldl (fun n ((_,s),i) => if s == .original then n else i+1) 0)
  let values ← (r.fields.take count).zipIdx.mapM fun ((_,s),i) => r.value i s
  let remainder ← match r.original with
    | some original => suffix r.domains r.tail original count
    | none => pure r.markerValue
  productValue (r.domains.take count) (productType (r.domains.drop count) r.tail) values remainder

inductive Change where
  | declare (name : String) (ty : Ty)
  | forget (name : String)
  | set (name : String) (value : Option LTerm)

private def OpenRecord.write (r : OpenRecord) (field : String) (value : Slot) : OpenRecord :=
  {r with fields := r.fields.map fun (k,v) => (k,if k == field then value else v)}

private def fieldOperand (r : OpenRecord) (o : Operand) (x field : String) :
    Except String (LTerm × OpenRecord) := do
  unless x == r.parent do throw "field of another record in an open edit"
  let some ((_,slot),i) := r.fields.zipIdx.find? (fun ((n,_),_) => n == field)
    | throw "unknown field of an open record"
  let v ← r.value i slot
  let next ← match o with
    | .move _ => do
      if r.readers.any (·.2 == field) then throw "cannot move a shared field"
      pure (r.write field .vacant)
    | _ => pure r
  return (v,next)

def observeOperand (edit : Option OpenRecord) (o : Operand) (outside : Operand → Except String LTerm) :
    Except String (LTerm × Option OpenRecord) := do
  match edit,o with
  | some r,.move (.field x field) | some r,.copy (.field x field) =>
    let (value,next) ← fieldOperand r o x field
    return (value,some next)
  | _,_ => return (← outside o,edit)

private def operand (r : OpenRecord) (o : Operand) (outside : Operand → Except String LTerm) :
    Except String (LTerm × OpenRecord × List Change) := do
  match o with
  | .move (.field x field) | .copy (.field x field) =>
    let (value,next) ← fieldOperand r o x field
    return (value,next,[])
  | .move (.loc x) | .copy (.loc x) =>
    if x == r.parent then throw "whole open record is unavailable"
    if o matches .move _ then
      if (r.readers.lookup x).isSome then throw "cannot move through a shared field hold"
    let consumed := match o with | .move _ => [Change.set x none] | _ => []
    return (← outside o,r,consumed)
  | _ => return (← outside o,r,[])

/-- Execute one represented statement while the parent is open. There are no
new logical binders or control transfers in this straight-line fragment. -/
private def step (r : OpenRecord) (s : Stmt) (declared : String → Bool)
    (fieldTy : Place → Except String Ty)
    (outside : Operand → Except String LTerm) : Except String (Option OpenRecord × List Change) := do
  match s with
  | .skip | .tokenStep _ => return (some r,[])
  | .var x ty =>
    if declared x then throw "duplicate local inside open record edit"
    return (some r,[.declare x ty])
  | .hold alias mode place@(.field parent field) =>
    unless parent == r.parent && !declared alias do throw "invalid field hold in open record"
    let some ((_,slot),i) := r.fields.zipIdx.find? (fun ((name,_),_) => name == field)
      | throw "unknown field of an open record"
    let current ← r.value i slot
    let next ← match mode with
      | .mut => do
        if r.readers.any (·.2 == field) then throw "cannot exclusively hold a shared field"
        pure (r.write field (.held alias))
      | .shr => pure {r with readers := (alias,field)::r.readers}
      | .val => throw "field hold requires a borrow mode"
    return (some next,[.declare alias (← fieldTy place),.set alias (some current)])
  | .release alias =>
    if (r.readers.lookup alias).isSome then
      return (some {r with readers := r.readers.filter (·.1 != alias)},[.forget alias])
    let some ((field,_),i) := r.fields.zipIdx.find? (fun ((_,s),_) => s == .held alias)
      | throw "release does not match an open field hold"
    let latest ← outside (.copy (.loc alias))
    let slot ← match latest with
      | .app .. =>
        if r.original.isSome then do
          let entry ← r.value i .original
          pure (if entry == latest then .original else .written latest)
        else pure (.written latest)
      | _ => pure (.written latest)
    return (some (r.write field slot),[.forget alias])
  | .end_ x =>
    unless x != r.parent && declared x && (r.readers.lookup x).isNone &&
      !(r.fields.any (·.2 == .held x)) do throw "cannot end a parent or field hold inside an open edit"
    return (some r,[.forget x])
  | .drop (.loc x) =>
    unless x != r.parent && declared x && (r.readers.lookup x).isNone do
      throw "invalid local drop inside open record edit"
    discard <| outside (.copy (.loc x))
    return (some {r with destructured := s matches .destruct _},[.set x none])
  | .assign place (.use o) =>
    let (v,next,changes) ← operand r o outside
    match place with
    | .loc x =>
      unless x != r.parent && declared x && (r.readers.lookup x).isNone do throw "invalid local destination inside open record edit"
      return (some next,changes ++ [.set x (some v)])
    | .field x field =>
      unless x == r.parent && next.fields.lookup field == some .vacant do
        throw "record field write requires its empty slot"
      return (some (next.write field (.written v)),changes)
    | _ => throw "unsupported destination inside open record edit"
  | .pack x =>
    unless r.parent == x do throw "packing another record"
    return (none,[.set x (some (← r.close))])
  | _ => throw "this statement inside an open record edit is not represented"

/-- A consuming pattern extracts its bindings without ever repacking its temporary.
    After those field reads, keep their models and forget the destroyed parent. -/
def extractionState (edit : Option OpenRecord) (s : Stmt) : Option OpenRecord :=
  edit.bind fun r =>
    if !r.destructured then some r else
      match s with
      | .seq .. | .skip | .tokenStep _ | .var .. => some r
      | .assign (.loc _) (.use (.copy (.field x _)))
      | .assign (.loc _) (.use (.move (.field x _))) =>
        if x == r.parent then some r else none
      | _ => none

/-- Closed records enter this fragment only at the actual Core unpack. -/
def transition (p : Program) (models : Models) (types : List (String × Ty))
    (edit : Option OpenRecord) (s : Stmt) (typeOf : Operand → Except String Ty)
    (outside : Operand → Except String LTerm) :
    Option (Except String (Option OpenRecord × List Change)) :=
  match edit,s with
  | some r,.assign (.loc x) (.prim ..) =>
    if x == r.parent || (r.readers.lookup x).isSome then
      some (.error "comparison destination is unavailable in an open edit")
    else none
  | some _,.caseE operand _ =>
    match typeOf operand with
    | .ok .bool => none
    | _ => some (.error "only a Boolean decision is represented inside an open edit")
  | some r,_ => some (step r s (fun x => (types.lookup x).isSome) (fun place => typeOf (.copy place)) outside)
  | none,.unpack x | none,.destruct x => some do
    let some ty := types.lookup x | throw "unpack of an undeclared local"
    let destructured := s matches .destruct _
    let current ← if destructured then some <$> outside (.copy (.loc x))
      else pure (outside (.copy (.loc x))).toOption
    let r ← beginEdit p models x ty current
    return (some {r with destructured},[.set x none])
  | _,_ => none

end Proverb.RecordEdit
