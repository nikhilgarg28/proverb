import Std

/-! The declaration barrier in RFC 0016. The checker supplies resolved
slots, the transitive read sets of declaring computations and their
written signature dependencies. A worker produces declarations in
template order or fails. Only the coordinator can form the new snapshot.

This models scheduling and publication, not the type checker. In this
model a requirement asks for a particular resolved header. The caller
still has to check conformance, visibility and proofs. -/

namespace Reference.MacroDecls

/-- The scope and namespace are selected by ordinary name resolution. -/
structure Slot where
  scope : Nat
  space : Nat
  spelling : String
  deriving BEq, DecidableEq, Repr

structure Header where
  slot : Slot
  signature : Nat
  deriving BEq, DecidableEq, Repr

structure Output where
  /-- Identity of the output within the use, independent of body and worker. -/
  localKey : Nat
  header : Header
  body : Nat
  deriving BEq, DecidableEq, Repr

abbrev Site := Nat

structure Request where
  site : Site
  /-- Reads made before generation. Includes the declaring closure. -/
  reads : List Header
  deriving Inhabited

structure Plan where
  written : List Header
  imports : List Header
  /-- Stable declaration order, independent of worker completion order. -/
  requests : List Request
  /-- Written uses which can be resolved once generation has finished. -/
  pending : List Slot := []
  /-- Only implementation headers of local derives can cross the barrier.
  The checker identifies each header's producer before scheduling. -/
  derives : List (Site × Header) := []

structure Batch where
  outputs : List Output
  requires : List Header := []

inductive Error where
  | duplicateSite
  | early (site : Site)
  | absent (site : Site)
  | failed (site : Site)
  | duplicateOutput (site : Site)
  | collision (site : Site) (slot : Slot)
  | missing (slot : Slot)
  | requirement (site : Site) (header : Header)
  deriving Repr, BEq

/-- An aborted or rejected evaluation has no outputs. -/
abbrev Results := Site → Option (Option Batch)
def empty : Results := fun _ => none

def complete (r : Results) (site : Site) (answer : Option Batch) : Results :=
  fun other => if other = site then some answer else r other

theorem commute (r : Results) (a b : Site) (x y : Option Batch) (h : a ≠ b) :
    complete (complete r a x) b y = complete (complete r b y) a x := by
  funext n
  by_cases ha : n = a
  · subst n
    simp [complete, h]
  · simp [complete, ha]

/-- Check every declaring computation before scheduling any execution.
The import set includes checked generated declarations of dependencies. -/
def schedule (p : Plan) : Except Error (List Site) := do
  let sites := p.requests.map (·.site)
  if !sites.Nodup then throw .duplicateSite
  let mut available := p.written ++ p.imports
  let mut waiting := p.requests
  let mut order := []
  -- One pass always removes at least one request, or reports a missing
  -- dependency (including cycles). Post-merge requirements are not reads.
  for _ in p.requests do
    let some first := waiting.head? | break
    let (ready, rest) := waiting.partition fun r => r.reads.all available.contains
    if ready.isEmpty then throw (.early first.site)
    for req in ready do
      order := req.site :: order
      for (producer, header) in p.derives do
        if producer == req.site then available := header :: available
    waiting := rest
  return order.reverse

private def dependency : Header := ⟨⟨0, 0, "Evidence"⟩, 1⟩
example : schedule ⟨[], [], [⟨1, [dependency]⟩, ⟨2, []⟩], [], [(2, dependency)]⟩ =
    .ok [2, 1] := by rfl
example : schedule ⟨[], [], [⟨1, [dependency]⟩], [], [(1, dependency)]⟩ =
    .error (.early 1) := by rfl

structure Snapshot where
  generated : List (Site × Output)
  deriving BEq, Repr

def Snapshot.interface (v : Snapshot) := v.generated.map fun (site, out) =>
  (site, out.localKey, out.header)

/-- Gather in stable dependency order. Only declared derive evidence
can be read before publication. Only after collecting all headers may we use them to
resolve pending references or satisfy requirements. -/
def publish (p : Plan) (results : Results) : Except Error Snapshot := do
  let sites ← schedule p
  let mut headers := p.written ++ p.imports
  let mut generated := []
  let mut obligations := []
  for site in sites do
    let some answer := results site | throw (.absent site)
    let some batch := answer | throw (.failed site)
    for (producer, header) in p.derives do
      if producer == site && !batch.outputs.any (·.header == header) then
        throw (.requirement site header)
    if !(batch.outputs.map (·.localKey)).Nodup then throw (.duplicateOutput site)
    for out in batch.outputs do
      if headers.any (·.slot == out.header.slot) then throw (.collision site out.header.slot)
      generated := (site, out) :: generated
      headers := out.header :: headers
    for req in batch.requires do obligations := (site, req) :: obligations
  for slot in p.pending do
    if !headers.any (·.slot == slot) then throw (.missing slot)
  for (site, header) in obligations.reverse do
    if !headers.contains header then throw (.requirement site header)
  return ⟨generated.reverse⟩

/-- Reversing any adjacent pair of distinct completions cannot change
the published declarations or which diagnostic wins. -/
theorem order_independent (p : Plan) (r : Results) (a b : Site)
    (x y : Option Batch) (h : a ≠ b) :
    publish p (complete (complete r a x) b y) =
    publish p (complete (complete r b y) a x) := by
  rw [commute r a b x y h]

/-- Forget the implementation, keeping the stable sibling and header.
This is the projection observed by a signature-only reader. -/
theorem body_independent (site : Site) (o : Output) (body : Nat) (rest : Snapshot) :
    Snapshot.interface ⟨(site, {o with body}) :: rest.generated⟩ =
    Snapshot.interface ⟨(site, o) :: rest.generated⟩ := rfl

/-! A declaring macro may build a fragment before it returns an error
(`macro.error.atomic`). A rejected evaluation supplies the coordinator
with a completed failure, never a list of tentative declarations. -/
namespace Fallible

structure Refusal where
  argument : Nat
  message : String
  deriving Repr, DecidableEq

/-- A guard is checked in the defining module. At the use it can
observe the boolean argument of the invocation. -/
structure Guard where
  passes : Bool → Bool
  refusal : Refusal

def run (guards : List Guard) (arg : Bool) (success : Except Refusal Batch) :
    Except Refusal Batch :=
  match guards with
  | [] => success
  | g :: gs => if g.passes arg then run gs arg success else .error g.refusal

def finish (r : Results) (site : Site) (answer : Except Refusal Batch) : Results :=
  complete r site answer.toOption

theorem refusal (r : Results) (site : Site) (g : Guard) (gs : List Guard)
    (arg : Bool) (stops : g.passes arg = false) (pending : Except Refusal Batch) :
    run (g :: gs) arg pending = .error g.refusal ∧
    finish r site (run (g :: gs) arg pending) = complete r site none := by
  simp [run, stops, finish, Except.toOption]

theorem accepts (guards : List Guard) (arg : Bool)
    (ok : ∀ g ∈ guards, g.passes arg = true) (b : Batch) :
    run guards arg (.ok b) = .ok b := by
  induction guards with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.forall_mem_cons] at ok
    simp [run, ok.1, ih ok.2]

/-- A conflicting name already in the written program cannot mask a
refusal. The identical invocation with a successful result must collide. -/
private def slot : Slot := ⟨0, 0, "two"⟩
private def out : Output := ⟨0, ⟨slot, 1⟩, 2⟩
private def plan : Plan := ⟨[out.header], [], [⟨3, []⟩], [], []⟩
private def attempt (fail : Bool) : Results :=
  finish empty 3 (run [⟨Bool.not, ⟨1, "generation refused"⟩⟩] fail (.ok ⟨[out], []⟩))

example : publish plan (attempt true) = .error (.failed 3) := by rfl
example : publish plan (attempt false) = .error (.collision 3 slot) := by rfl
example : publish {plan with written := []} (attempt false) = .ok ⟨[(3, out)]⟩ := by rfl

end Fallible

/-- The first direct use of the barrier. The checker has validated these
methods once with a universally quantified subject and explicit public
visibility. Their signatures take the instantiated subject as receiver.
No field-dependent splices or witness demands are allowed in this case. -/
structure Shared where
  name : String
  signature : Nat
  implementation : Nat

def instantiate (subject : Nat) (methods : List Shared) : Batch :=
  { outputs := methods.zipIdx.map fun (m, index) =>
      ⟨index, ⟨⟨subject, 0, m.name⟩, m.signature⟩, m.implementation⟩ }

/-- The signature includes proof binders and the result proposition.
Two methods can have the same erased ABI and different signatures. -/
theorem shared_signatures (s : Nat) (ms : List Shared) :
    (instantiate s ms).outputs.map (·.header.signature) = ms.map (·.signature) := by
  simpa only [instantiate, List.map_map, Function.comp_def] using
    congrArg (fun xs : List Shared => xs.map (·.signature)) (List.zipIdx_map_fst 0 ms)

theorem shared_code (s : Nat) (ms : List Shared) :
    (instantiate s ms).outputs.map (·.body) = ms.map (·.implementation) := by
  simpa only [instantiate, List.map_map, Function.comp_def] using
    congrArg (fun xs : List Shared => xs.map (·.implementation)) (List.zipIdx_map_fst 0 ms)

theorem only_subject (s : Nat) (ms : List Shared) (o : Output)
    (h : o ∈ (instantiate s ms).outputs) : o.header.slot.scope = s := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  rfl

inductive Shape where
  | record | variants | union
  deriving BEq

inductive Subject where
  | structOnly | enumOnly | either
  deriving BEq

def Subject.accepts : Subject → Shape → Bool
  | .structOnly, .record | .enumOnly, .variants => true
  | .either, .record | .either, .variants => true
  | _, _ => false

/-- The slot is on the declaration. Actual type arguments are supplied
at the call, so every instantiation sees precisely the same methods. -/
structure Receiver where
  head : Nat
  shape : Shape
  arguments : List Nat

def mount (s : Subject) (r : Receiver) (ms : List Shared) : Option Batch :=
  if s.accepts r.shape then some (instantiate r.head ms) else none

theorem mount_parametric (s : Subject) (r : Receiver) (args : List Nat) (ms : List Shared) :
    mount s {r with arguments := args} ms = mount s r ms := rfl

theorem never_union (s : Subject) : s.accepts .union = false := by
  cases s <;> rfl

/-- Identity includes the declaration, use and output, excluding the
observed value. A concrete implementation can change body alone. -/
structure Generated where
  subject : Nat
  definition : Nat
  member : Nat
  deriving BEq, DecidableEq

structure Record where
  head : Nat
  fields : List String

def fieldCount (r : Record) (definition member : Nat) : Generated × Output :=
  (⟨r.head, definition, member⟩,
   ⟨member, ⟨⟨r.head, 0, "count"⟩, 1⟩, r.fields.length⟩)

theorem different_receivers (a b : Record) (d m : Nat) (h : a.head ≠ b.head) :
    (fieldCount a d m).1 ≠ (fieldCount b d m).1 :=
  fun eq => h (congrArg Generated.subject eq)

theorem changed_fields (r : Record) (fs : List String) (d m : Nat) :
    let old := fieldCount r d m
    let new := fieldCount {r with fields := fs} d m
    new.1 = old.1 ∧ new.2.header = old.2.header ∧ new.2.body = fs.length :=
  ⟨rfl, rfl, rfl⟩

/-- A repeated declaration takes its identity from the resolved template
and the name placed at this member. The field position can change. -/
structure Field where
  name : String
  type : Nat
  deriving BEq

structure Getter where
  template : Generated
  name : String
  result : Nat
  projection : Nat
  deriving BEq

def getter (t : Generated) (stem : String) (f : Field) (i : Nat) : Getter :=
  ⟨t, stem ++ f.name, f.type, i⟩

def getters (t : Generated) (stem : String) (fields : List Field) : List Getter :=
  fields.zipIdx.map fun (f, i) => getter t stem f i

def Getter.identity (g : Getter) := (g.template, g.name)

theorem header_follows_field (t : Generated) (stem : String) (fs : List Field) :
    (getters t stem fs).map (·.result) = fs.map (·.type) := by
  simpa only [getters, getter, List.map_map, Function.comp_def] using
    congrArg (fun xs : List Field => xs.map (·.type)) (List.zipIdx_map_fst 0 fs)

theorem changed_projection (t : Generated) (stem : String) (f : Field) (ty i j : Nat) :
    let old := getter t stem f i
    let new := getter t stem {f with type := ty} j
    new.identity = old.identity ∧ new.result = ty ∧ new.projection = j :=
  ⟨rfl, rfl, rfl⟩

/-- A recorded function call stays in this package or terminates at
an imported declaration. A generated method belongs to its receiver's
package, even when the template came from another package. -/
inductive Dependency (α : Type) where
  | localHelper (id : α)
  | generated (receiverPackage : Nat)
  | imported
  deriving DecidableEq

abbrev Calls (α : Type) := α → List (Dependency α)

section
variable {α : Type}

inductive Reached (roots : List α) (calls : Calls α) : α → Prop where
  | root {id} : id ∈ roots → Reached roots calls id
  | step {i j} : Reached roots calls i → .localHelper j ∈ calls i → Reached roots calls j

def Allowed (home : Nat) (roots : List α) (calls : Calls α) : Prop :=
  ∀ id, Reached roots calls id → .generated home ∉ calls id

/-- A helper whose result signature refers to an output from this package
is unavailable to a producer, even if the producer only reads a scalar.
An otherwise identical written result introduces no generated edge. -/
theorem generated_signature_unavailable {home : Nat} {roots : List α} {calls : Calls α}
    {producer helper : α} (reached : Reached roots calls producer)
    (call : .localHelper helper ∈ calls producer)
    (signature : .generated home ∈ calls helper) :
    ¬ Allowed home roots calls :=
  fun good => good helper (.step reached call) signature

/-- Changes confined to callers outside the old closure cannot add a
reachable helper. The roots and the declaration table have to be fixed. -/
theorem no_new_helper {roots : List α} {old new : Calls α}
    (same : ∀ i, Reached roots old i → old i = new i)
    {j} (h : Reached roots new j) : Reached roots old j := by
  induction h with
  | root mem => exact .root mem
  | step _ edge ih => exact .step ih (by rw [same _ ih]; exact edge)

/-- A caller whose body changed can reuse the successful closure check
when every previously reachable caller kept the same edges. -/
theorem reuse_closure {home : Nat} {roots : List α} {old new : Calls α}
    (good : Allowed home roots old)
    (same : ∀ i, Reached roots old i → old i = new i) :
    Allowed home roots new := by
  intro i path
  have prior := no_new_helper same path
  rw [← same i prior]
  exact good i prior

/-- Every quote contributes roots, including unselected alternatives and
unused definitions. Call order and multiplicity do not affect reachability.
The method identities and their package have already been checked. -/
theorem reuse_quote_helpers {home : Nat} {methods : List Nat}
    {before after : Nat → List α} {old new : Calls α}
    (good : Allowed home (methods.flatMap before) old)
    (roots : ∀ m ∈ methods, ∀ i, i ∈ after m ↔ i ∈ before m)
    (same : ∀ i, Reached (methods.flatMap before) old i → old i = new i) :
    Allowed home (methods.flatMap after) new := by
  intro i path
  apply reuse_closure good same i
  induction path with
  | root mem =>
    obtain ⟨m, hm, hi⟩ := List.mem_flatMap.mp mem
    exact .root (List.mem_flatMap.mpr ⟨m, hm, (roots m hm _).mp hi⟩)
  | step _ edge ih => exact .step ih edge

end

/-- A single function may have several outgoing call sets, depending
on which evidence was supplied by the call site. -/
structure HelperUse where
  functionId : Nat
  dictionaries : List (Option Nat)
  deriving DecidableEq

/-- The cache can retain only a set of reached function IDs. An edit
outside that set preserves all reachable uses, provided that fixed
signatures and identical call summaries determine the same successors
for each incoming dictionary vector. -/
theorem reuse_by_function {home : Nat} {methods : List Nat}
    {before after : Nat → List HelperUse} {old new : Calls HelperUse}
    {visited : Nat → Prop}
    (good : Allowed home (methods.flatMap before) old)
    (roots : ∀ m ∈ methods, ∀ i, i ∈ after m ↔ i ∈ before m)
    (covers : ∀ i, Reached (methods.flatMap before) old i → visited i.functionId)
    (same : ∀ i, visited i.functionId → old i = new i) :
    Allowed home (methods.flatMap after) new :=
  reuse_quote_helpers good roots fun i h => same i (covers i h)

/-- A name in a declaration is resolved in the defining scope. The
only open part of this program is a name supplied at the use, either a
literal argument or the name observed through the subject handle. -/
inductive Spelling where
  | constant (s : String)
  | input
  | concat (left right : Spelling)

def Spelling.eval (name : String) : Spelling → String
  | .constant s => s
  | .input => name
  | .concat a b => a.eval name ++ b.eval name

abbrev Parts := List (Option String)

def Spelling.emit : Spelling → Parts → Parts
  | .constant s, rest => some s :: rest
  | .input, rest => none :: rest
  | .concat a b, rest => a.emit (b.emit rest)

def renderParts (name : String) : Parts → String
  | [] => ""
  | p :: ps => p.getD name ++ renderParts name ps

theorem emit_preserves_name (name : String) (s : Spelling) (rest : Parts) :
    renderParts name (s.emit rest) = s.eval name ++ renderParts name rest := by
  induction s generalizing rest with
  | constant _ => rfl
  | input => rfl
  | concat a b left right =>
    simp [Spelling.eval, Spelling.emit, left, right, String.append_assoc]

/-- An item is installed only if the whole result is an identifier.
The lexer, including its keyword table, supplies this predicate. -/
def headerOf (valid : String → Bool) (scope signature : Nat) (parts : Parts)
    (input : String) (space : Nat := 1) : Option Header :=
  let text := renderParts input parts
  if valid text then some ⟨⟨scope, space, text⟩, signature⟩ else none

theorem invalid_unpublished {valid : String → Bool} (scope signature : Nat)
    (s : Spelling) (name : String) (bad : valid (s.eval name) = false) :
    headerOf valid scope signature (s.emit []) name = none := by
  simp [headerOf, emit_preserves_name, renderParts, bad]

/-- A function is claimed in the value namespace. The resolver
determines which written names lie in each namespace. -/
inductive OutputKind where
  | record | variants | function
  deriving BEq

def OutputKind.space : OutputKind → Nat
  | .function => 0
  | _ => 1

/-- A single-category result requires exactly one declaration of the
right kind. The heterogeneous sequence category permits zero outputs. -/
inductive Category where
  | one (kind : OutputKind)
  | items

structure Template where
  kind : OutputKind
  name : Spelling
  signature : Nat

def admits : Category → List Template → Bool
  | .items, _ => true
  | .one k, [h] => k == h.kind
  | .one _, _ => false

def expandHeaders (valid : String → Bool) (scope : Nat) (input : String)
    (result : Category) (ts : List Template) : Option (List Header) := do
  guard (admits result ts)
  ts.mapM fun t => headerOf valid scope t.signature (t.name.emit []) input t.kind.space

theorem emit_list_names (valid : String → Bool) (scope : Nat) (input : String)
    (ts : List Template) :
    expandHeaders valid scope input .items ts =
      ts.mapM fun t => if valid (t.name.eval input)
        then some (⟨⟨scope, t.kind.space, t.name.eval input⟩, t.signature⟩ : Header)
        else none := by
  simp [expandHeaders, admits, guard, headerOf, emit_preserves_name, renderParts]


/-- A list splice checks the declared kind even when the list is empty.
Only singleton categories widen to their respective sequence. -/
inductive Entry where
  | field | variant | item (k : OutputKind)
  deriving BEq

inductive Fragment where
  | single (k : Entry) | fields | variants | items
  deriving BEq

def accepts (target actual : Fragment) : Bool :=
  target == actual || match target, actual with
    | .fields, .single .field => true
    | .variants, .single .variant => true
    | .items, .single (.item _) => true
    | _, _ => false

/-- Each piece holds indices into the definition's table. A use changes
the input spelling and destination, never the order or definition scope. -/
structure Piece where
  category : Fragment
  refs : List Nat

def assemble (target : Fragment) (pieces : List Piece) : Option (List Nat) :=
  let refs := pieces.flatMap (·.refs)
  let size := match target with
    | .single _ => refs.length == 1
    | _ => true
  if pieces.all (fun p => accepts target p.category) && decide refs.Nodup && size
  then some refs else none

theorem splice_order {target : Fragment} {pieces : List Piece} {refs : List Nat}
    (h : assemble target pieces = some refs) (table : Nat → α) :
    refs.map table = pieces.flatMap (fun p => p.refs.map table) := by
  have eq : pieces.flatMap (·.refs) = refs := by
    cases target <;> simp only [assemble] at h <;> split at h <;> simp_all
  subst refs
  simp [List.map_flatMap]

theorem incompatible_empty (xs ys : List Piece) :
    assemble .fields (xs ++ ⟨.variants, []⟩ :: ys) = none := by
  have bad : accepts .fields .variants = false := rfl
  simp [assemble, List.all_append, bad]


/-- A repeated field template selects the type from the current field
or uses a fixed, definition-site type. -/
structure FieldTemplate where
  stem : String
  fixed : Option Nat

def emitField (f : Field) (tpl : FieldTemplate) : Field :=
  ⟨tpl.stem ++ f.name, tpl.fixed.getD f.type⟩

def emitFields (tpls : List FieldTemplate) (fs : List Field) :=
  fs.flatMap fun f => tpls.map (emitField f)

theorem emitFields_append (ts : List FieldTemplate) (xs ys : List Field) :
    emitFields ts (xs ++ ys) = emitFields ts xs ++ emitFields ts ys := by
  simp [emitFields]

theorem copy_field_types (stem : String) (fs : List Field) :
    (emitFields [⟨stem, none⟩] fs).map (·.type) = fs.map (·.type) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [emitFields, emitField] at ih ⊢ <;> exact ih

/-- A computed field retains its definition-site constructors and the
input ordinal, never the concrete type read during an earlier edit. -/
structure FieldSelection where
  name : String
  input : Nat
  constructors : List Nat

def placeFields (apply : Nat → Nat → Nat) (fs : List Field)
    (selected : List FieldSelection) : Option (List Field) := do
  guard (selected.map (·.name)).Nodup
  selected.mapM fun slot => do
    let src ← fs[slot.input]?
    return ⟨slot.name, slot.constructors.foldr apply src.type⟩

/-- Check that the cached getter still has exactly the identity and
result generated for this field. Only its ordinal may change. -/
def moveGetter (old : Getter) (t : Generated) (stem : String)
    (field : Field) (index : Nat) : Option Getter :=
  if old.identity = (t, stem ++ field.name) ∧ old.result = field.type then
    some { old with projection := index }
  else none

theorem moveGetter_fresh (old moved : Getter) (t : Generated) (stem : String)
    (f : Field) (index : Nat) (ok : moveGetter old t stem f index = some moved) :
    moved = getter t stem f index := by
  cases old
  simp only [moveGetter, Getter.identity, Prod.mk.injEq] at ok
  split at ok <;> simp_all [getter]

/-- A unary constructor is a checked definition-site identity. The
subject slot may still refer to a pending declaration. Only the slot
at the leaf is looked up in the completed caller environment. -/
inductive FieldType where
  | value (id : Nat)
  | apply (ctor : Nat) (argument : FieldType)
  deriving BEq, Repr

def placeFieldType (lookup : Slot → Option Nat) (leaf : Slot) :
    List Nat → Option FieldType
  | [] => (lookup leaf).map .value
  | id :: rest => (placeFieldType lookup leaf rest).map (.apply id)

theorem placeFieldType_eq (lookup : Slot → Option Nat) (leaf : Slot) (ctors : List Nat) :
    placeFieldType lookup leaf ctors =
      (lookup leaf).map (fun id => ctors.foldr FieldType.apply (.value id)) := by
  induction ctors with
  | nil => rfl
  | cons hd tail ih =>
    rw [placeFieldType, ih]
    cases lookup leaf <;> rfl

theorem shadow_independent (before after : Slot → Option Nat) (leaf : Slot)
    (ctors : List Nat) (same : before leaf = after leaf) :
    placeFieldType before leaf ctors = placeFieldType after leaf ctors := by
  rw [placeFieldType_eq, placeFieldType_eq, same]

theorem missing_leaf (lookup : Slot → Option Nat) (leaf : Slot) (ctors : List Nat)
    (missing : lookup leaf = none) : placeFieldType lookup leaf ctors = none := by
  rw [placeFieldType_eq, missing]
  rfl

/-- The append-only loop can target several lists. A statement may
read the current field and immutable locals, never an accumulator.
Compare executing the writes in order with grouping by destination
and placing one repeated template per list. -/
structure AppendField where
  destination : Nat
  template : FieldTemplate

def writesFor (dest : Nat) (ops : List AppendField) :=
  (ops.filter (fun op => op.destination == dest)).map (·.template)

def appendStep (dest : Nat) (f : Field) (acc : List Field) (op : AppendField) :=
  if op.destination == dest then acc ++ [emitField f op.template] else acc

theorem append_step (dest : Nat) (f : Field) (ops : List AppendField) (acc : List Field) :
    ops.foldl (appendStep dest f) acc = acc ++ (writesFor dest ops).map (emitField f) := by
  induction ops generalizing acc with
  | nil => simp [writesFor]
  | cons op rest ih =>
    rw [List.foldl_cons, ih]
    by_cases h : op.destination = dest <;> simp [appendStep, writesFor, h]

theorem grouped_appends (dest : Nat) (ops : List AppendField) (fs acc : List Field) :
    fs.foldl (fun xs f => ops.foldl (appendStep dest f) xs) acc =
      acc ++ emitFields (writesFor dest ops) fs := by
  induction fs generalizing acc with
  | nil => simp [emitFields]
  | cons f fs ih =>
    rw [List.foldl_cons, append_step, ih]
    simp [emitFields]


/-- A slot belongs to a particular generated declaration, loop and
quoted field. Its spelling might be indistinguishable from a second
quotation. Check membership before iterating over any input. -/
structure FieldOrigin where
  receiver : Nat
  loopSite : Nat
  quotation : Nat
  deriving DecidableEq, BEq, Repr

structure FieldPlan where
  origin : FieldOrigin
  stem : String
  constructors : List Nat
  deriving BEq, Repr

structure PlacedSlot where
  origin : FieldOrigin
  member : String
  name : String
  ty : FieldType
  deriving BEq, Repr

def FieldPlan.place (p : FieldPlan) (f : Field) : PlacedSlot :=
  ⟨p.origin, f.name, p.stem ++ f.name, p.constructors.foldr FieldType.apply (.value f.type)⟩

def checkSelector (fields : List FieldPlan) (key : FieldOrigin) :=
  fields.find? fun p => decide (p.origin = key)

def slots (fields : List FieldPlan) (fs : List Field) :=
  fs.flatMap fun f => fields.map (·.place f)

/-- The method checked against the handle can refer only to a real
slot placed by that plan. The member, name and full type agree. -/
theorem placed_selector {fields : List FieldPlan} {key : FieldOrigin} {p : FieldPlan}
    (ok : checkSelector fields key = some p)
    {fs : List Field} {f : Field} (present : f ∈ fs) :
    (p.place f).origin = key ∧ p.place f ∈ slots fields fs := by
  unfold checkSelector at ok
  have same := List.find?_some ok
  simp at same
  refine ⟨same, List.mem_flatMap.mpr ?_⟩
  exact ⟨f, present, List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some ok, rfl⟩⟩

theorem selector_missing (fields : List FieldPlan) (key : FieldOrigin)
    (h : ∀ p ∈ fields, p.origin ≠ key) :
    checkSelector fields key = none := by
  unfold checkSelector
  simp [List.find?_eq_none]
  exact h

/-- Names in a registration are resolved declarations. The result of an
entry is known before any deriving use is evaluated (`macro.derive`). -/
structure Registration where
  home : Nat
  traitId : Nat
  entry : Nat
  deriving DecidableEq

abbrev Derivers := Nat → Option Nat

/-- A generated declaration keeps the identities resolved at the
quotation and request respectively. Only the former are available for
checking the template's own method bodies. A duplicate or missing trait
invalidates the batch. Classes are checked separately. -/
def generatedDerivers (table : Derivers) (fixed chosen : List Nat) :
    Option (List Nat × List Nat) := do
  let traits := fixed ++ chosen
  guard traits.Nodup
  let entries ← traits.mapM table
  return (fixed, entries)

theorem fixed_promises {table : Derivers} {fixed chosen known entries : List Nat}
    (ok : generatedDerivers table fixed chosen = some (known, entries)) :
    known = fixed := by
  simp [generatedDerivers, Option.bind_eq_some_iff] at ok
  grind

def register (owner : Nat → Nat) (result : Nat → Option Nat)
    (table : Derivers) (r : Registration) : Option Derivers :=
  if owner r.traitId = r.home ∧ result r.entry = some r.traitId ∧ table r.traitId = none
  then some (fun t => if t = r.traitId then some r.entry else table t)
  else none

variable {owner : Nat → Nat} {result : Nat → Option Nat}
  {before after : Derivers} {r : Registration}

theorem checked_registration (h : register owner result before r = some after) :
    owner r.traitId = r.home ∧ result r.entry = some r.traitId ∧
    before r.traitId = none ∧ after r.traitId = some r.entry ∧
    ∀ t, t ≠ r.traitId → after t = before t := by
  unfold register at h
  split at h
  · rename_i ok
    cases h
    exact ⟨ok.1, ok.2.1, ok.2.2, by simp, fun t ne => by simp [ne]⟩
  · contradiction

theorem no_registration_override (h : register owner result before r = some after)
    (other : Registration) (same : other.traitId = r.traitId) :
    register owner result after other = none := by
  simp [register, same, (checked_registration h).2.2.2.1]

/-- The registering file is irrelevant to a use. Two distinct
registrations commute even when either one is invalid. -/
theorem registration_order (a b : Registration) (distinct : a.traitId ≠ b.traitId) :
    (register owner result before a).bind (fun t => register owner result t b) =
    (register owner result before b).bind (fun t => register owner result t a) := by
  by_cases ha : owner a.traitId = a.home ∧ result a.entry = some a.traitId ∧ before a.traitId = none
  · by_cases hb : owner b.traitId = b.home ∧ result b.entry = some b.traitId ∧ before b.traitId = none
    · simp [register, ha, hb, distinct, Ne.symm distinct]
      funext t
      by_cases h : t = a.traitId
      · simp [h, distinct]
      · simp [h]
    · simp [register, ha, hb, Ne.symm distinct]
  · by_cases hb : owner b.traitId = b.home ∧ result b.entry = some b.traitId ∧ before b.traitId = none
    · simp [register, ha, hb, distinct]
    · simp [register, ha, hb]

namespace Evidence

/-- A field can be required only as a field of its own subject. The
projected type stays hidden. The use supplies a concrete type and an
expression or field handle. -/
inductive Index where
  | expr
  | field (subject : Nat)
  deriving BEq, DecidableEq

structure Handle where
  index : Index
  actual : Nat
  value : Nat
  deriving BEq, DecidableEq

/-- The checker supplies the explicit target's bound, instantiated
under the generated impl's written assumptions. Reading the target
cannot inspect the set of available implementations. -/
structure Target where
  index : Index
  instantiate : Nat → List Header

/-- The dynamic block path distinguishes loop iterations. Allocation is
local to one execution of a declaring use. Within it the counter passes
through calls and returns, including calls at the same source site. -/
structure Witness where
  token : Nat
  scope : List Nat
  handle : Handle
  obligations : List Header
  deriving BEq, DecidableEq

def require (next : Nat) (scope : List Nat) (h : Handle) (target : Option Target) :
    Option (Witness × Nat) := do
  let t ← target
  if h.index = t.index then
    return (⟨next, scope, h, t.instantiate h.actual⟩, next + 1)
  else none

/-- Attempt to move a value mentioning the opaque type into a block.
Re-hiding behind another explicit existential is a distinct operation. -/
def visible (w : Witness) (dest : List Nat) : Prop := ∃ rest, dest = w.scope ++ rest

theorem sealed {next : Nat} {scope : List Nat} {h : Handle} {target : Option Target}
    {w : Witness} {n : Nat} (ok : require next scope h target = some (w, n)) :
    w.token = next ∧ n = next + 1 ∧ w.handle = h ∧ w.scope = scope ∧
    ∃ t, target = some t ∧ h.index = t.index ∧ w.obligations = t.instantiate h.actual := by
  cases target with
  | none => contradiction
  | some t =>
    by_cases same : h.index = t.index
    · simp [require, same] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨rfl, rfl, rfl, rfl, t, rfl, same, rfl⟩
    · simp [require, same] at ok

theorem fresh {start middle stop : Nat} {s t : List Nat} {h k : Handle}
    {x y : Option Target} {a b : Witness}
    (one : require start s h x = some (a, middle))
    (two : require middle t k y = some (b, stop)) : a.token ≠ b.token := by
  rw [(sealed one).1, (sealed two).1, (sealed one).2.1]
  omega

theorem no_escape {parent : List Nat} {iteration : Nat} {w : Witness}
    (here : w.scope = parent ++ [iteration]) : ¬visible w parent := by
  rintro ⟨suffix, eq⟩
  have lengths := congrArg List.length eq
  simp [here] at lengths

/-- Pass the selected obligations to the package-wide post-merge check.
Two uses may depend on each other's headers. Neither can see the answer
to an obligation while producing its own output. -/
def attach (b : Batch) (w : Witness) : Batch :=
  { b with requires := b.requires ++ w.obligations }

theorem schedule_unchanged (b : Batch) (w : Witness) : (attach b w).outputs = b.outputs := rfl

end Evidence

namespace FunctionInput

/-- A borrow belongs to the parameter. The type identity names the
underlying type, so a mutable and a shared borrow can have the same type. -/
inductive Mode where
  | value | ref | refMut
  deriving DecidableEq, Repr

structure Param where
  name : String
  ty : Nat
  mode : Mode
  deriving DecidableEq, Repr

/-- An expansion batch can count modes while reading the signature.
Count queries need neither a filtered array nor a scan per invocation. -/
structure Counts where
  values : Nat
  shared : Nat
  exclusive : Nat
  deriving DecidableEq, Repr

def Counts.add (c : Counts) : Mode → Counts
  | .value => { c with values := c.values + 1 }
  | .ref => { c with shared := c.shared + 1 }
  | .refMut => { c with exclusive := c.exclusive + 1 }

def Counts.select (c : Counts) (keep : Mode → Bool) : Nat :=
  (if keep .value then c.values else 0) +
  (if keep .ref then c.shared else 0) +
  (if keep .refMut then c.exclusive else 0)

theorem add_select (c : Counts) (keep : Mode → Bool) (m : Mode) :
    (c.add m).select keep = c.select keep + (if keep m then 1 else 0) := by
  cases h : keep m <;> cases m <;> simp [Counts.add, Counts.select, h] <;> omega

def count (ps : List Param) (start : Counts := ⟨0, 0, 0⟩) : Counts :=
  ps.foldl (fun c p => c.add p.mode) start

theorem count_from (ps : List Param) (c : Counts) (keep : Mode → Bool) :
    (count ps c).select keep =
      c.select keep + (ps.filter fun p => keep p.mode).length := by
  induction ps generalizing c with
  | nil => simp [count]
  | cons p ps ih =>
    change (count ps (c.add p.mode)).select keep = _
    rw [ih, add_select]
    cases h : keep p.mode <;> simp [List.filter, h] <;> omega

/-- Valid only when the predicate depends on the mode alone. -/
theorem count_filter (ps : List Param) (keep : Mode → Bool) :
    (count ps).select keep = (ps.filter fun p => keep p.mode).length := by
  rw [count_from]
  simp [Counts.select]

private def exampleParams : List Param :=
  [⟨"a", 1, .ref⟩, ⟨"b", 1, .value⟩, ⟨"c", 1, .refMut⟩, ⟨"d", 2, .ref⟩]

example : (count exampleParams).select (· == .ref) = 2 := by decide
example : (count exampleParams).select (· != .value) = 3 := by decide
example : (count []).select (· == .value) = 0 := by decide

/-- A mode test inside a statement repetition can be decided once per
mode. Each arm contains already checked statements. A missing pattern
matches every mode. No match inserts no statements in this position. -/
structure Arm (α : Type) where
  pattern : Option Mode
  statements : List α

def firstArm (mode : Mode) : List (Arm α) → List α
  | [] => []
  | a :: rest =>
    if a.pattern.isNone || a.pattern == some mode then a.statements
    else firstArm mode rest

structure ByMode (α : Type) where
  values : List α
  shared : List α
  exclusive : List α

def prepareModes (arms : List (Arm α)) : ByMode α :=
  ⟨firstArm .value arms, firstArm .ref arms, firstArm .refMut arms⟩

def ByMode.select (table : ByMode α) : Mode → List α
  | .value => table.values
  | .ref => table.shared
  | .refMut => table.exclusive

def ByMode.place (table : ByMode α) (params : List Param) : List α :=
  params.flatMap fun p => table.select p.mode

/-- Placing an arm for each input, in declaration order, agrees with
the direct meaning of $for followed by $match, including empty arms
and repeated patterns. -/
theorem ordered_placement (arms : List (Arm α)) (ps : List Param) :
    (prepareModes arms).place ps = ps.flatMap (fun p => firstArm p.mode arms) := by
  have atMode : (prepareModes arms).select = fun m => firstArm m arms := by
    funext m
    cases m <;> rfl
  simp [ByMode.place, atMode]

private def trace : List (Arm Nat) :=
  [⟨some .value, [1]⟩, ⟨some .ref, [2, 3]⟩, ⟨none, [4]⟩, ⟨some .refMut, [5]⟩]

example : (prepareModes trace).place exampleParams = [2, 3, 1, 4, 2, 3] := by decide
example : (prepareModes trace).place [] = [] := by decide
example : (prepareModes [⟨some .ref, [1]⟩]).place exampleParams = [1, 1] := by decide

/-- Equal mode counts do not license reuse when a generator observes order. -/
example : count exampleParams = count exampleParams.reverse ∧
    (prepareModes trace).place exampleParams ≠ (prepareModes trace).place exampleParams.reverse := by
  decide

/-- A declaration reader sees the resolved function and its public
metadata. The signature ID includes the complete bound contract. The
declaration resolver checks visibility and the runtime function kind. -/
structure View where
  header : Header
  typeCount : Nat
  params : List Param
  attributes : List Nat
  deriving DecidableEq, Repr

def View.modes (v : View) : List Mode := v.params.map (·.mode)

structure Runtime where
  declaration : View
  body : Nat

/-- Arguments are parsed as expressions. Interpret a path only after
looking up the corresponding macro parameter. -/
inductive Argument where
  | name (text : String)
  | path (target : Runtime)
  | other

inductive Role where
  | name
  | declaration

def read (roles : List Role) (args : List Argument) : Option (String × View) :=
  match roles, args with
  | [.name, .declaration], [.name n, .path f]
  | [.declaration, .name], [.path f, .name n] => some (n, f.declaration)
  | _, _ => none

theorem positional (f : Runtime) (n : String) :
    read [.name, .declaration] [.name n, .path f] =
      read [.declaration, .name] [.path f, .name n] := rfl

theorem body_independent (v : View) (a b : Nat) (args : List Role) (n : String)
    (generate : Option (String × View) → α) :
    generate (read args [.name n, .path ⟨v, a⟩]) =
      generate (read args [.name n, .path ⟨v, b⟩]) := by
  cases args with
  | nil => rfl
  | cons role rs =>
    cases rs with
    | nil => cases role <;> rfl
    | cons second tail => cases role <;> cases second <;> cases tail <;> rfl

/-- A forwarded argument is identified by the fresh signature's binder
and position. The source spelling of a formal cannot capture a local. -/
structure Call where
  output : Header
  target : Header
  typeArguments : List (Site × Nat)
  arguments : List (Site × Nat × Mode)

def forward (site : Site) (dest : Slot) (f : View) : Call :=
  { output := ⟨dest, f.header.signature⟩
    target := f.header
    typeArguments := (List.range f.typeCount).map (site, ·)
    arguments := f.modes.zipIdx.map fun (mode, index) => (site, index, mode) }

/-- Every copied type binder is forwarded in order, including those
that cannot be inferred from any of the value arguments. -/
theorem forwarded_types (site : Site) (dest : Slot) (f : View) :
    (forward site dest f).typeArguments.map Prod.snd = List.range f.typeCount := by
  simp [forward, List.map_map, Function.comp_def]

theorem type_scope (site : Site) (dest : Slot) (f : View) (arg : Site × Nat)
    (h : arg ∈ (forward site dest f).typeArguments) :
    arg.1 = site ∧ arg.2 < f.typeCount := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, List.mem_range.mp hi⟩

theorem forwarded_modes (site : Site) (dest : Slot) (f : View) :
    (forward site dest f).arguments.map (·.2.2) = f.modes := by
  simp [forward, List.map_map, Function.comp_def]

theorem no_capture (left right : Site) (x y : Slot) (f g : View)
    (distinct : left ≠ right) (arg : Site × Nat × Mode)
    (member : arg ∈ (forward left x f).arguments) :
    arg ∉ (forward right y g).arguments := by
  intro other
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, _, h⟩ := List.mem_map.mp other
  exact distinct (congrArg Prod.fst h).symm

/-- Generator inputs participate in the ordinary declaration barrier.
A pending slot in the output batch is too late to supply a function. -/
def inputPlan (f : View) (written imported : List Header) : Plan :=
  ⟨written, imported, [⟨1, [f.header]⟩], [], []⟩

example (v : View) : schedule (inputPlan v [] []) = .error (.early 1) := by
  rfl

private def identityInput : View := ⟨⟨⟨0, 0, "id"⟩, 1⟩, 1, [⟨"x", 0, .value⟩], []⟩

example : schedule (inputPlan identityInput [] [identityInput.header]) = .ok [1] := by
  rfl

example : read [.name, .declaration] [.name "new", .other] = none := rfl

/-- Read a named result in a postcondition from the result of this
particular call. A generator has no way to provide an implementation
proof in the signature. The ordinary checker needs the entailment from
the original call's contract for every input on which the new one runs. -/
structure Contract (A B : Type) where
  needs : A → Prop
  gives : A → B → Prop

def satisfies (c : Contract A B) (body : A → B) : Prop :=
  ∀ x, c.needs x → c.gives x (body x)

theorem apply_contract (c : Contract A B) (f : A → B) (valid : satisfies c f)
    (afterCall : A → B → B)
    (proof : ∀ x y, c.needs x → c.gives x y → c.gives x (afterCall x y)) :
    satisfies c (fun x => afterCall x (f x)) :=
  fun x h => proof x (f x) h (valid x h)

theorem direct_call (c : Contract A B) (f : A → B) (valid : satisfies c f) :
    satisfies c (fun x => f x) :=
  apply_contract c f valid (fun _ y => y) (fun _ _ _ given => given)

example : ¬ satisfies (⟨fun _ => True, fun x r => r = x⟩ : Contract Nat Nat)
    (fun _ => 0) := by
  intro h
  exact Nat.zero_ne_one (h 1 trivial)

/-- Implicit contract entries of a generated function (macro.template.proof).
The ordinary checker supplies the visible context, newest first. A goal
number denotes one interned proposition after placement and substitution.
A binder number names the proof already supplied for that proposition. -/
structure Fact where
  binder : Nat
  goal : Nat
  deriving DecidableEq

def exactFact (goal : Nat) (visible : List Fact) : Option Nat :=
  match visible with
  | [] => none
  | f :: rest => if f.goal = goal then some f.binder else exactFact goal rest

theorem exactFact_visible (goal binder : Nat) (visible : List Fact)
    (found : exactFact goal visible = some binder) :
    (⟨binder, goal⟩ : Fact) ∈ visible := by
  induction visible with
  | nil => simp [exactFact] at found
  | cons f rest ih =>
    rcases f with ⟨x, p⟩
    by_cases h : p = goal
    · simp [exactFact, h] at found
      simp [h, found]
    · simp [exactFact, h] at found
      exact List.mem_cons_of_mem _ (ih found)

theorem exactFact_missing (goal : Nat) (visible : List Fact) :
    exactFact goal visible = none ↔ ∀ f ∈ visible, f.goal ≠ goal := by
  induction visible with
  | nil => simp [exactFact]
  | cons f rest ih =>
    by_cases h : f.goal = goal <;> simp [exactFact, h, ih]

example : exactFact 4 [⟨3, 5⟩, ⟨2, 4⟩, ⟨1, 4⟩] = some 2 := rfl
example : exactFact 4 [⟨3, 5⟩] = none := rfl

end FunctionInput

namespace Initializers

/-- A move from a subject into a field of the same subject. A field's
identity is the subject and ordinal, even when two fields have the same type. -/
structure Move where
  subject : Nat
  destination : Nat
  source : Nat
  field : Field
  deriving BEq

def rebuild (s i : Nat) : List Field → List Move
  | [] => []
  | f :: fs => ⟨s, i, i, f⟩ :: rebuild s (i+1) fs

/-- Consume the current subject declaration and the proposed moves in
lockstep. This rejects stale types and incomplete runs as well as repeated
moves. A field moved once needs no Copy or Discard evidence. -/
def consume (s i : Nat) : List Field → List Move → Option (List Field)
  | [], [] => some []
  | f :: fs, m :: ms => do
    guard (m.subject == s && m.destination == i && m.source == i)
    guard (m.field.name == f.name && m.field.type == f.type)
    let rest ← consume s (i+1) fs ms
    return m.field :: rest
  | _, _ => none

theorem rebuilt (s i : Nat) (fs : List Field) :
    consume s i fs (rebuild s i fs) = some fs := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih => simp [rebuild, consume, guard, ih]

/-- Every accepted plan moves precisely the declared fields, and the
result has exactly the description of the subject. -/
theorem exact_moves {s i : Nat} {fs : List Field} {ms : List Move} {out : List Field}
    (h : consume s i fs ms = some out) : ms = rebuild s i fs ∧ out = fs := by
  induction fs generalizing i ms out with
  | nil =>
    cases ms <;> simp_all [consume, rebuild]
  | cons f fs ih =>
    cases ms with
    | nil => simp [consume] at h
    | cons m ms =>
      rcases f with ⟨key, ty⟩
      rcases m with ⟨owner, dest, src, ⟨k, t⟩⟩
      simp [consume, guard, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ho, hd, hs⟩, ⟨hk, ht⟩, rest, accepted, result⟩ := h
      obtain ⟨plan, fields⟩ := ih accepted
      simp [rebuild, ho, hd, hs, hk, ht, plan, ← result, fields]

theorem move_once (s i : Nat) (fs : List Field) :
    (rebuild s i fs).map Move.source = List.range' i fs.length := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih => simp [rebuild, ih, List.range']

end Initializers

end Reference.MacroDecls

namespace Reference.MacroDecls.ResultCount

/-- The producer has already type-checked the operand as usize. Only
an earlier integer in the selected constructor can fill its count. -/
def select (values : List (Option Nat)) (result slot limit : Nat) : Option Nat := do
  guard (slot < result)
  let some n ← values[slot]? | none
  guard (n ≤ limit)
  return n

/-- Reuse of an expression body must preserve its published type. -/
def publish (count : Nat) (entries : List α) : Option (Vector α count) :=
  if h : entries.length = count then some ⟨entries.toArray, by simp [h]⟩ else none

theorem stable (before after : Nat) (entries : List α)
    (ok : (publish before entries).isSome) :
    (publish after entries).isSome ↔ before = after := by
  simp [publish] at ok ⊢
  simp_all

end Reference.MacroDecls.ResultCount

namespace Reference.MacroDecls.SubjectType

/-- The formal is the resolved type binder of the subject parameter.
A quotation may mention that binder more than once. A different local
cannot escape its scope by having the same spelling. -/
inductive Leaf where
  | fixed (item : Nat)
  | parameter (binder : Nat)
  deriving DecidableEq

def place (formal actual : Nat) : Leaf → Option Nat
  | .fixed item => some item
  | .parameter binder => if binder = formal then some actual else none

theorem escape (formal actual other : Nat) (h : other ≠ formal) :
    place formal actual (.parameter other) = none := by
  simp [place, h]

/-- Renumbering the written index after the declaration batch gives
the same references as renumbering each resolved input before placement. -/
def renumber (f : Nat → Nat) : Leaf → Leaf
  | .fixed id => .fixed (f id)
  | .parameter b => .parameter b

theorem stable (formal actual : Nat) (f : Nat → Nat) (xs : List Leaf) :
    (xs.mapM (place formal actual)).map (List.map f) =
      (xs.map (renumber f)).mapM (place formal (f actual)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, ← ih]
    cases xs.mapM (place formal actual) <;> cases x <;> simp [place, renumber] <;> split <;> simp

end Reference.MacroDecls.SubjectType

namespace Reference.MacroDecls.ItemSequence

/-- A checked constructor determines what may consume its result.
The evaluated spelling is separate from the source identity. -/
inductive Category where
  | method | record
  deriving DecidableEq, Repr

structure Selected where
  site : Nat
  name : String

def accept (table : Nat → Option Category) (target : Category)
    (xs : List Selected) : Option (List Selected) :=
  if xs.all (fun x => decide (table x.site = some target)) then some xs else none

theorem exact (table : Nat → Option Category) (target : Category) (xs ys : List Selected)
    (ok : accept table target xs = some ys) :
    xs = ys ∧ ∀ x ∈ ys, table x.site = some target := by
  unfold accept at ok
  split at ok <;> simp_all [List.all_eq_true]

theorem no_method_capture (table : Nat → Option Category) (xs : List Selected)
    (x : Selected) (mem : x ∈ xs) (record : table x.site = some .record) :
    accept table .method xs = none := by
  unfold accept
  split
  · rename_i h
    have ok := (List.all_eq_true.mp h) x mem
    simp [record] at ok
  · rfl

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls

/-- Binding a selector as an assignment target only chooses a place.
The ordinary assignment checker still checks its full type, mutability
and permission to overwrite the old value. -/
def assignmentTarget (fields : List FieldPlan) (key : FieldOrigin)
    (f : Field) (canAssign : PlacedSlot → Bool) : Option PlacedSlot := do
  let p ← checkSelector fields key
  let dest := p.place f
  if canAssign dest then some dest else none

theorem assigned_slot {fields : List FieldPlan} {key : FieldOrigin}
    {fs : List Field} {f : Field} (present : f ∈ fs) {canAssign : PlacedSlot → Bool}
    {slot : PlacedSlot} (ok : assignmentTarget fields key f canAssign = some slot) :
    slot.origin = key ∧ slot ∈ slots fields fs ∧ canAssign slot = true := by
  unfold assignmentTarget at ok
  cases h : checkSelector fields key with
  | none => simp [h] at ok
  | some p =>
    have valid := placed_selector h present
    cases permitted : canAssign (p.place f) <;> simp [h, permitted] at ok
    subst slot
    exact ⟨valid.1, valid.2, permitted⟩

end Reference.MacroDecls

namespace Reference.MacroDecls.ItemSequence

/-- A single declaration handle has a checked kind and exactly one site.
Constructing the handle does not publish it. Only returned sites are visible. -/
def singleton (table : Nat → Option Category) (target : Category)
    (xs : List Selected) : Option Selected :=
  match accept table target xs with
  | some [x] => some x
  | _ => none

theorem singleton_exact {table : Nat → Option Category} {target : Category}
    {xs : List Selected} {x : Selected} (ok : singleton table target xs = some x) :
    xs = [x] ∧ table x.site = some target := by
  unfold singleton at ok
  split at ok
  · rename_i y h
    cases ok
    obtain ⟨eq, all⟩ := exact table target xs [x] h
    exact ⟨eq, all x (by simp)⟩
  · contradiction

theorem unpublished {table : Nat → Option Category} {xs ys : List Selected}
    {x : Selected} (ok : accept table .record xs = some ys)
    (absent : ∀ y ∈ xs, y.site ≠ x.site) : ∀ y ∈ ys, y.site ≠ x.site := by
  rw [← (exact table .record xs ys ok).1]
  exact absent

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls.ItemSequence

/-- Splicing a checked singleton into the matching list preserves the
original site and evaluated spelling. No new constructor runs. -/
theorem splice_singleton {table : Nat → Option Category} {target : Category}
    {xs : List Selected} {x : Selected} (ok : singleton table target xs = some x) :
    accept table target [x] = some xs := by
  obtain ⟨eq, kind⟩ := singleton_exact ok
  simp [accept, eq, kind]

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls

/-- Presence of a nested derive argument is separate from the contents
of its list. An option named derive does not supply such a list. -/
inductive UseArgument where
  | option (key : String)
  | derives (atSite : Nat) (traits : List Nat)

def unexpectedDerives (hasSlot : Bool) : List UseArgument → Option Nat
  | [] => none
  | .option _ :: rest => unexpectedDerives hasSlot rest
  | .derives site _ :: _ => if hasSlot then none else some site

theorem no_slot_reports_first_list (keys : List String) (site : Nat)
    (traits : List Nat) (rest : List UseArgument) :
    unexpectedDerives false (keys.map UseArgument.option ++ .derives site traits :: rest)
      = some site := by
  induction keys with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem options_alone (slot : Bool) (keys : List String) :
    unexpectedDerives slot (keys.map UseArgument.option) = none := by
  induction keys with
  | nil => rfl
  | cons _ _ ih => exact ih

end Reference.MacroDecls

namespace Reference.MacroDecls.ArmSequence

/-- Each arm keeps its own pattern scope. Its input and output types
come from checking the pattern and body at the definition. Empty lists
have no effect on either the order or the type obligations. -/
structure Arm where
  site : Nat
  /-- Only a wildcard has no input constraint. -/
  input : Option Nat
  output : Nat
  scope : Nat

def place (input output : Nat) (pieces : List (List Arm)) : Option (List Arm) :=
  let arms := pieces.flatten
  if arms.all (fun a => a.input.all (· == input) && a.output == output)
  then some arms else none

theorem checked_order {i o : Nat} {pieces : List (List Arm)} {arms : List Arm}
    (ok : place i o pieces = some arms) :
    arms = pieces.flatten ∧ ∀ a ∈ arms, (∀ t ∈ a.input, t = i) ∧ a.output = o := by
  simp only [place] at ok
  split at ok
  · rename_i valid
    cases ok
    exact ⟨rfl, fun a mem => by
      have yes := (List.all_eq_true.mp valid) a mem
      cases h : a.input <;> simp_all⟩
  · contradiction

theorem append (i o : Nat) (xs ys : List (List Arm)) :
    place i o (xs ++ ys) = (do
      let left ← place i o xs
      let right ← place i o ys
      return left ++ right) := by
  simp only [place, List.flatten_append, List.all_append]
  cases xs.flatten.all (fun a => a.input.all (· == i) && a.output == o) <;>
    cases ys.flatten.all (fun a => a.input.all (· == i) && a.output == o) <;> rfl

end Reference.MacroDecls.ArmSequence

namespace Reference.MacroDecls.SubjectEntries

/-- Fields and variants share an ordered representation in the guest.
The descriptor determines which projection can produce it. -/
inductive Axis where
  | fields | variants
  deriving DecidableEq

structure View (α : Type) where
  axis : Axis
  entries : List α

def project (requested : Axis) (view : View α) : Option (List α) :=
  if view.axis = requested then some view.entries else none

theorem projection_exact {requested : Axis} {view : View α} {xs : List α}
    (ok : project requested view = some xs) :
    view.axis = requested ∧ xs = view.entries := by
  unfold project at ok
  split at ok
  · cases ok
    exact ⟨by assumption, rfl⟩
  · contradiction

theorem not_fields (xs : List α) :
    project .fields ⟨.variants, xs⟩ = none := by rfl

end Reference.MacroDecls.SubjectEntries

namespace Reference.MacroDecls.Binding

/-- The guest receives the ordinal and arity. The payload types stay
with the declaration. Each invocation allocates a distinct pattern. -/
structure Bound where
  ordinal : Nat
  arity : Nat
  identity : Nat

def bind (arities : List Nat) (ordinal next : Nat) : Option Bound :=
  arities[ordinal]?.map fun n => ⟨ordinal, n, next⟩

theorem authorized {xs i k b} (h : bind xs i k = some b) :
    xs[b.ordinal]? = some b.arity ∧ b.identity = k := by
  unfold bind at h
  cases hx : xs[i]? with
  | none => simp [hx] at h
  | some n =>
    simp [hx] at h
    subst b
    exact ⟨hx, rfl⟩

theorem instantiate_arity {α β : Type} (instantiate : α → β) (payloads : List (List α)) :
    (payloads.map (List.map instantiate)).map List.length = payloads.map List.length := by
  simp [List.map_map, Function.comp_def]

theorem fresh {xs i j k l a b} (ha : bind xs i k = some a)
    (hb : bind xs j l = some b) (later : k < l) : a.identity ≠ b.identity := by
  rw [(authorized ha).2, (authorized hb).2]
  exact Nat.ne_of_lt later

/-- A requirement on a bound expression observes its type at the
    destination. The checked handle still denotes the same local. -/
def requirePayload (layout : List (List Nat)) (b : Bound) (field : Nat)
    (meets : Nat → Bool) : Option (Nat × Nat) := do
  let row ← layout[b.ordinal]?
  let ty ← row[field]?
  if row.length == b.arity && meets ty then some (b.identity + 1 + field, ty) else none

theorem checked_payload {layout b field meets key ty}
    (ok : requirePayload layout b field meets = some (key, ty)) :
    key = b.identity + 1 + field ∧ meets ty = true ∧
    ∃ row, layout[b.ordinal]? = some row ∧ row.length = b.arity ∧ row[field]? = some ty := by
  unfold requirePayload at ok
  cases h : layout[b.ordinal]? with
  | none => simp [h] at ok
  | some row =>
    cases t : row[field]? with
    | none => simp [h, t] at ok
    | some actual =>
      by_cases size : row.length = b.arity <;> by_cases met : meets actual = true <;>
        simp [h, t, size, met] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨rfl, met, row, rfl, size, t⟩

#guard requirePayload [[1, 2]] ⟨0, 2, 5⟩ 1 (· == 2) == some (7, 2)
#guard requirePayload [[1, 3]] ⟨0, 2, 5⟩ 1 (· == 2) == none
#guard requirePayload [[1, 2]] ⟨0, 2, 5⟩ 2 (fun _ => true) == none

/-- A shared argument may use the expected type of another opened
    witness. The destination must still resolve the binding and type. -/
def lendPayload (locals : Nat → Option Nat) (handle expected : Nat) : Bool :=
  locals handle == some expected

theorem lend_exact {locals key expected}
    (ok : lendPayload locals key expected = true) : locals key = some expected := by
  simpa [lendPayload] using ok

#guard lendPayload (fun _ => some 2) 7 2
#guard !lendPayload (fun _ => some 3) 7 2
#guard !lendPayload (fun _ => none) 7 2

/-- A constructor descriptor indexes only the final input range.
    Compare every placed argument with the instantiated payload layout
    before publishing the variant in the destination. -/
def construct (layout : List (List Nat)) (base handle : Nat) (actual : List Nat) : Option Nat :=
  if layout.length ≤ base ∧ base - layout.length ≤ handle ∧ handle < base then
    let ordinal := handle - (base - layout.length)
    if layout[ordinal]? = some actual then some ordinal else none
  else none

theorem construct_exact {layout base handle actual tag}
    (ok : construct layout base handle actual = some tag) :
    handle < base ∧ base - layout.length ≤ handle ∧ layout[tag]? = some actual := by
  unfold construct at ok
  split at ok
  · rename_i valid
    dsimp at ok
    split at ok
    · rename_i same
      cases ok
      exact ⟨valid.2.2, valid.2.1, same⟩
    · contradiction
  · contradiction

#guard construct [[], [1, 2]] 5 3 [] == some 0
#guard construct [[], [1, 2]] 5 4 [1, 2] == some 1
#guard construct [[], [1, 2]] 5 2 [] == none
#guard construct [[], [1, 2]] 5 4 [2, 1] == none
#guard construct [[], [1, 2]] 5 4 [1] == none

/-- The expected output controls the payload view. A constructor reads
    the same input ordinal in either view and checks every argument. -/
def constructView (view : Nat → Nat) (layout : List (List Nat))
    (base handle : Nat) (actual : List Nat) : Option Nat :=
  construct (layout.map (List.map view)) base handle actual

theorem constructView_exact {view layout base handle actual tag}
    (ok : constructView view layout base handle actual = some tag) :
    ∃ fields, layout[tag]? = some fields ∧ fields.map view = actual := by
  have atTag := (construct_exact ok).2.2
  rw [List.getElem?_map] at atTag
  cases h : layout[tag]? with
  | none => simp [h] at atTag
  | some fields =>
    exact ⟨fields, rfl, by simpa [h] using atTag⟩

#guard constructView Nat.succ [[1, 2]] 4 3 [2, 3] == some 0
#guard constructView Nat.succ [[1, 2]] 4 3 [1, 2] == none
#guard constructView id [[1, 2]] 4 3 [2, 3] == none

/-- Only a derived subject permits model construction. Distinct payload
    types can have the same model type. -/
def constructModel (derived : Bool) (model : Nat → Nat) (layout : List (List Nat))
    (base handle : Nat) (actual : List Nat) : Option Nat :=
  if derived then constructView model layout base handle actual else none

theorem constructModel_exact {derived model layout base handle actual tag}
    (ok : constructModel derived model layout base handle actual = some tag) :
    derived = true ∧ ∃ fields, layout[tag]? = some fields ∧ fields.map model = actual := by
  cases derived with
  | false => simp [constructModel] at ok
  | true => exact ⟨rfl, constructView_exact (by simpa [constructModel] using ok)⟩

#guard constructModel false Nat.succ [[]] 1 0 [] == none
#guard constructModel true (fun _ => 7) [[1, 2]] 1 0 [7, 7] == some 0
#guard constructModel true (fun _ => 7) [[1, 2]] 1 0 [7, 2] == none

-- Concatenating generated arms preserves the original bindings and
-- source order. Coverage is checked once on the entire match.
theorem join_arm_bindings (left right : List Bound) :
    (left ++ right).map Bound.identity = left.map Bound.identity ++ right.map Bound.identity :=
  List.map_append

end Reference.MacroDecls.Binding

namespace Reference.MacroDecls.Binding

/-- A guard may fail. A list without a written fallback must include
an unguarded arm for each ordinal of its actual destination. -/
def covered (count : Nat) (arms : List (Nat × Bool)) : Bool :=
  (List.range count).all fun i => arms.contains (i, false)

theorem complete {count arms} (ok : covered count arms = true) :
    ∀ i < count, (i, false) ∈ arms := by
  simp [covered, List.all_eq_true] at ok
  exact ok

example : covered 2 [(1, false), (0, false)] = true := by decide
example : covered 2 [(0, false), (1, true)] = false := by decide
example : covered 2 [(0, false), (0, false)] = false := by decide

end Reference.MacroDecls.Binding

namespace Reference.MacroDecls.Binding

/-- A payload reference must name this binding, with a valid ordinal.
The type of the expression comes from the consuming declaration. -/
def payload (b : Bound) (types : List Nat) (owner field : Nat) : Option Nat :=
  if owner = b.identity ∧ field < b.arity then types[field]? else none

theorem same_binding {b ts owner field ty}
    (ok : payload b ts owner field = some ty) :
    owner = b.identity ∧ field < b.arity ∧ ts[field]? = some ty := by
  unfold payload at ok
  split at ok
  · rename_i h
    exact ⟨h.1, h.2, ok⟩
  · contradiction

end Reference.MacroDecls.Binding

namespace Reference.MacroDecls.ModelOrigin

/-- Under gen.derive.model an explicit Model derive is optional.
Written replacements for the subject override the default regardless
of their position relative to the derive. -/
def permits (subject : Nat) (replacements : List Nat) : Bool :=
  !replacements.contains subject

theorem structural_iff (s : Nat) (xs : List Nat) :
    permits s xs = true ↔ s ∉ xs := by simp [permits]

theorem written (s : Nat) (xs ys : List Nat) :
    permits s (xs ++ s :: ys) = false := by simp [permits]

end Reference.MacroDecls.ModelOrigin

namespace Reference.MacroDecls.FieldResult

/-- A quotation can use the hidden field type internally. Its outward
index must mention only parameters in scope before opening the witness. -/
def close (outer : Nat) (mentions : List Nat) : Bool :=
  mentions.all (· < outer)

theorem cannot_escape {outer indices} (ok : close outer indices = true)
    (hidden : Nat) (fresh : outer ≤ hidden) : hidden ∉ indices := by
  intro found
  have lt := List.all_eq_true.mp ok hidden found
  simp at lt
  exact Nat.not_lt_of_ge fresh lt

end Reference.MacroDecls.FieldResult

namespace Reference.MacroDecls.LogicalHole

inductive Role where
  | runtime | proposition | proof
  deriving DecidableEq

def place (expected : Nat) (actual : Nat × Role) : Option (Nat × Role) :=
  if actual = (expected, .proposition) then some actual else none

theorem proposition_only {n a value} (ok : place n a = some value) :
    value = (n, Role.proposition) := by
  unfold place at ok
  split at ok
  · cases ok
    assumption
  · contradiction

end Reference.MacroDecls.LogicalHole

namespace Reference.MacroDecls.LogicalHole

/-- The actual proposition travels with a computed proof. Resolving
the hole grants no equality with the caller's requested proposition. -/
def asProof (actual : Nat × Role) : Option (Nat × Role) :=
  if actual.2 = .proof then some actual else none

theorem preserve_claim {actual value} (ok : asProof actual = some value) :
    actual = value ∧ value.2 = .proof := by
  unfold asProof at ok
  split at ok
  · cases ok
    exact ⟨rfl, by assumption⟩
  · contradiction

end Reference.MacroDecls.LogicalHole

namespace Reference.MacroDecls.ModelOrigin

/-- Opening a relation needs permission at the definition and evidence
at the destination. Permission never supplies a relation or a proof. -/
def opening (required : Bool) (subject : Nat) (replacements : List Nat)
    (relation : Option Nat) : Option Nat :=
  if required && permits subject replacements then relation else none

theorem opening_checked {r s xs d i} (placed : opening r s xs d = some i) :
    r = true ∧ s ∉ xs ∧ d = some i := by
  unfold opening at placed
  split at placed
  · rename_i allowed
    simp [permits] at allowed
    exact ⟨allowed.1, allowed.2, placed⟩
  · contradiction

end Reference.MacroDecls.ModelOrigin

namespace Reference.MacroDecls.FragmentReceiver

/-- A fragment has no receiver value during evaluation. Only a destination
method on the same subject can supply the local that a read denotes. -/
def resolve (subject : Nat) (receiver : Option (Nat × Nat)) : Option Nat :=
  receiver.bind fun (ty, slot) => if subject == ty then some slot else none

theorem receiver_required {subject receiver slot}
    (ok : resolve subject receiver = some slot) :
    receiver = some (subject, slot) := by
  cases receiver with
  | none => contradiction
  | some pair =>
    rcases pair with ⟨ty, localId⟩
    simp_all [resolve]

end Reference.MacroDecls.FragmentReceiver

namespace Reference.MacroDecls.FieldResult

/-- A descriptor opens a field type without granting any methods. Only
an explicit checked requirement supplies interfaces to the quote. -/
def available (witness : Option (List Nat)) (required : Nat) : Bool :=
  (witness.getD []).contains required

theorem descriptor_only (required : Nat) :
    available none required = false := by rfl

end Reference.MacroDecls.FieldResult

namespace Reference.MacroDecls.Pending

/-- A declaration name known before checking the producer can explain a
failed lookup. It never supplies a binding, even in the producer itself. -/
inductive Lookup where
  | resolved (id : Nat)
  | pending
  | missing

def classify (written : Option Nat) (candidate : Bool) : Lookup :=
  match written with
  | some id => .resolved id
  | none => if candidate then .pending else .missing

theorem written_only (w : Option Nat) (candidate : Bool) (i : Nat) :
    classify w candidate = .resolved i ↔ w = some i := by
  cases w <;> cases candidate <;> simp [classify]

end Reference.MacroDecls.Pending

namespace Reference.MacroDecls.ParameterFragments

/-- The name is evaluated. Trait identities come only from a checked
    parameter quotation. Sequence concatenation preserves repetitions. -/
structure Entry where
  name : String
  bounds : List Nat
  deriving BEq

inductive Fragment where
  | empty
  | one (site : Nat) (name : String)
  | append (left right : Fragment)

def read (sites : List (List Nat)) : Fragment → Option (List Entry)
  | .empty => some []
  | .one site name => do
    let bounds ← sites[site]?
    return [⟨name, bounds⟩]
  | .append a b => do
    let left ← read sites a
    let right ← read sites b
    return left ++ right

theorem read_append (sites : List (List Nat)) (a b : Fragment) (xs : List Entry) :
    read sites (.append a b) = some xs ↔
    ∃ l r, read sites a = some l ∧ read sites b = some r ∧ l ++ r = xs := by
  cases ha : read sites a <;> cases hb : read sites b <;> simp [read, ha, hb]

theorem at_site (sites : List (List Nat)) (i : Nat) (n : String) (bs : List Nat) :
    read sites (.one i n) = some [⟨n, bs⟩] ↔ sites[i]? = some bs := by
  cases h : sites[i]? <;> simp [read, h]

private def trials : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, seed =>
    let k := (1103515245 * seed + 12345) % 2147483648
    let table := [[], [k]]
    let a := Fragment.one 0 "T"
    let b := Fragment.one 1 "T"
    read table (.append b a) == some [⟨"T",[k]⟩,⟨"T",[]⟩] &&
    (read table (.append b (.one (k+2) "T"))).isNone &&
    trials fuel k
#guard trials 128 47

end Reference.MacroDecls.ParameterFragments

namespace Reference.MacroDecls.ParameterFragments

/-- Decl exposes the same parameter sequence through a shared helper,
    without granting either struct fields or enum payloads. -/
inductive SubjectView where
  | record (parameters : List Entry) (fields : List String)
  | enumeration (parameters : List Entry) (variants : List (String × Nat))

def SubjectView.parameters : SubjectView → List Entry
  | .record ps _ | .enumeration ps _ => ps

def SubjectView.recordView : SubjectView → Option (List Entry × List String)
  | .record ps fs => some (ps, fs)
  | .enumeration .. => none

def SubjectView.enumView : SubjectView → Option (List Entry × List (String × Nat))
  | .record .. => none
  | .enumeration ps vs => some (ps, vs)

/-- A whole record pattern inside a selected declaration fragment needs
both the derived model and a record at the destination. Merely having a
single variant does not make an enumeration a product. -/
def SubjectView.wholeRecord (s : SubjectView) (required : Bool) (id : Nat)
    (written : List Nat) : Option (List Entry × List String) :=
  if required && ModelOrigin.permits id written then s.recordView else none

theorem whole_record_checked {s : SubjectView} {r id written ps fs}
    (ok : s.wholeRecord r id written = some (ps, fs)) :
    r = true ∧ id ∉ written ∧ s = .record ps fs := by
  unfold SubjectView.wholeRecord at ok
  split at ok
  · rename_i allowed
    simp [ModelOrigin.permits] at allowed
    refine ⟨allowed.1, allowed.2, ?_⟩
    cases s <;> simp [SubjectView.recordView] at ok
    rw [ok.1, ok.2]
  · contradiction

/-- In a checked record template, matching the whole subject snapshot
needs the subject binder, not just another type with the same fields. -/
def SubjectView.snapshotPattern (s : SubjectView) (subject scrutinee pattern : Nat) :=
  if scrutinee = subject ∧ pattern = subject then s.recordView else none

theorem snapshot_pattern_checked {s : SubjectView} {id scrutinee pattern ps fs}
    (ok : s.snapshotPattern id scrutinee pattern = some (ps, fs)) :
    scrutinee = id ∧ pattern = id ∧ s = .record ps fs := by
  unfold SubjectView.snapshotPattern at ok
  split at ok
  · rename_i h
    refine ⟨h.1, h.2, ?_⟩
    cases s <;> simp [SubjectView.recordView] at ok
    rw [ok.1, ok.2]
  · contradiction

#guard (SubjectView.record [] []).snapshotPattern 0 0 0 == some ([], [])
#guard (SubjectView.record [] []).snapshotPattern 0 0 1 == none
#guard (SubjectView.enumeration [] []).snapshotPattern 0 0 0 == none

theorem unique_shape (s : SubjectView) :
    s.recordView.isSome = !s.enumView.isSome := by
  cases s <;> rfl

#guard (SubjectView.record [] []).recordView == some ([], [])
#guard (SubjectView.enumeration [] []).enumView == some ([], [])

theorem common_parameters (ps : List Entry) (fs : List String) (vs : List (String × Nat)) :
    (SubjectView.record ps fs).parameters = (SubjectView.enumeration ps vs).parameters := rfl

/-- Validate a parameter sequence against the ordered subject binders.
    Adding a bound never erases a bound from the subject. -/
def attach (subject generated : List Entry) : Option (List Entry) :=
  if subject.map Entry.name == generated.map Entry.name then
    some (List.zipWith (fun s g => ⟨s.name, (s.bounds ++ g.bounds).eraseDups⟩) subject generated)
  else none

theorem singleton_bound (name : String) (s g : List Nat) (t : Nat) :
    t ∈ ((attach [⟨name,s⟩] [⟨name,g⟩]).getD []).flatMap Entry.bounds ↔
      t ∈ s ∨ t ∈ g := by
  simp [attach, List.mem_eraseDups]

-- The implementation and its methods share a dictionary prefix.
-- Already inherited obligations keep their first position.
#guard attach [⟨"T",[4,1]⟩] [⟨"T",[4,2,1]⟩] == some [⟨"T",[4,1,2]⟩]
#guard attach [⟨"T",[]⟩] [] == none
#guard attach [⟨"T",[]⟩,⟨"U",[]⟩] [⟨"U",[]⟩,⟨"T",[]⟩] == none
#guard attach [⟨"T",[]⟩,⟨"U",[]⟩] [⟨"T",[]⟩,⟨"T",[]⟩] == none

end Reference.MacroDecls.ParameterFragments

namespace Reference.MacroDecls.MemberSites

/-- A helper owns its quotation. The entry can select a site only from
the checked definitions reachable along evaluation edges. -/
structure Site where
  owner : Nat
  file : Nat
  node : Nat
  deriving DecidableEq, BEq

def available (reachable : List Nat) (checked : List Site) : List Site :=
  checked.filter fun s => reachable.contains s.owner

theorem origin (reachable : List Nat) (checked : List Site) (s : Site) :
    s ∈ available reachable checked ↔ s ∈ checked ∧ s.owner ∈ reachable := by
  simp [available]

#guard available [2, 4] [⟨2,1,3⟩, ⟨3,1,3⟩, ⟨4,2,3⟩] == [⟨2,1,3⟩, ⟨4,2,3⟩]

end Reference.MacroDecls.MemberSites

namespace Reference.MacroDecls.MemberSites

/-- Written members already have signatures in the selected implementation.
Only a spliced list contributes new signatures. -/
def additional (written : Option (List String)) (selected : List String) :
    Option (List String) :=
  match written with
  | none => some selected
  | some names => if names = selected then some [] else none

theorem written_once (names selected : List String) :
    additional (some names) selected = some [] ↔ names = selected := by
  simp [additional]

#guard additional (some ["x"]) ["y"] == none
#guard additional none ["x", "y"] == some ["x", "y"]

end Reference.MacroDecls.MemberSites

namespace Reference.MacroDecls.ClosedTypes

/-- Type quotations retain resolved identities. The evaluator can pass a
handle, but it cannot observe the spelling or the shape of its payload. -/
inductive Shape where
  | primitive (builtin : Nat)
  | tuple (parts : List Shape)
  deriving Repr

def resolve (table : List Shape) (handle : Nat) : Option Shape := table[handle]?

theorem forward (table : List Shape) (handle : Nat) (more : List Shape)
    (h : handle < table.length) :
    resolve (table ++ more) handle = resolve table handle := by
  simp [resolve, List.getElem?_append_left h]

end Reference.MacroDecls.ClosedTypes

namespace Reference.MacroDecls.Initializers

/-- The subject fixes a unique slot and a type for each field. A checked
expression can compute the value in a different order, but its instantiated
result must agree with its destination and cover that destination once. -/
abbrev Entry := Nat × Nat

def valid (layout values : List Entry) : Prop :=
  (layout.map Prod.fst).Nodup ∧ values.Perm layout

theorem no_duplicate (layout values : List Entry) (h : valid layout values) :
    (values.map Prod.fst).Nodup :=
  (h.2.map Prod.fst).nodup_iff.mpr h.1

theorem field_matches (layout values : List Entry) (h : valid layout values)
    (field ty : Nat) : (field, ty) ∈ values ↔ (field, ty) ∈ layout :=
  h.2.mem_iff

end Reference.MacroDecls.Initializers

namespace Reference.MacroDecls.Initializers

inductive Agree {α : Type} : List α → List α → Prop where
  | nil : Agree [] []
  | cons {x y : α} {xs ys : List α} : x = y → Agree xs ys → Agree (x :: xs) (y :: ys)

/-- Matching both derived products reduces model equality to the
per-field equalities supplied by the caller. No claim is made for a
type with a user-defined model. -/
theorem product_eq {α : Type} {xs ys : List α}
    (fields : Agree xs ys) : xs = ys := by
  induction fields with
  | nil => rfl
  | cons h _ ih => simp [h, ih]

end Reference.MacroDecls.Initializers

namespace Reference.MacroDecls.Constants

/-- A scalar hole can supply the body of a value declaration. Its name,
namespace and signature remain those of the checked quotation. -/
def fill (site : Nat) (header : Header) (limit : Nat) (operand : Option Nat) :
    Option Output := do
  let value ← operand
  if value < limit then return ⟨site, header, value⟩ else none

theorem checked {site limit : Nat} {header : Header} {operand : Option Nat} {o : Output}
    (ok : fill site header limit operand = some o) :
    o.localKey = site ∧ o.header = header ∧ operand = some o.body ∧ o.body < limit := by
  cases operand with
  | none => simp [fill] at ok
  | some n =>
    by_cases h : n < limit
    · simp [fill, h] at ok
      subst o
      simp [h]
    · simp [fill, h] at ok

example : fill 0 ⟨⟨1, 0, "size"⟩, 3⟩ 256 (some 256) = none := by decide
example : fill 0 ⟨⟨1, 0, "size"⟩, 3⟩ 256 (some 43) =
    some ⟨0, ⟨⟨1, 0, "size"⟩, 3⟩, 43⟩ := by decide

end Reference.MacroDecls.Constants

namespace Reference.MacroDecls.ItemSequence

/-- A quote site may be evaluated many times. An implementation refers
to one evaluated record handle, even if two results have the same name.
Look in the whole returned sequence so order does not affect lookup. -/
def attach (table : Nat → Option Category) (records : List (Nat × Selected))
    (receiver : Nat) (methods : List Selected) : Option (Selected × List Selected) := do
  let [(_, target)] := records.filter (fun r => r.1 == receiver) | none
  guard (table target.site = some .record)
  let checked ← accept table .method methods
  return (target, checked)

theorem attach_exact {table : Nat → Option Category} {records : List (Nat × Selected)}
    {receiver : Nat} {methods checked : List Selected} {target : Selected}
    (ok : attach table records receiver methods = some (target, checked)) :
    records.filter (fun r => r.1 == receiver) = [(receiver, target)] ∧
    table target.site = some .record ∧ methods = checked ∧
    ∀ m ∈ checked, table m.site = some .method := by
  unfold attach at ok
  split at ok
  · rename_i id record h
    have mem : (id, record) ∈ records.filter (fun r => r.1 == receiver) := by simp [h]
    have eq : id = receiver := by simpa using (List.mem_filter.mp mem).2
    simp [guard, Option.bind_eq_some_iff] at ok
    grind [exact]
  · contradiction

private def outputKind : Nat → Option Category
  | 0 => some .record
  | 1 => some .method
  | _ => none

example : (attach outputKind [(4, ⟨0, "View"⟩)] 5 [⟨1, "get"⟩]).isNone := by decide
example : (attach outputKind [(4, ⟨0, "View"⟩)] 4 [⟨1, "get"⟩]).isSome := by decide
example : (attach outputKind [(4, ⟨0, "View"⟩)] 4 [⟨0, "get"⟩]).isNone := by decide
example : (attach outputKind [(4, ⟨0, "A"⟩), (4, ⟨0, "B"⟩)] 4 []).isNone := by decide

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls.ItemSequence

/-- A generated field selector is scoped to the actual receiver layout.
The type of a projected input field uses a separate ordinal space. -/
inductive Capture where
  | inputType (ordinal : Nat)
  | selector (handle : Nat)

def project (inputs : List Nat) (layout : List (Nat × Selected)) :
    Capture → Option (Sum Nat Selected)
  | .inputType i => Sum.inl <$> inputs[i]?
  | .selector handle => do
    let [(_, field)] := layout.filter (fun entry => entry.1 == handle) | none
    return .inr field

theorem selector_exact {inputs : List Nat} {layout : List (Nat × Selected)}
    {handle : Nat} {field : Selected}
    (ok : project inputs layout (.selector handle) = some (.inr field)) :
    layout.filter (fun entry => entry.1 == handle) = [(handle, field)] := by
  simp only [project] at ok
  split at ok
  · rename_i id slot h
    have mem : (id, slot) ∈ layout.filter (fun entry => entry.1 == handle) := by simp [h]
    have eq : id = handle := by simpa using (List.mem_filter.mp mem).2
    simp at ok
    simp [h, eq, ok]
  · contradiction

example : (project [1] [(2, ⟨0, "x"⟩)] (.selector 0)).isNone := by decide
example : (project [1] [(2, ⟨0, "x"⟩)] (.inputType 0)).isSome := by decide
example : (project [] [(2, ⟨0, "x"⟩)] (.selector 2)).isSome := by decide

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls.ItemSequence

/-- A selector copied to a placed expression carries its nominal owner.
The receiver inferred for that expression can differ from the enclosing
implementation's Self. Check it even if both records have identical fields. -/
def selectField (owner actual : Nat) (fields : List Selected) (index : Nat) :
    Option Selected :=
  if actual = owner then fields[index]? else none

theorem selectField_exact {owner actual index : Nat} {fields : List Selected}
    {field : Selected} (ok : selectField owner actual fields index = some field) :
    actual = owner ∧ fields[index]? = some field := by
  unfold selectField at ok
  split at ok
  · exact ⟨by assumption, ok⟩
  · contradiction

example : (selectField 3 4 [⟨1, "x"⟩] 0).isNone := by decide
example : (selectField 3 3 [⟨1, "x"⟩] 0).isSome := by decide

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls.ItemSequence

/-- Observation exposes field names in declaration order. The view retains
the evaluated owner and the ordinal independently of every spelling. -/
structure View where
  owner : Nat
  fields : List String

def viewOf (owner : Nat) (parts : List (List Selected)) : View :=
  ⟨owner, parts.flatten.map (·.name)⟩

def View.read (v : View) (i : Nat) : Option (Nat × Nat × String) := do
  let label ← v.fields[i]?
  return (v.owner, i, label)

theorem observed_owner {owner i : Nat} {parts : List (List Selected)}
    {r : Nat × Nat × String} (ok : (viewOf owner parts).read i = some r) :
    r.1 = owner ∧ r.2.1 = i ∧ (parts.flatten.map (·.name))[i]? = some r.2.2 := by
  simp [viewOf, View.read, Option.bind_eq_some_iff] at ok
  obtain ⟨label, h, rfl⟩ := ok
  exact ⟨rfl, rfl, by simpa using h⟩

example : (viewOf 4 [[], [⟨1, "y"⟩], [⟨1, "x"⟩]]).read 1 =
    some (4, 1, "x") := by decide

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls.ItemSequence

/-- Only an actual discardable declaration may supply a view whose
abstract subject has the default Discard bound. -/
def openRecord (v : View) (linear needsDiscard : Bool) : Option View :=
  if linear && needsDiscard then none else some v

theorem opened_record {v w : View} {linear needsDiscard : Bool}
    (ok : openRecord v linear needsDiscard = some w) :
    w = v ∧ (needsDiscard = true → linear = false) := by
  cases linear <;> cases needsDiscard <;> simp_all [openRecord]

example (v : View) : openRecord v true true = none := rfl
example (v : View) : openRecord v true false = some v := rfl

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls.ItemSequence

/-- A computed implementation retains the subject handle passed to the
helper. The actual trait and the checked method constructor come from
the selected implementation, independently of any derive registration. -/
structure TraitOutput where
  subject : Nat
  interface : Nat
  constructor : Nat
  deriving DecidableEq

def placeTrait (table : Nat → Option Category) (records : List (Nat × Selected))
    (sites : Nat → Option Nat) (v : TraitOutput) : Option Selected := do
  guard (sites v.constructor = some v.interface)
  let (target, _) ← attach table records v.subject []
  return target

theorem placeTrait_exact {table : Nat → Option Category} {records : List (Nat × Selected)}
    {sites : Nat → Option Nat} {v : TraitOutput} {target : Selected}
    (ok : placeTrait table records sites v = some target) :
    sites v.constructor = some v.interface ∧
    records.filter (fun r => r.1 == v.subject) = [(v.subject, target)] ∧
    table target.site = some .record := by
  simp [placeTrait, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨site, methods, h⟩ := ok
  have placed := attach_exact h
  exact ⟨site, placed.1, placed.2.1⟩

/-- Partition the executed obligations by their subject, even if the
produced implementation itself is discarded. -/
structure FieldUse where
  owner : Nat
  ordinal : Nat
  interface : Nat
  deriving DecidableEq

def obligations (owner : Nat) (executed : List FieldUse) : List FieldUse :=
  executed.filter (fun u => u.owner == owner)

theorem obligations_exact {owner : Nat} {executed : List FieldUse} {u : FieldUse} :
    u ∈ obligations owner executed ↔ u ∈ executed ∧ u.owner = owner := by
  simp [obligations]

example : obligations 3 [⟨3, 1, 4⟩, ⟨2, 1, 4⟩, ⟨3, 1, 4⟩] =
    [⟨3, 1, 4⟩, ⟨3, 1, 4⟩] := by decide

end Reference.MacroDecls.ItemSequence

namespace Reference.MacroDecls.ConstParameters

/-- A constant parameter must be closed even under a type constructor
or alias. Use resolved occurrences, so a concrete type with a generic's
spelling does not become a reference to that generic. -/
structure Use where
  token : Nat
  generic : Bool

inductive Role where
  | descriptor | code | constant

def invalid : Role → List Use → Option Use
  | .constant, uses => uses.find? (·.generic)
  | _, _ => none

theorem closed (uses : List Use) :
    invalid .constant uses = none ↔ ∀ u ∈ uses, u.generic = false := by
  simp [invalid, List.find?_eq_none]

example : (invalid .constant [⟨1, false⟩, ⟨4, true⟩, ⟨8, true⟩]).map (·.token)
    = some 4 := by decide
example (uses : List Use) : invalid .code uses = none := rfl
example (uses : List Use) : invalid .descriptor uses = none := rfl

end Reference.MacroDecls.ConstParameters

namespace Reference.MacroDecls.ArmReturns

/-- A generated arm may carry positional proof entries. Match each
    reachable exit against the contract at the destination. No entry
    can be consumed as an ordinary intermediate expression. -/
def accept (expected : List Nat) (intermediate : Nat) (exits : List (List Nat)) : Bool :=
  !expected.isEmpty && intermediate == 0 && exits.all (· == expected)

theorem all_returns {expected hidden exits} (ok : accept expected hidden exits = true) :
    hidden = 0 ∧ ∀ xs ∈ exits, xs = expected := by
  simp [accept] at ok
  exact ⟨ok.1.2, ok.2⟩

#guard accept [3] 0 [[3], [3]]
#guard !accept [3] 1 [[3]]
#guard !accept [3] 0 [[3], []]
#guard !accept [3] 0 [[4], [3]]

/-- A block may bind proof locals in its statements. Only the tail
    exports evidence, and it is checked in the extended scope. -/
def blockExit (outer locals used : List Nat) (middle : Nat) (goal tail : List Nat) : Bool :=
  used.all (outer ++ locals).contains && accept goal middle [tail]

theorem block_scope {outer locals used middle goal tail}
    (ok : blockExit outer locals used middle goal tail = true) :
    (∀ x ∈ used, x ∈ outer ++ locals) ∧ middle = 0 ∧ tail = goal := by
  unfold blockExit at ok
  obtain ⟨refs, result⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨zero, last⟩ := all_returns result
  exact ⟨by simpa using refs, zero, last tail (by simp)⟩

#guard blockExit [1] [2] [1, 2] 0 [3] [3]
#guard !blockExit [1] [] [2] 0 [3] [3]
#guard !blockExit [1] [2] [2] 1 [3] [3]

/-- Explicit shared borrowing preserves a place demand across both
    stages of substitution. An implicit receiver can also be a value. -/
def sharedArgument (explicit isPlace : Bool) : Bool := !explicit || isPlace

theorem explicit_place {p} (ok : sharedArgument true p = true) : p = true := by
  simpa [sharedArgument] using ok

#guard sharedArgument false false
#guard !sharedArgument true false
#guard sharedArgument true true

end Reference.MacroDecls.ArmReturns

namespace Reference.MacroDecls.ContractScope

/-- A proof fragment in a producer can depend on projected prerequisites
    of its declared result. This does not grant the implementation it
    is producing, nor evidence to the ordinary computation. -/
inductive Requirement where
  | subject (interface : Nat)
  | projection (path interface : Nat)
  deriving DecidableEq

def available (inQuote : Bool) (bounds : List Requirement) : List Requirement :=
  if inQuote then bounds.filter fun b => match b with
    | .projection .. => true
    | .subject .. => false
  else []

theorem no_self (q : Bool) (bs : List Requirement) (i : Nat) :
    Requirement.subject i ∉ available q bs := by
  cases q <;> simp [available]

theorem projected (bs : List Requirement) (p i : Nat) :
    Requirement.projection p i ∈ available true bs ↔ Requirement.projection p i ∈ bs := by
  simp [available]

end Reference.MacroDecls.ContractScope

namespace Reference.MacroDecls.MethodMode

/-- The trait fixes the mode of each quoted member before any subject is
selected. A logical member contributes no runtime entry. -/
inductive Mode where
  | runtime | logical
  deriving DecidableEq

def register (slot written : Mode) : Option Mode :=
  if written = slot then some written else none

theorem preserved {slot written output}
    (ok : register slot written = some output) :
    written = slot ∧ output = slot := by
  unfold register at ok
  split at ok <;> simp_all

example : register .logical .logical = some .logical := rfl
example : register .runtime .logical = none := rfl
example : register .logical .runtime = none := rfl

/-- Only method placement may fill a logical signature. An ordinary
expression macro still requires a runtime signature. -/
def place (method : Bool) (signature : Mode) : Option Mode :=
  if method || decide (signature = .runtime) then some signature else none

theorem logical_placement {method signature}
    (ok : place method signature = some .logical) :
    method = true ∧ signature = .logical := by
  cases method <;> cases signature <;> simp_all [place]

example : place true .logical = some .logical := rfl
example : place false .logical = none := rfl

end Reference.MacroDecls.MethodMode

namespace Reference.MacroDecls.FieldResult

/-- A descriptor names the runtime subject and field. Projecting from a
snapshot preserves the view without changing either identity. -/
structure View where
  carrier : Nat
  snapshot : Bool
  deriving DecidableEq

def project (base : View) (subject field : Nat) : Option View :=
  if base.carrier = subject then some ⟨field, base.snapshot⟩ else none

theorem project_checked {base subject field result}
    (ok : project base subject field = some result) :
    base.carrier = subject ∧ result.carrier = field ∧ result.snapshot = base.snapshot := by
  unfold project at ok
  split at ok
  · cases ok
    simp_all
  · contradiction

example : project ⟨2, true⟩ 2 7 = some ⟨7, true⟩ := rfl
example : project ⟨2, true⟩ 3 7 = none := rfl

end Reference.MacroDecls.FieldResult

namespace Reference.MacroDecls.Binding

open Reference.MacroDecls.FieldResult

/-- A snapshot match uses the subject's variant layout. With no
fallback, defer coverage only until all arm sequences are filled. -/
def resolveArms (input : View) (subject count : Nat)
    (arms : List (Nat × Bool)) : Option (Nat → View) :=
  if input.carrier = subject ∧ covered count arms then
    some (fun field => ⟨field, input.snapshot⟩)
  else none

theorem resolved_arms_checked {input subject count arms payload}
    (ok : resolveArms input subject count arms = some payload) :
    input.carrier = subject ∧ (∀ i < count, (i, false) ∈ arms) ∧
    ∀ t, payload t = ⟨t, input.snapshot⟩ := by
  unfold resolveArms at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨h.1, complete h.2, fun _ => rfl⟩
  · contradiction

example : resolveArms ⟨3, true⟩ 3 2 [(0, false)] = none := rfl
example : resolveArms ⟨3, true⟩ 2 1 [(0, false)] = none := rfl

end Reference.MacroDecls.Binding

namespace Reference.MacroDecls.Binding

open Reference.MacroDecls.FieldResult

/-- Only a payload binder supplies both views. Requirements apply to
the declared component, while the consuming pattern determines the view. -/
def witnessView (payload snapshot : Bool) (component : Nat) : Option View :=
  if snapshot && !payload then none else some ⟨component, snapshot⟩

theorem witness_view_checked {payload snapshot component result}
    (ok : witnessView payload snapshot component = some result) :
    result.carrier = component ∧ result.snapshot = snapshot ∧
    (snapshot = true → payload = true) := by
  cases payload <;> cases snapshot <;> simp [witnessView] at ok <;> subst result <;> simp

example : witnessView false true 3 = none := rfl
example : witnessView true true 3 = some ⟨3, true⟩ := rfl

end Reference.MacroDecls.Binding

namespace Reference.MacroDecls.ArrayEvidence

/-- The logical array contains component snapshots and a proof of length.
Only the components enter the model. -/
abbrev Snapshot (α : Type) (n : Nat) := PSigma fun xs : List α => xs.length = n

inductive Pointwise {β : Type} (rel : β → β → Prop) : List β → List β → Prop where
  | nil : Pointwise rel [] []
  | cons {x y xs ys} : rel x y → Pointwise rel xs ys → Pointwise rel (x :: xs) (y :: ys)

theorem components {α β : Type} {model : α → β} {rel : β → β → Prop}
    (reflects : ∀ x y, rel (model x) (model y) → x = y)
    (xs ys : List α)
    (h : Pointwise rel (xs.map model) (ys.map model)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases h <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      cases h with
      | cons head tail => rw [reflects x y head, ih ys tail]

theorem identical {α β : Type} {model : α → β} {rel : β → β → Prop}
    (reflects : ∀ x y, rel (model x) (model y) → x = y)
    {n : Nat} (a b : Snapshot α n)
    (h : Pointwise rel (a.fst.map model) (b.fst.map model)) : a = b :=
  Eq.rec (motive := fun v _ => ∀ p : v.length = n, a = ⟨v, p⟩)
    (fun _ => rfl) (components reflects a.fst b.fst h) b.snd

end Reference.MacroDecls.ArrayEvidence

namespace Reference.MacroDecls.DataInput

/-- Both the attachment and the options declaration require the standard
Structural interface, independent of whether any code reads the value. -/
def admissible (literal : Bool) (standard : Option Nat) (evidence : List Nat) : Bool :=
  literal && standard.any (fun id => evidence.contains id)

theorem requires_standard {literal standard evidence}
    (h : admissible literal standard evidence = true) :
    literal = true ∧ ∃ id, standard = some id ∧ id ∈ evidence := by
  cases standard <;> simp_all [admissible]

end Reference.MacroDecls.DataInput

namespace Reference.MacroDecls.ScalarArguments

/-- A derive has either a single record or named scalars after its subject.
Reject repeated and unknown keys before arranging values by formal slot. -/
def bind (formals : List Nat) (actuals : List (Nat × Nat)) : Option (List Nat) :=
  if formals.Nodup ∧ (actuals.map Prod.fst).Nodup ∧ actuals.length = formals.length then
    formals.mapM fun name => actuals.lookup name
  else none

example : bind [1, 2] [(2, 7), (1, 3)] = some [3, 7] := by decide
example : bind [1, 2] [(1, 7), (1, 3)] = none := by decide
example : bind [1] [(2, 7)] = none := by decide
example : bind [1] [] = none := by decide

end Reference.MacroDecls.ScalarArguments
