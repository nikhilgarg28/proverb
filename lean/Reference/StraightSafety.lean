import Reference.OwnedInput
import Reference.FinishValidity

/-! First execution theorem statement. The static premise uses the shared
Core judgment, independently of how the candidate body was produced. -/
namespace Reference.Straight
open Proverb.CoreSpec Kernel Owned

abbrev Records := List (String × Shared.Record)

def DataTy (rs : Records) : Shared.Ty → Prop
  | .unit | .bool | .int .. => True
  | .record x => x ∈ rs.map Prod.fst
  | _ => False

/-- Fields refer only to earlier records. Drop leaves have a trivial
destructor. Non-Copy containers can own any number of these leaves.

The body checker assumes checked declarations. From Program.check we
need unique names, finite well-scoped fields, no Copy cleanup and the
core.check.merged reservation of both side names. Checked and Accepted
handle binder and routine uniqueness. The runtime supplies the fixed
core.check.drop-def signature. This slice excludes Merged itself, generics,
indices, logical declarations, traits, instances, statics, foreign types,
cells, atomic orders, Phantom and enums. Layout and pointer widths do
not affect this ownership machine. Final and sibling logical names do
not select runtime slots. -/
def RecordsOk : Records → Prop
  | [] => True
  | (n,d)::rs => RecordsOk rs ∧ n ∉ rs.map Prod.fst ∧ d.copy = false ∧
    (d.drop = true → d.fields = []) ∧ (d.fields.map Prod.fst).Nodup ∧
    ∀ f ∈ d.fields, otherSide f.1 = none ∧ DataTy rs f.2

def Path : Place KTm KTy → Prop
  | .loc _ => True
  | .field p _ => Path p
  | _ => False

def Source : Operand KTm KTy → Prop
  | .const (.str _) => False
  | .const _ => True
  | .move p | .copy p => Path p
  | _ => False

def Value (calls drops : List String) : RVal KTm KTy → Prop
  | .use o => Source o
  | .struct (.named _ [] [] []) fs [] =>
    (fs.map Prod.fst).Nodup ∧ ∀ f ∈ fs, Source f.2
  | .call f args .. => ∃ n, f.callee = .fn n ∧
    ((n ∈ calls ∧ ∀ a ∈ args, ∃ o, a = .val o ∧ Source o) ∨
     (n ∈ drops ∧ ∃ p, args = [.val (.move p)] ∧ Path p))
  | _ => False

/-- Runtime lets allocate a slot and assign it. Logical lets have
already been erased by Input.body. Writes target locals or their fields. -/
def Straight (calls drops : List String) : Body → Prop
  | .var _ _ k | .endE _ k | .clear (.loc _) k => Straight calls drops k
  | .assign p r k => Path p ∧ Value calls drops r ∧ Straight calls drops k
  | .unpack p k | .pack p _ k => Path p ∧ Straight calls drops k
  | .ret o _ => Source o
  | _ => False

open Shared.Sample

/-- Monomorphic data types have no logical indices in this slice. In
particular a local cannot smuggle in an out-of-scope index through a
named type. Record names must be declared, even for unused locals. -/
def ScopedType (rs : Records) : CTy Term SortOf → Prop
  | .bool | .int .. | .tuple [] [] => True
  | .named n [] [] [] => n ∈ rs.map Prod.fst
  | _ => False

def ScopedTerm (rs : Records) (xs : List String) : Term → Prop
  | .intro _ x ann body => ScopedTerm rs xs ann ∧ ScopedTerm rs (x :: xs) body
  | .formula _ t u | .select _ t u | .combine _ t u
  | .compared _ t u | .guardFact t u | .clash t u => ScopedTerm rs xs t ∧ ScopedTerm rs xs u
  | .contradiction t => ScopedTerm rs xs t
  | .var x | .unfoldDef x => x ∈ xs
  | .recordBase n => n ∈ rs.map Prod.fst
  | .reflexivity t | .symmetry t | .project t _ | .field t _ => ScopedTerm rs xs t
  | .trans t u | .setField t _ u | .elem t u => ScopedTerm rs xs t ∧ ScopedTerm rs xs u
  | .write t i u => ScopedTerm rs xs t ∧ ScopedTerm rs xs i ∧ ScopedTerm rs xs u
  | .boundProof .. | .apartProof .. | .numeral _ | .value _ | .opaque => True

def ScopedSort (rs : Records) (xs : List String) : SortOf → Prop
  | .equal t u | .lt t u | .ne t u => ScopedTerm rs xs t ∧ ScopedTerm rs xs u
  | .definition ty t => DataTy rs ty ∧ ScopedTerm rs xs t
  | .arbitrary ty | .unknown ty | .snap ty => DataTy rs ty
  | .arm t _ => ScopedTerm rs xs t
  | .conj a b | .disj a b | .imp a b => ScopedSort rs xs a ∧ ScopedSort rs xs b
  | .neg a => ScopedSort rs xs a
  | .falseProp | .unavailable => True

/-- Check annotations before projection erases logical lets and call
arguments. Only parameters and prior logical bindings name snapshots.
A runtime slot declaration does not bind a logical variable. -/
def TypesInScope (rs : Records) (xs : List String) : Input.Src → Prop
  | .var _ T k => ScopedType rs T ∧ TypesInScope rs xs k
  | .letE x A _ k => ScopedSort rs xs A ∧ TypesInScope rs (x::xs) k
  | .bind x p k => (∃ q, Input.place p = .ok q ∧ Path q) ∧ TypesInScope rs (x::xs) k
  | .assign _ (.struct T ..) k => ScopedType rs T ∧ TypesInScope rs xs k
  | .assign _ (.call f ..) k =>
    f.types = [] ∧ f.indices = [] ∧ f.evidence = [] ∧ TypesInScope rs xs k
  | .assign _ (.use _) k | .unpack _ k | .pack _ _ k
  | .clear _ k | .endE _ k => TypesInScope rs xs k
  | .ret .. => True
  | _ => False

structure Routine where
  name : String
  header : Shared.Header
  src : Input.Src
  code : Body

def world (rs : Records) (fs : List Routine) : Shared.World :=
  { records := rs, functions := fs.map fun f => (f.name,f.header) }

/-- Supply only the empty cleanup method invoked internally by glue.
No source routine can call a method or receive a borrowed parameter. -/
def runtime (env : Lean.Environment) (rs : Records) (fs : List Routine) : Program :=
  let w := world rs fs
  let methods := rs.filterMap fun (n,d) =>
    if d.drop then some ("$method." ++ n,
      {params := [("self",.mut,.record n)],dropDef := true : Shared.Header}) else none
  Input.runtime {env} w (w.functions ++ methods)
    (fs.map (fun f => (f.name,f.code)) ++ methods.map fun m => (m.1,.ret (.const .unit) []))

/-- Calls go down the list, so there is no recursion. The validity
judgment still sees the entire declaration environment. -/
def Checked (w : Shared.World) : List Routine → Prop
  | [] => True
  | f::fs =>
    let h := f.header
    Checked w fs ∧ h = {params := h.params, result := h.result} ∧
    (h.params.map Prod.fst).Nodup ∧ DataTy w.records h.result ∧
    (∀ p ∈ h.params, p.2.1 = .val ∧ DataTy w.records p.2.2) ∧
    Shared.CoreStage.Valid (Shared.Sample.logicFor w) w h f.src ∧
    (∃ depth, Input.body depth f.src = .ok f.code) ∧
    Straight (fs.map Routine.name) (w.glueSigs.map Prod.fst) f.code

def Accepted (rs : Records) (entry : Routine) (rest : List Routine) : Prop :=
  let fs := entry::rest
  let w := world rs fs
  RecordsOk rs ∧ entry.header = {params := []} ∧
  ((fs.map Routine.name) ++ w.glueSigs.map Prod.fst ++
    rs.map (fun r => "$method." ++ r.1)).Nodup ∧ Checked w fs

/-- Header types and record fields are scoped by DataTy and RecordsOk.
Body annotations require a separate premise, independent of CoreStage.Valid. -/
def BodyTypesInScope (rs : Records) (fs : List Routine) : Prop :=
  ∀ f ∈ fs, TypesInScope rs (f.header.params.map Prod.fst) f.src

/-- The graph of one instruction, including call, cleanup and return
continuations. No fuel limit or fallback for unsupported operations. -/
def Step (P : Program) (m n : Machine) : Prop :=
  (advance P).run m = .ok (none,n)

inductive Reaches (P : Program) (start : Machine) : Machine → Prop where
  | here : Reaches P start start
  | next {m n} : Reaches P start m → Step P m n → Reaches P start n

def Returns (P : Program) (m last : Machine) (v : Stored) : Prop :=
  (advance P).run m = .ok (some v,last)

def Stuck (P : Program) (m : Machine) (reason : Fault) : Prop :=
  ∃ s, (advance P).run m = .error (.fault ⟨s,reason⟩)

def dropped (m : Machine) : List Nat :=
  m.trace.filterMap fun
    | .drop ⟨i,.drop⟩ _ _ => some i
    | _ => none

/-- Closed unit entry, so no ownership escapes. Every allocated Drop
identity must occur once, in any order. Plain values carry no debt. -/
def StraightLineSafety : Prop :=
  ∀ (env : Lean.Environment) rs entry rest, Accepted rs entry rest →
    BodyTypesInScope rs (entry::rest) →
    let P := runtime env rs (entry::rest)
    let start : Machine := {pc := .exec entry.code}
    ∀ m, Reaches P start m →
      ((∃ n, Step P m n) ∨ ∃ last v, Returns P m last v) ∧
      ¬ Stuck P m .readMoved ∧ ¬ Stuck P m .readDropped ∧
      (dropped m).Nodup ∧
      ∃ n last v, Reaches P m n ∧ Returns P n last v ∧
        v.ids = [] ∧ (dropped last).Perm (List.range last.nextId)

end Reference.Straight
