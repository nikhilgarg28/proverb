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
destructor. Non-Copy containers can own any number of these leaves. -/
def RecordsOk : Records → Prop
  | [] => True
  | (n,d)::rs => RecordsOk rs ∧ n ∉ rs.map Prod.fst ∧ d.copy = false ∧
    (d.drop = true → d.fields = []) ∧ (d.fields.map Prod.fst).Nodup ∧
    ∀ f ∈ d.fields, DataTy rs f.2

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
already been erased by Input.body. Writes replace whole locals. -/
def Straight (calls drops : List String) : Body → Prop
  | .var _ _ k | .endE _ k | .clear (.loc _) k => Straight calls drops k
  | .assign (.loc _) r k => Value calls drops r ∧ Straight calls drops k
  | .unpack p k | .pack p _ k => Path p ∧ Straight calls drops k
  | .ret o _ => Source o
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
    let P := runtime env rs (entry::rest)
    let start : Machine := {pc := .exec entry.code}
    ∀ m, Reaches P start m →
      ((∃ n, Step P m n) ∨ ∃ last v, Returns P m last v) ∧
      ¬ Stuck P m .readMoved ∧ ¬ Stuck P m .readDropped ∧
      (dropped m).Nodup ∧
      ∃ n last v, Reaches P m n ∧ Returns P n last v ∧
        v.ids = [] ∧ (dropped last).Perm (List.range last.nextId)

end Reference.Straight
