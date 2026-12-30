import Proverb.CoreSpec.Lemmas

/-! Resolved, monomorphic fragment. Names are binding IDs. Fields, function
signatures and literal spellings come from syntax. Typing fixes literal widths.
No class, use, cleanup, proof or join decision is part of the input.

Flow shares all nine fields of CoreSpec.State.
| Field | Source meaning |
|---|---|
| locals | type, access and whole/opened/moved content |
| holds | live loans |
| logic | versions, facts and logical bindings |
| known | known variant at a place |
| payloads | variant and payload terms |
| opened | names from opened trait values |
| openParams | parameters without Closed |
| closedVars | names known Closed |
| module | module for privacy checks |
-/
namespace Reference.Shared
open Proverb.CoreSpec

inductive Ty where
  | unit | bool | int (bits : Nat) (signed : Bool) (pointer : Bool := false)
  | record (name : String) | array (elem : Ty) (n : Nat)
  deriving DecidableEq, Repr

inductive Need where
  | bound (x : String) (n : Nat)
  | apart (x y : String)
  | lt (x y : String)
  deriving DecidableEq, Repr

inductive Atom where
  | unit | bool (v : Bool) | num (n : Int) (w : Nat) (signed : Bool)
  | integer (magnitude : Nat) (negative : Bool) (suffix : Option Ty)
  | annotated (value : Atom) (ty : Ty)
  | localVar (x : String) | field (x f : String)
  | negativeUnsigned (value width : Nat)
  | applied (fn arg : String)
  | element (x : String) (index : Nat)
  | construct (name : String) (fields : List (String × Int))
  deriving Repr, DecidableEq

inductive Direction where
  | again | leave
  deriving DecidableEq, Repr

inductive Tree where
  | done
  | implicitReturn
  | afterTerminal (terminal following : Tree)
  | ret (a : Atom)
  | bind (x : String) (value : Atom) (next : Tree)
  | call (fn arg : String) (next : Tree)
  | elements (fn base i j : String) (next : Tree)
  | branch (cond : String) (yes no next : Tree)
  | loop (body next : Tree)
  | transfer (way : Direction)
  | tailIf (cond : String) (yes no : Tree)
  | statement (a : Atom) (next : Tree)
  | pending (x : String) (ty : Ty) (next : Tree)
  | assign (x : String) (a : Atom) (next : Tree)
  | valueIf (c : String) (a b : Atom) (ignored : Bool) (next : Tree)
  deriving Repr

structure Record where
  fields : List (String × Ty)
  drop : Bool := false
  copy : Bool := false

abbrev Params := List (String × Mode × Ty)

structure Header where
  params : Params
  result : Ty := .unit
  needs : List Need := []
  dropDef : Bool := false
  finalEquals : List (String × String) := []

structure World where
  records : List (String × Record) := []
  functions : List (String × Header) := []

structure Input where
  world : World
  header : Header
  body : Tree

variable {T L : Type}
def freshSlot (live : List String) (preferred : String) : String :=
  if preferred ∈ live then
    String.ofList (List.replicate ((live.map String.length).max?.getD 0 + 1) '$')
  else
    preferred

theorem freshSlot_fresh (live : List String) (preferred : String) :
    freshSlot live preferred ∉ live := by
  unfold freshSlot
  split
  · intro member
    have mapped : _ ∈ live.map String.length := List.mem_map_of_mem member
    have bound := List.le_max_of_mem mapped
    simp only [String.length_ofList,List.length_replicate,
      List.max?_eq_some_max (List.ne_nil_of_mem mapped),Option.getD_some] at bound
    omega
  · assumption

abbrev Flow := State
abbrev Site := String
abbrev At (α : Type) := List (Site × α)

structure Call (T L : Type) where
  target : String
  permissions : List String := []
  posts : List String := []
  before : Flow T L
  after : Flow T L

inductive Use (T L : Type) where
  | copy (p : RPlace T) | move (p : RPlace T) | openPlace (p : RPlace T)
  | close (p : RPlace T) | call (selected : Call T L)

inductive Cleanup (T L : Type) where
  | drop (place : RPlace T) (call : Call T L)
  | exitScope (call : Call T L)
  | release (loan : Hold T L)
  | endLocal (name : String)

structure Arrival (T L : Type) where
  before : Flow T L
  cleanup : List (Cleanup T L)
  after : Flow T L

inductive Origin (T : Type) where
  | before (fact : String)
  | edges (proofs : At String)
  | conditional (place : RPlace T)

structure JoinSummary (T L : Type) where
  incoming : At (Arrival T L)
  unavailable : List String
  moved : List String
  listed : List (Listed T) := []
  facts : List (String × Origin T)
  entry : Flow T L

def Ty.core : Ty → CTy T L
  | .unit => .tuple []
  | .bool => .bool
  | .int w s z => .int w s z
  | .record x => .named x [] [] []
  | .array t n => .array t.core (.lit n)

/-- Agreement assumes only laws of the logic. These proofs are separate
from stage output and from proofs of the Core statement rules. -/
structure LogicLaws (K : Logic T L) : Prop where
  conv_refl : ∀ (ctx : List (String × L)) (t : Ty), K.convTy ctx [] t.core t.core
  subst_represented : ∀ (σ : Inst T L) (t : Ty), K.substTy σ t.core = t.core
  hasType_with_hidden : ∀ (hidden : List String) (ctx : List (String × L)) (proof : T) (ty : L),
    K.hasType (ctx.filter fun (name,_) => name ∉ hidden) proof ty → K.hasType ctx proof ty

def Ty.word := Ty.int 64 false true

def Need.prop (K : Logic T L) : Need → L
  | .bound x n => K.inBounds (K.indexModel 64 (K.var x)) (K.lenOf (.lit n))
  | .apart x y => K.ne (K.indexModel 64 (K.var x)) (K.indexModel 64 (K.var y))
  | .lt x y => K.inBounds (K.indexModel 64 (K.var x)) (K.indexModel 64 (K.var y))

def Header.sig (K : Logic T L) (h : Header) : FnSig T L :=
  let params := h.params.map fun (x,m,t) => (x,m,t.core)
  let contentTypes := params.map (fun (x,_,t) => (x,K.snap t)) ++
    params.filterMap (fun (x,m,t) => if m = .mut then some (finalName x,K.snap t) else none)
  { params
    ret := .owned h.result.core
    needs := h.needs.zipIdx.map fun (a,n) => ⟨"$h" ++ toString n, a.prop K⟩
    gives := h.finalEquals.filterMap fun (x,y) =>
      (K.eqAt contentTypes (K.var (finalName x)) (K.var y)).map fun A => ("$post." ++ x,A)
    dropDef := h.dropDef }

def initial (K : Logic T L) (h : Header) : Flow T L :=
  let s := h.sig K
  { locals := s.params.map fun q =>
      (q.1, { ty := q.2.2
              access := (match q.2.1 with
                | .val => .owned
                | .shr => .lent false
                | .mut => .lent true)
              content := .whole (K.var q.1) })
    logic := s.params.map (fun q => (q.1, K.snap q.2.2)) ++ s.needs.map (fun q => (q.name, q.ty)) }

-- spec: types.class.copy values.drop
def World.hasDrop (w : World) : CTy T L → Bool
  | .named x [] [] [] => ((w.records.lookup x).map Record.drop).getD false
  | _ => false

def World.copies (w : World) : CTy T L → Bool
  | .bool | .int .. | .tuple [] _ => true
  | .array t _ => w.copies t
  | .named x [] [] [] => ((w.records.lookup x).map Record.copy).getD false
  | _ => false

def World.copyTy (w : World) (t : Ty) :=
  w.copies (T := Unit) (L := Unit) t.core

def World.fields (w : World) : CTy T L → Option (List (String × CTy T L))
  | .named x [] [] [] => (w.records.lookup x).map fun d => d.fields.map fun (f,t) => (f,t.core)
  | _ => none

def glue (t : String) := "$drop." ++ t

-- A field's destructor makes its enclosing record non-plain, even
-- without an explicit Drop method. Acyclic resolved records have at
-- most records.length levels of containment.
def World.cleanupAt (w : World) : Nat → String → Bool
  | 0, _ => false
  | depth+1, x => (w.records.lookup x).any fun d =>
      d.drop || d.fields.any fun (_,ty) => match ty with
        | .record f => w.cleanupAt depth f
        | _ => false

def World.cleanup (w : World) : CTy T L → Bool
  | .named x [] [] [] => w.cleanupAt w.records.length x
  | _ => false

def World.glueSigs (w : World) : List (String × Header) :=
  w.records.filterMap fun (x,_) =>
    if w.cleanupAt w.records.length x then some (glue x, {params := [("$owned", .val, .record x)]}) else none

def declarations (K : Logic T L) (w : World) : Decls T L where
  sig
    | .fn x, [] => ((w.functions ++ w.glueSigs).lookup x).map (Header.sig K)
    | _, _ => none
  memberBounds _ _ := True
  levelsOk _ _ _ := True
  erasable _ := False
  implements _ _ := False
  proves _ _ _ _ := False
  copy t := w.copies t = true
  plain t := w.cleanup t = false
  droppable t := w.cleanup t = true
  merged _ _ := none
  sides _ := none
  lentOnly _ := False
  dropImpl := w.hasDrop
  fields := w.fields
  dependedOn _ _ := False
  destructible _ _ := True
  variants
    | .bool => some [("true", []), ("false", [])]
    | _ => none
  union _ := none
  statics _ := none
  exitOf _ _ := none
  usize := 64
  complete _ := True

theorem fragmentValue (K : Logic T L) (w : World) (ty : CTy T L) :
    ¬ (declarations K w).lentOnly ty := id

theorem unmergedWrite [DecidableEq T] {K : Logic T L} {D : Decls T L} {s after : State T L}
    {p : RPlace T} {c : Content T L}
    (plain : ∀ x l, p.root = .loc x → s.lookup x = some l → twins D l.ty [] p.path = some [])
    (noPayload : s.payloadUnder p = none) (write : WritesHere K D s p c after) :
    Writes K D s p c after := by
  have here := write
  obtain ⟨x,l,_,root,found,_⟩ := write
  exact ⟨after,x,l,[],root,found,plain x l root found,by simpa [noPayload] using here,.nil⟩

theorem monomorphicCall {K : Logic T L} {D : Decls T L} {facts : List (String × L)}
    (name : String) (member : D.memberBounds facts {callee := .fn name})
    (levels : D.levelsOk facts [] []) :
    Instantiates K D facts [] [] {callee := .fn name} {} :=
  ⟨member,rfl,by simp [Callee.args],rfl,levels,rfl,.nil,by simp,by simp,by simp,by simp⟩

end Reference.Shared
