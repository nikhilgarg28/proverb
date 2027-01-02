import Reference.ContractSlots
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
  | record (name : String) | enumType (name : String)
  | array (elem : Ty) (n : Nat) | tuple (fields : List Ty)
  deriving Repr

mutual
  private def Ty.equal : Ty → Ty → Bool
    | .unit, .unit | .bool, .bool => true
    | .int a b c, .int x y z => a == x && b == y && c == z
    | .record a, .record b | .enumType a, .enumType b => a == b
    | .array a n, .array b m => Ty.equal a b && n == m
    | .tuple as, .tuple bs => Ty.fieldsEqual as bs
    | _, _ => false
  private def Ty.fieldsEqual : List Ty → List Ty → Bool
    | [], [] => true
    | a::as, b::bs => Ty.equal a b && Ty.fieldsEqual as bs
    | _, _ => false
end

private theorem Ty.equal_spec (a : Ty) : ∀ b, Ty.equal a b = true ↔ a = b := by
  induction a using Ty.rec (motive_2 := fun as =>
      ∀ bs, Ty.fieldsEqual as bs = true ↔ as = bs) with
  | unit | bool | int | record | enumType =>
    intro b; cases b <;> simp [Ty.equal, and_assoc]
  | array a n ih => intro b; cases b <;> simp [Ty.equal,ih]
  | tuple as ih => intro b; cases b <;> simp [Ty.equal,ih]
  | nil bs => cases bs <;> simp [Ty.fieldsEqual]
  | cons a as ia ias bs => cases bs <;> simp [Ty.fieldsEqual,ia,ias]

instance : DecidableEq Ty := fun a b => decidable_of_iff _ (Ty.equal_spec a b)

class Connectives (L : Type) where
  conj : L → L → L
  disj : L → L → L
  imp : L → L → L
  neg : L → L

inductive Need where
  | conj (a b : Need)
  | disj (a b : Need)
  | imp (a b : Need)
  | neg (a : Need)
  | falseProp
  | above (x : String) (n : Nat)
  | same (x y : String)
  | equal (x : String) (n : Nat)
  | equalU32 (x : String) (n : Nat)
  | bound (x : String) (n : Nat)
  | apart (x y : String)
  | lt (x y : String)
  deriving DecidableEq, Repr

abbrev Need.positive (x : String) : Need := .above x 0

inductive ArrayIndex where
  | localVar (name : String)
  | literal (n : Nat)
  deriving Repr, DecidableEq

inductive ProofValue where
  | u32Literal (n : Nat)
  | localVar (x : String)
  | literal (n : Nat)
  deriving Repr, DecidableEq

inductive Atom where
  | absurd (proof : Option String)
  | proofInput (name : Option String)
  | prove (goal : Need) (byName : Option String)
  | proveEq (x : String) (field : Option String) (rhs : ProofValue)
  | unit | bool (v : Bool) | num (n : Int) (w : Nat) (signed : Bool) (size : Bool := false)
  | integer (magnitude : Nat) (negative : Bool) (suffix : Option Ty)
  | annotated (value : Atom) (ty : Ty)
  | localVar (x : String) | field (x f : String)
  | nested (root : String) (fields : List String)
  | negativeUnsigned (value width : Nat)
  | applied (fn arg : String)
  | passing (fn : String) (modes : List Mode) (args : List Atom) (proofs : Contract.Arguments := {})
  | callValue (fn : String) (arg : Atom)
  | indexed (x : String) (i : ArrayIndex)
  | writeIndex (x : String) (n : Nat) (result : Atom)
  | element (x : String) (index : Nat)
  | record (name : String) (fields : List (String × Atom))
  | variant (ty tag : String) (args : List Atom)
  deriving Repr

inductive Direction where
  | again | leave
  deriving DecidableEq, Repr

inductive LetPlacePattern where
  | wildcard
  | record (name : String) (fields : List (String × Option String)) (rest : Bool)
  | tuple (positions : List (Option String))
  deriving DecidableEq, Repr

def LetPlacePattern.rename (f : String → String) : LetPlacePattern → LetPlacePattern
  | .wildcard => .wildcard
  | .record name fields rest => .record name (fields.map fun (key,b) => (key,b.map f)) rest
  | .tuple positions => .tuple (positions.map (Option.map f))

structure EnumPattern where
  typeName : String
  variant : String
  positions : List (Option String)
  deriving DecidableEq, Repr

def EnumPattern.names (p : EnumPattern) : List String := p.positions.filterMap id

def EnumPattern.renamed (p : EnumPattern) (f : String → String) : EnumPattern :=
  {p with positions := p.positions.map (Option.map f)}

inductive Tree where
  | done
  | implicitReturn
  | afterTerminal (terminal following : Tree)
  | ret (a : Atom) (proofs : Contract.Slots (Option String) := .omitted)
  | bind (x : String) (value : Atom) (next : Tree) (mutable : Bool := false)
  | letPlace (pat : LetPlacePattern) (root : String) (next : Tree)
  | matchPlace (pat : LetPlacePattern) (root : String) (arm next : Tree)
  | call (fn arg : String) (next : Tree)
  | elements (fn base i j : String) (next : Tree)
  | branch (cond : String) (yes no next : Tree)
  | loop (body next : Tree)
  | transfer (way : Direction)
  | tailIf (cond : String) (yes no : Tree)
  | matchEnum (root : String) (arms : List (EnumPattern × Tree)) (next : Tree)
  | statement (a : Atom) (next : Tree)
  | pending (x : String) (ty : Option Ty) (mutable : Bool) (next : Tree)
  | assign (x : String) (a : Atom) (next : Tree) (fields : List String := [])
  | valueIf (c : String) (a b : Atom) (ignored : Bool) (next : Tree)
  deriving Repr

structure Record where
  fields : List (String × Ty)
  drop : Bool := false
  copy : Bool := false

structure EnumDecl where
  variants : List (String × List Ty)
  drop : Bool := false
  copy : Bool := false

-- Core uses moved content both before initialization and after a move.
-- Source retains the assignment history independently of that content.
inductive Assigned where
  | onNoPath | onEveryPath | onSomePaths
  deriving DecidableEq, Repr

def Assigned.merge (a b : Assigned) : Assigned :=
  if a = b then a else .onSomePaths

theorem Assigned.merge_assoc (a b c : Assigned) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem Assigned.merge_comm (a b : Assigned) : a.merge b = b.merge a := by
  cases a <;> cases b <;> decide

structure Binding where
  mutable : Bool := false
  assigned : Assigned := .onNoPath
  kept : Option (Need × String) := none
  deriving DecidableEq, Repr

abbrev Params := List (String × Mode × Ty)

structure Header where
  params : Params
  result : Ty := .unit
  needs : List Need := []
  needNames : List (Option String) := []
  resultName : String := "result"
  gives : List (String × Need) := []
  dropDef : Bool := false
  finalEquals : List (String × String) := []
  mutableParams : List String := []
  writtenStars : List String := []
  xorPrimitive : Bool := false
  comparison : Option CmpOp := none

structure World where
  records : List (String × Record) := []
  functions : List (String × Header) := []
  enums : List (String × EnumDecl) := []
  linearNames : List String := []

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
  | unpack (place : Place T L)
  | clear (place : Place T L)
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
  params : List (String × L) := []
  args : List (LArg T L) := []
  edgeArgs : At (List (LArg T L)) := []
  facts : List (String × Origin T)
  entry : Flow T L

def JoinSummary.argsFor (j : JoinSummary T L) (tag : Site) :=
  j.args ++ (j.edgeArgs.lookup tag).getD []

mutual
  def Ty.core : Ty → CTy T L
    | .unit => .tuple []
    | .bool => .bool
    | .int w s z => .int w s z
    | .record x | .enumType x => .named x [] [] []
    | .array t n => .array t.core (.lit n)
    | .tuple ts => .tuple (Ty.coreFields ts)
  def Ty.coreFields : List Ty → List (CTy T L)
    | [] => []
    | t::ts => t.core :: Ty.coreFields ts
end

/-- Agreement assumes only laws of the logic. These proofs are separate
from stage output and from proofs of the Core statement rules. -/
structure LogicLaws (K : Logic T L) : Prop where
  conv_refl : ∀ (ctx : List (String × L)) (t : Ty), K.convTy ctx [] t.core t.core
  subst_represented : ∀ (σ : Inst T L) (t : Ty), K.substTy σ t.core = t.core
  hasType_with_hidden : ∀ (hidden : List String) (ctx : List (String × L)) (proof : T) (ty : L),
    K.hasType (ctx.filter fun (name,_) => name ∉ hidden) proof ty → K.hasType ctx proof ty

def Ty.word := Ty.int 64 false true

section
variable [Connectives L]

def Need.prop (K : Logic T L) (params : Params) : Need → L
  | .conj a b => Connectives.conj (a.prop K params) (b.prop K params)
  | .disj a b => Connectives.disj (a.prop K params) (b.prop K params)
  | .imp a b => Connectives.imp (a.prop K params) (b.prop K params)
  | .neg a => Connectives.neg (a.prop K params)
  | .falseProp => K.falseProp
  | .above x n =>
    let (bits,size) := match params.lookup x with
      | some (_,.int w false z) => (w,z)
      | _ => (32,false)
    K.inBounds (K.indexModel bits (K.const (.int n bits false size))) (K.indexModel bits (K.var x))
  | .same x y => (K.eqAt (params.map fun (n,_,t) => (n,K.snap t.core)) (K.var x) (K.var y)).getD K.falseProp
  | .equal x n | .equalU32 x n =>
    let size := params.any fun (y,_,t) => y == x && t == Ty.word
    let bits := if size then 64 else 32
    (K.eqAt [(x,K.snap (Ty.int bits false size).core)] (K.var x)
      (K.const (.int n bits false size))).getD K.falseProp
  | .bound x n => K.inBounds (K.indexModel 64 (K.var x)) (K.lenOf (.lit n))
  | .apart x y => K.ne (K.indexModel 64 (K.var x)) (K.indexModel 64 (K.var y))
  | .lt x y => K.inBounds (K.indexModel 64 (K.var x)) (K.indexModel 64 (K.var y))

def Header.needName (h : Header) (i : Nat) :=
  (h.needNames[i]?.join).getD ("$h" ++ toString i)

def Header.sig (K : Logic T L) (h : Header) : FnSig T L :=
  let params := h.params.map fun (x,m,t) => (x,m,t.core)
  let contentTypes := params.map (fun (x,_,t) => (x,K.snap t)) ++
    params.filterMap (fun (x,m,t) => if m = .mut then some (finalName x,K.snap t) else none)
  { params
    ret := .owned h.result.core
    needs := h.needs.zipIdx.map fun (a,n) =>
      { name := h.needName n, ty := a.prop K h.params }
    result := h.resultName
    gives := (h.finalEquals.filterMap fun (x,y) =>
      (K.eqAt contentTypes (K.var (finalName x)) (K.var y)).map fun A => ("$post." ++ x,A)) ++
      h.gives.map fun (name,q) => (name,q.prop K ((h.resultName,.val,h.result)::h.params))
    intrinsic := if let some op := h.comparison then some (.cmp op) else if h.xorPrimitive then some (.arith .xor .wrapping) else none
    dropDef := h.dropDef }

/-- A header of this fragment has no entry that names a pointer or a form. -/
theorem plainEntries (K : Logic T L) (h : Header) :
    ∀ q ∈ (Header.sig K h).needs, q.place = none ∧ q.form = none := by
  intro q hq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨rfl,rfl⟩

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
  | .named x [] [] [] => (w.records.lookup x).any Record.drop || (w.enums.lookup x).any EnumDecl.drop
  | _ => false

mutual
  def World.copies (w : World) : CTy T L → Bool
    | .bool | .int .. => true
    | .array t _ => w.copies t
    | .tuple ts _ => w.copiesFields ts
    | .named x [] [] [] => (w.records.lookup x).any Record.copy || (w.enums.lookup x).any EnumDecl.copy
    | _ => false
  def World.copiesFields (w : World) : List (CTy T L) → Bool
    | [] => true
    | t::ts => w.copies t && w.copiesFields ts
end

def World.copyTy (w : World) (t : Ty) :=
  w.copies (T := Unit) (L := Unit) t.core

def World.fields (w : World) : CTy T L → Option (List (String × CTy T L))
  | .named x [] [] [] => (w.records.lookup x).map fun d => d.fields.map fun (f,t) => (f,t.core)
  | .tuple ts _ => some (ts.zipIdx.map fun (t,n) => (toString n,t))
  | _ => none

def glue (t : String) := "$drop." ++ t

mutual
  def Ty.inlineNames : Ty → List String
    | .record x | .enumType x => [x]
    | .array t _ => t.inlineNames
    | .tuple ts => Ty.inlineFieldNames ts
    | _ => []
  def Ty.inlineFieldNames : List Ty → List String
    | [] => []
    | t::ts => t.inlineNames ++ Ty.inlineFieldNames ts
end

def World.memberTypes (w : World) (x : String) : Option (List Ty) :=
  ((w.records.lookup x).map fun d => d.fields.map Prod.snd) <|>
    (w.enums.lookup x).map (·.variants.flatMap Prod.snd)

-- A field's destructor makes its enclosing aggregate non-plain.
def World.cleanupAt (w : World) : Nat → String → Bool
  | 0, _ => false
  | depth+1, x =>
    w.hasDrop (T := Unit) (L := Unit) (.named x [] [] []) ||
      (w.memberTypes x).any fun fields => (Ty.inlineFieldNames fields).any (w.cleanupAt depth)

mutual
  def World.cleanup (w : World) : CTy T L → Bool
    | .named x [] [] [] => w.cleanupAt (w.records.length + w.enums.length) x
    | .array t _ => w.cleanup t
    | .tuple ts _ => w.cleanupFields ts
    | _ => false
  def World.cleanupFields (w : World) : List (CTy T L) → Bool
    | [] => false
    | t::ts => w.cleanup t || w.cleanupFields ts
end

-- A linear declaration has no cleanup glue. It still cannot be discarded
-- as a plain value by either the executable checker or a certificate.
mutual
  def World.containsLinear (w : World) : CTy T L → Bool
    | .array t _ => w.containsLinear t
    | .tuple ts _ => w.linearFields ts
    | .named x [] [] [] => w.linearNames.contains x
    | _ => false
  def World.linearFields (w : World) : List (CTy T L) → Bool
    | [] => false
    | t::ts => w.containsLinear t || w.linearFields ts
end

def World.nonPlain (w : World) (ty : CTy T L) : Bool :=
  w.cleanup ty || w.containsLinear ty

def World.glueSigs (w : World) : List (String × Header) :=
  let declared := w.records.map (fun (x,_) => (x,Ty.record x)) ++
    w.enums.map (fun (x,_) => (x,Ty.enumType x))
  declared.filterMap fun (x,t) =>
    if w.cleanup (T := Unit) (L := Unit) t.core then
      some (glue x, {params := [("$owned", .val, t)]})
    else none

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
  plain t := w.nonPlain t = false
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
    | .named x [] [] [] => (w.enums.lookup x).map fun d =>
        d.variants.map fun (v,fields) => (v,Ty.coreFields fields)
    | _ => none
  union _ := none
  statics _ := none
  exitOf _ _ := none
  usize := 64
  complete _ := True

theorem fragmentValue (K : Logic T L) (w : World) (ty : CTy T L) :
    ¬ (declarations K w).lentOnly ty := id

/-- No type of the fragment is a slice or text. -/
theorem sizedCore (K : Logic T L) (w : World) (t : Ty) :
    (declarations K w).unsized (t.core : CTy T L) = false := by
  cases t <;> simp [declarations, Ty.core, CTy.unsized]

theorem sizedHeader (K : Logic T L) (w : World) (h : Header) :
    (declarations K w).sizedSignature (h.sig K) = true := by
  simp [Decls.sizedSignature, Header.sig, sizedCore]

end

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
