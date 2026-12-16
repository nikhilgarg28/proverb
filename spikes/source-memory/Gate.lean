import Proverb.Ledger
import Meaning
/- The gate checks all prefixes even if no completed compatible graph exists.
   Every possible atomic reply is considered here. The graph narrows replies
   only for functional specifications. Ordinary data stay in the cell. -/
namespace Safe
open Source
inductive Cell where
  | fresh | vacant | plain (v : Word) | atomic | dead
  deriving DecidableEq, Repr

-- One naturally aligned i32 slot per fresh allocation identity.
structure Ptr where
  block : Nat
  byteOffset : Nat := 0
  deriving DecidableEq, Repr

inductive ReadOrder where | relaxed | acquire | sc deriving Repr, DecidableEq
inductive WriteOrder where | relaxed | release | sc deriving Repr, DecidableEq
inductive UpdateOrder where | relaxed | acquire | release | both | sc deriving Repr, DecidableEq
inductive FenceOrder where | acquire | release | both | sc deriving Repr, DecidableEq

def permitsFailure (good : UpdateOrder) (bad : ReadOrder) : Bool :=
  match bad with
  | .relaxed => true
  | .acquire => good == .acquire || good == .both || good == .sc
  | .sc => good == .sc

inductive Op where
  | allocate | free
  | init (v : Word) | initAtomic (v : Word)
  | load | store (v : Word) | take | takeAtomic
  | aload (o : ReadOrder) | astore (o : WriteOrder) (v : Word)
  | swap (o : UpdateOrder) (v : Word)
  | add (o : UpdateOrder) (delta : Word)
  | cas (yes : UpdateOrder) (no : ReadOrder) (expect desired : Word)
  deriving Repr, DecidableEq

def Op.shared : Op → Bool
  | .load | .aload .. | .astore .. | .swap .. | .add .. | .cas .. => true
  | _ => false

-- Total account of state requirements. None means fault. Atomic return values
-- are unconstrained at this layer. The graph supplies their exact source.
def atomicResult (guess : Word) : Op → Option Word
  | .aload _ | .swap .. | .add .. => some guess
  | .astore .. => some 0
  | .cas yes no _ _ => if permitsFailure yes no then some guess else none
  | _ => none

def Op.ordinaryRead : Op → Bool | .load => true | _ => false

def observe (guess : Word) (c : Cell) (op : Op) : Option Word :=
  match c with
  | .plain v => if op.ordinaryRead then some v else none
  | .atomic => atomicResult guess op
  | _ => none

def exclusive (guess : Word) : Cell → Op → Option (Word × Cell)
  | .fresh,.allocate => some (0,.vacant)
  | .vacant,.free => some (0,.dead)
  | .vacant,.init v => some (0,.plain v)
  | .vacant,.initAtomic _ => some (0,.atomic)
  | .plain _,.store v => some (0,.plain v)
  | .plain v,.take => some (v,.vacant)
  | .atomic,.takeAtomic => some (guess,.vacant)
  | _,_ => none

def perform (guess : Word) (c : Cell) (op : Op) : Option (Word × Cell) :=
  if op.shared then (observe guess c op).map (·,c) else exclusive guess c op

abbrev Mem := Nat → Cell
def set {α : Type} (m : Nat → α) (i : Nat) (x : α) := fun k => if k = i then x else m k

-- Raw execution does not check authority or inspect proof values.
def raw (m : Mem) (p : Ptr) (op : Op) (guess : Word) : Option (Word × Mem) := do
  if p.byteOffset % 4 != 0 || p.byteOffset + 4 > 4 then none else
    let (v,c) ← perform guess (m p.block) op
    some (v,set m p.block c)

inductive Share where
  | unit | half (c : Cell) | full (c : Cell) | clash
  deriving Repr, DecidableEq
def combine : Share → Share → Share
  | .unit,y => y
  | x,.unit => x
  | .half a,.half b => if a = b then .full a else .clash
  | _,_ => .clash

theorem comm (a b) : combine a b = combine b a := by
  cases a <;> cases b <;> simp [combine]; grind
theorem assoc (a b c) : combine (combine a b) c = combine a (combine b c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | grind [combine]
instance charter : Proverb.Charter Share where
  join := combine
  valid s := s ≠ .clash
  empty := .unit
  comm := comm
  assoc := assoc
  unit s := by cases s <;> rfl
  valid_part a b h e := by subst a; cases b <;> contradiction
  valid_empty := by decide

abbrev Wallet := Nat → Share
def join (a b : Wallet) : Wallet := fun k => combine (a k) (b k)
def balance (m : Mem) (s : Wallet) := ∀ k, s k = .full (m k)
def can (s : Share) (op : Op) : Bool :=
  match s with
  | .full _ => true
  | .half _ => op.shared
  | _ => false

-- Computable local pre/post rule. No visibility into another thread's wallet.
def checkCell (s : Share) (op : Op) (guess : Word) : Option (Word × Share) :=
  match s with
  | .full c => (perform guess c op).map fun (v,d) => (v,.full d)
  | .half c => if op.shared then (perform guess c op).map fun (v,d) => (v,.half d) else none
  | _ => none
def issue (s : Wallet) (p : Ptr) (op : Op) (guess : Word) : Option (Word × Wallet) := do
  if p.byteOffset != 0 then none else
    let (v,x) ← checkCell (s p.block) op guess
    some (v,set s p.block x)

theorem unchanged {op : Op} {u v c d} (h : op.shared) (ok : perform u c op = some (v,d)) :
    d = c := by
  simp [perform,h] at ok
  exact ok.choose_spec.2.2.symm

theorem cellFrame {x y z c op u v} (eq : combine x y = .full c)
    (ok : checkCell x op u = some (v,z)) :
    can x op ∧ ∃ d, perform u c op = some (v,d) ∧ combine z y = .full d := by
  cases x with
  | unit | clash => contradiction
  | full a =>
    cases y <;> try contradiction
    simp [combine] at eq; subst a
    cases e : perform u c op with
    | none => simp [checkCell,e] at ok
    | some pair =>
      obtain ⟨out,d⟩ := pair
      simp [checkCell,e] at ok; obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,d,rfl,rfl⟩
  | half a =>
    cases y <;> try contradiction
    simp [combine] at eq
    split at eq <;> try contradiction
    rename_i h; subst_vars
    simp at eq; subst c
    by_cases sh : op.shared = true
    · cases e : perform u _ op with
      | none => simp [checkCell,sh,e] at ok
      | some pair =>
        obtain ⟨out,d⟩ := pair
        simp [checkCell,sh,e] at ok; obtain ⟨rfl,rfl⟩ := ok
        have := unchanged sh e
        subst d
        exact ⟨sh,_,rfl,by simp [combine]⟩
    simp [checkCell,sh] at ok

theorem sound {s f p op u v t m} (b : balance m (join s f))
    (ok : issue s p op u = some (v,t)) :
    can (s p.block) op ∧ ∃ m', raw m p op u = some (v,m') ∧ balance m' (join t f) := by
  by_cases off : p.byteOffset = 0
  · cases h : checkCell (s p.block) op u with
    | none => simp [issue,off,h] at ok
    | some z =>
      obtain ⟨w,x⟩ := z
      simp [issue,off,h] at ok
      obtain ⟨rfl,rfl⟩ := ok
      obtain ⟨ca,d,doit,after⟩ := cellFrame (b p.block) h
      refine ⟨ca,set m p.block d,by simp [raw,off,doit],?_⟩
      intro k; by_cases e : k = p.block
      · subst k; simpa [set,join] using after
      simpa [set,join,e] using b k
  simp [issue,off] at ok
end Safe
