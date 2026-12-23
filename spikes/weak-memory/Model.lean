import Std

/- Finite, straight-line threads on disjoint, initialized atomic i32 locations.
   A candidate supplies a modification position for every write and a source
   position for every read. Rank zero names the initialization of that location. -/
namespace Weak

-- By construction a load cannot release and a store cannot acquire.
inductive Op where
  | load (loc : Nat) (acq : Bool)
  | store (loc : Nat) (value : UInt32) (rel : Bool)
  | xchg (loc : Nat) (value : UInt32) (acq rel : Bool)
  deriving DecidableEq, Repr

def Op.locate : Op → Nat
  | .load x _ | .store x .. | .xchg x .. => x

def Op.value : Op → UInt32
  | .load .. => 0
  | .store _ v _ | .xchg _ v .. => v

def Op.writes : Op → Bool | .load .. => false | _ => true
def Op.reads : Op → Bool | .store .. => false | _ => true
def Op.release : Op → Bool | .load .. => false | .store _ _ r | .xchg _ _ _ r => r
def Op.acquire : Op → Bool | .store .. => false | .load _ a | .xchg _ _ a _ => a

structure Event where
  tid : Nat
  pc : Nat
  op : Op
  rank : Nat
  deriving DecidableEq, Repr

abbrev Trace := List Event
abbrev Program := List (List Op)
abbrev Edges := List (Event × Event)

def Event.loc (e : Event) := e.op.locate
-- The rank immediately before a write is the only possible source of exchange.
-- For a store this is an ordering boundary, not a read.
def Event.before (e : Event) := if e.op.writes then e.rank - 1 else e.rank

def po (a b : Event) : Bool := a.tid == b.tid && a.pc < b.pc
def rf (a b : Event) : Bool :=
  a.op.writes && b.op.reads && a.loc == b.loc && a.rank == b.before

-- C++20-style release sequence. Every intervening modification up to and
-- including the source must be an RMW. A plain atomic store breaks the chain.
def sync (es : Trace) (a b : Event) : Bool :=
  a.op.release && b.op.acquire && a.loc == b.loc && a.rank ≤ b.before &&
  !(es.any fun c => c.loc == a.loc && a.rank < c.rank && c.rank ≤ b.before &&
    c.op.writes && !c.op.reads)

def pairs (es : Trace) : Edges := es.flatMap fun a => es.map (a, ·)
def arrows (es : Trace) (f : Event → Event → Bool) : Edges :=
  (pairs es).filter fun (a,b) => f a b

-- Extend paths by one edge per round. Early termination is unnecessary here.
def reach (es : Trace) (base : Edges) : Nat → Edges
  | 0 => base
  | n+1 =>
    let old := reach es base n
    old ++ (arrows es fun a b => !old.contains (a,b) &&
      es.any fun c => old.contains (a,c) && base.contains (c,b))

def hbBase (es : Trace) := arrows es fun a b => po a b || sync es a b
def hb (es : Trace) := reach es (hbBase es) es.length
def acyclic (r : Edges) := r.all fun (a,b) => a != b

-- All four coherence cases. Two reads may see the same rank. A following
-- modification must have a strictly greater rank. Xchg both reads and writes.
def coherent (es : Trace) : Bool :=
  (hb es).all fun (a,b) => a.loc != b.loc || a.rank ≤ b.before

-- Separate switch for the RC11 no-thin-air constraint on this fragment.
-- Do not attribute this extra restriction to LLVM.
def nta (es : Trace) : Bool :=
  acyclic (reach es (arrows es fun a b => po a b || rf a b) es.length)

def distinctWrites (es : Trace) : Bool :=
  (es.filter (·.op.writes) |>.map fun e => (e.loc,e.rank)).eraseDups.length ==
    (es.filter (·.op.writes)).length

def consistent (es : Trace) : Bool := distinctWrites es && acyclic (hb es) && coherent es

def choose {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest =>
    let tails := choose rest
    xs.flatMap fun x => tails.map (x :: ·)

-- Every location with n modifications gets distinct ranks in [1,n], hence
-- a permutation. Each independent load can observe any rank in [0,n].
def candidates (p : Program) : List Trace :=
  let ops := p.flatten
  choose (p.zipIdx.flatMap fun (ts,t) => ts.zipIdx.map fun (op,i) =>
    let n := (ops.filter fun o => o.writes && o.locate == op.locate).length
    let ranks := if op.writes then (List.range n).map (·+1) else List.range (n+1)
    ranks.map fun k => ⟨t,i,op,k⟩)

def observe (es : Trace) : List UInt32 :=
  (es.filter (·.op.reads)).map fun e =>
    match es.find? (rf · e) with
    | none => 0
    | some w => w.op.value

def outcomes (p : Program) (strict : Bool) : List (List UInt32) :=
  (((candidates p).filter fun es => consistent es && (!strict || nta es)).map observe).eraseDups

-- Same Op as the semantics. Default LLVM synchronization scope, aligned words.
def Op.order (o : Op) : String :=
  match o.acquire, o.release with
  | false,false => "monotonic"
  | false,true => "release"
  | true,false => "acquire"
  | true,true => "acq_rel"

def Op.llvm (o : Op) (id : Nat) : String :=
  let ptr := s!"ptr @x{o.locate}"
  let body := match o with
    | .load .. => s!"%r{id} = load atomic i32, {ptr}"
    | .store .. => s!"store atomic i32 {o.value}, {ptr}"
    | .xchg .. => s!"%r{id} = atomicrmw xchg {ptr}, i32 {o.value}"
  s!"{body} {o.order}, align 4"

end Weak
