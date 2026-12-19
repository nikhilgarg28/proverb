import Dependency
/- Operational front end for the instruction forms of upstream Prog.v and
   ProgToExecution.v. Each candidate guesses observed words, which IMM checks
   globally. Data, control, address and CAS dependencies come from execution. -/
namespace Program
open IMM
structure Val where
  n : Nat
  deps : List Event := []
  deriving Repr, DecidableEq

abbrev Registers := Nat → Val
inductive Arg where | imm (n : Nat) | reg (i : Nat)
inductive Binary where | add | sub | mul | bor | band
inductive Expr where
  | val (x : Arg)
  | zero (x : Arg)
  | binary (op : Binary) (x y : Arg)
inductive Addr where | fixed (x : Nat) | choice (test : Arg) (yes no : Nat)

def read (rs : Registers) : Arg → Val
  | .imm n => ⟨n,[]⟩
  | .reg i => rs i
def eval (rs : Registers) : Expr → Val
  | .val a => read rs a
  | .zero a => let x := read rs a; ⟨if x.n = 0 then 1 else 0,x.deps⟩
  | .binary op a b =>
    let x := read rs a
    let y := read rs b
    let n := match op with
      | .add => x.n + y.n
      | .sub => x.n - y.n
      | .mul => x.n * y.n
      | .bor => x.n ||| y.n
      | .band => x.n &&& y.n
    ⟨n,x.deps ++ y.deps⟩
def address (rs : Registers) : Addr → Val
  | .fixed k => ⟨k,[]⟩
  | .choice t yes no =>
    let x := read rs t
    ⟨if x.n = 0 then no else yes,x.deps⟩

inductive Update where
  | exchange (e : Expr)
  | fetchAdd (e : Expr)
  | cas (test new : Expr)
inductive Instr where
  | assign (dst : Nat) (rhs : Expr)
  | branch (test : Expr) (target : Nat)
  | load (m : Mode) (dst : Nat) (addr : Addr)
  | store (m : Mode) (addr : Addr) (rhs : Expr)
  | fence (m : Mode)
  | update (op : Update) (exclusive strong : Bool) (mr mw : Mode) (dst : Nat) (addr : Addr)

structure Node where
  lab : Label
  data : List Event := []
  addr : List Event := []
  ctrl : List Event := []
  casdep : List Event := []
  pair : Option Event := none
  deriving DecidableEq, Repr

structure State where
  pc : Nat := 0
  regs : Registers := fun _ => ⟨0,[]⟩
  nodes : List Node := []
  control : List Event := []

def set (s : State) (i : Nat) (v : Val) : State :=
  {s with regs := fun j => if i = j then v else s.regs j}
def advance (s : State) (emitted : List Node) : State :=
  {s with pc := s.pc + 1, nodes := s.nodes ++ emitted}

def operation (rs : Registers) (r : Event) (old : Nat) : Update → List Event × Option Val
  | .exchange e => ([],some (eval rs e))
  | .fetchAdd e =>
    let v := eval rs e
    ([],some ⟨old + v.n,r :: v.deps⟩)
  | .cas expected desired =>
    let v := eval rs expected
    (v.deps,if old = v.n then some (eval rs desired) else none)

def execute (agent : Nat) (s : State) (reply : Nat) : Instr → State :=
  let id := Event.step agent s.nodes.length
  let loaded := Val.mk reply [id]
  fun i => match i with
  | .assign k e => set (advance s []) k (eval s.regs e)
  | .branch e j =>
    let test := eval s.regs e
    {s with pc := if test.n = 0 then s.pc+1 else j, control := test.deps ++ s.control}
  | .fence m => advance s [{ lab := .fence m, ctrl := s.control }]
  | .load m k l =>
    let a := address s.regs l
    set (advance s [{lab := .read false m a.n reply, addr := a.deps, ctrl := s.control}]) k loaded
  | .store m l rhs =>
    let a := address s.regs l
    let v := eval s.regs rhs
    advance s [{lab := .write false m a.n v.n, data := v.deps, addr := a.deps, ctrl := s.control}]
  | .update op ex strong mr mw dst loc =>
    let a := address s.regs loc
    let (cmp,result) := operation s.regs id reply op
    let rd : Node := {lab := .read ex mr a.n reply, addr := a.deps, ctrl := s.control, casdep := cmp}
    let outputs := match result with
      | none => [rd]
      | some v =>
        [rd,{lab := .write strong mw a.n v.n, data := v.deps, addr := a.deps,
             ctrl := s.control, pair := some id}]
    set (advance s outputs) dst loaded

-- Unbounded finite paths through loops. No fuel parameter in the semantics.
inductive Executes (id : Nat) (code : List Instr) : State → State → Prop where
  | stop (s : State) : s.pc ≥ code.length → Executes id code s s
  | next {s final i} (reply : Nat) : code[s.pc]? = some i →
    Executes id code (execute id s reply i) final → Executes id code s final

abbrev Program := Nat → Option (List Instr)
abbrev Traces := Nat → List Node
def projects (p : Program) (ts : Traces) := ∀ t, match p t with
  | none => ts t = []
  | some code => t ≠ 0 ∧ ∃ final, Executes t code {} final ∧ ts t = final.nodes

def get (ts : Traces) : Event → Option Node
  | .init l => some {lab := .write false .plain l 0}
  | .step t i => (ts t)[i]?

def edges (ts : Traces) (deps : Node → List Event) : Rel :=
  fun a b => ∃ n, get ts b = some n ∧ a ∈ deps n

def assemble (ts : Traces) (rf co : Rel) : Graph where
  E e := match e with
    | .step t i => i < (ts t).length
    | .init l => ∃ t n, n ∈ ts t ∧ n.lab.loc = some l
  threads t := t = 0 ∨ ts t ≠ []
  lab e := ((get ts e).getD {lab := .fence .plain}).lab
  rmw a b := ∃ n, get ts b = some n ∧ n.pair = some a
  data := edges ts Node.data
  addr := edges ts Node.addr
  ctrl := edges ts Node.ctrl
  casdep := edges ts Node.casdep
  rf := rf
  co := co

def accepts (p : Program) (ts : Traces) (rf co : Rel) :=
  projects p ts ∧ (assemble ts rf co).Legal

-- The syntactic data dependency survives constant-valued local operations.
def worker (x y : Nat) (folded : Bool) : List Instr :=
  [.load .relaxed 0 (.fixed x),
   .assign 1 (.binary .bor (.reg 0) (.imm 1)),
   .assign 2 (.binary .band (.reg 1) (.imm 1)),
   .store .relaxed (.fixed y) (.val (if folded then .imm 1 else .reg 2))]

def straight (id reply : Nat) (code : List Instr) :=
  code.foldl (fun s op => execute id s reply op) {}

theorem workerRuns (id x y v : Nat) (opt : Bool) :
    Executes id (worker x y opt) {} (straight id v (worker x y opt)) :=
  .next v rfl (.next v rfl (.next v rfl (.next v rfl (.stop _ (Nat.le_refl 4)))))

def traces (folded : Bool) : Traces
  | 1 => (straight 1 1 (worker 0 1 folded)).nodes
  | 2 => (straight 2 1 (worker 1 0 folded)).nodes
  | _ => []

def workers (folded : Bool) : Program
  | 1 => some (worker 0 1 folded)
  | 2 => some (worker 1 0 folded)
  | _ => none

theorem projectsWorkers (o : Bool) : projects (workers o) (traces o) := by
  rintro (_|_|_|t)
  · rfl
  · exact ⟨by decide,_,workerRuns 1 0 1 1 o,rfl⟩
  · exact ⟨by decide,_,workerRuns 2 1 0 1 o,rfl⟩
  · rfl

open IMM.Fold
theorem forbidGenerated {rf co} (ok : (assemble (traces false) rf co).Legal)
    (bc : rf b c) (da : rf d a) : False := by
  apply Graph.dependentLB (a := a) (b := b) (c := c) (d := d) ok
  · exact ⟨_,rfl,List.Mem.head _⟩
  · exact ⟨bc,fun h => (by decide : (1:Nat) ≠ 2) h.2.2.1⟩
  · exact ⟨_,rfl,List.Mem.head _⟩
  · exact ⟨da,fun h => (by decide : (2:Nat) ≠ 1) h.2.2.1⟩

def exercise (expected : Nat) :=
  (straight 9 7 [.load .relaxed 0 (.fixed 0),.branch (.val (.reg 0)) 2,
   .update (.cas (.val (.reg 0)) (.val (.reg 0))) true true .acquire .release 1
     (.choice (.reg 0) 2 3)]).nodes ++
  (straight 9 expected [.update (.cas (.val (.imm 7)) (.val (.imm 5)))
     true false .acquire .release 2 (.fixed 4)]).nodes

example : (exercise 7)[1]?.map Node.casdep = some [.step 9 0] := by decide
example : (exercise 7)[2]?.map Node.addr = some [.step 9 0] := by decide
example : (exercise 7)[2]?.map Node.ctrl = some [.step 9 0] := by decide
example : (exercise 7)[2]?.map Node.pair = some (some (.step 9 1)) := by decide
example : (exercise 6).length = 4 ∧ (exercise 7).length = 5 := by decide
end Program

namespace Program
open IMM IMM.Fold Event
def plainTrace : Traces
  | 1 => [{lab := label a},{lab := label b}]
  | 2 => [{lab := label c},{lab := label d}]
  | _ => []
theorem constant : traces true = plainTrace := by
  funext t; match t with
  | 0 | 1 | 2 | _ + 3 => rfl

theorem noEdges (p : Node → List Event) (h : ∀ l, p {lab := l} = []) :
    edges plainTrace p = dead := by
  funext i j; apply propext; constructor
  · rintro ⟨n,getN,mem⟩
    suffices all : ∃ l, n = {lab := l} by
      obtain ⟨l,rfl⟩ := all; simp [h] at mem
    cases j with
    | init x => exact ⟨_,(Option.some.inj getN).symm⟩
    | step t k =>
      match t,k with
      | 1,0 | 1,1 | 2,0 | 2,1 => exact ⟨_,(Option.some.inj getN).symm⟩
      | 0,_ | _+3,_ | 1,_+2 | 2,_+2 => cases getN
  exact fun h => False.elim h

set_option maxHeartbeats 1200000
theorem generated : assemble (traces true) G.rf G.co = G := by
  rw [constant]
  unfold G exampleGraph assemble
  rw [Graph.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,noEdges _ (fun _ => rfl),noEdges _ (fun _ => rfl),
    noEdges _ (fun _ => rfl),rfl,rfl⟩
  · funext e; apply propext
    cases e with
    | init l =>
      constructor
      · rintro ⟨t,n,mem,eq⟩
        match t with
        | 0 | _+3 => simp [plainTrace] at mem
        | 1 | 2 =>
          simp [plainTrace] at mem
          rcases mem with rfl | rfl <;>
            simp [label,Label.loc,a,b,c,d] at eq <;> subst l <;> simp [active,x,y]
      · simp [active,a,b,c,d,x,y]
        intro h; rcases h with rfl|rfl
        · exact ⟨1,{lab := label a},by simp [plainTrace],rfl⟩
        · exact ⟨2,{lab := label c},by simp [plainTrace],rfl⟩
    | step t i =>
      match t with
      | 0 | 1 | 2 | _+3 =>
        simp [active,plainTrace,a,b,c,d,x,y] <;> omega
  · funext t; apply propext
    match t with
    | 0 | 1 | 2 | _+3 => simp [plainTrace]
  · funext e
    match e with
    | .init _ | .step 0 _ | .step 1 0 | .step 1 1 | .step 2 0 | .step 2 1
    | .step 1 (_+2) | .step 2 (_+2) | .step (_+3) _ => rfl
  · funext i j; apply propext; constructor
    · rintro ⟨n,hn,eq⟩
      match j with
      | .init _ | .step 0 _ | .step 1 0 | .step 1 1 | .step 2 0 | .step 2 1
      | .step 1 (_+2) | .step 2 (_+2) | .step (_+3) _ =>
        simp [get,plainTrace] at hn <;> subst n <;> cases eq
    exact fun h => False.elim h
  rw [noEdges Node.data (fun _ => rfl)]
  funext i j; simp [dead]

theorem optimizedExecution : accepts (workers true) (traces true) G.rf G.co :=
  ⟨projectsWorkers true, by rw [generated]; exact optimizedAllowed⟩
end Program
