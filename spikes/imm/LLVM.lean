import Integration
import Dependency

/- Memory instructions for aligned i32 objects in LLVM's system scope. A single
   operation can have two IMM events. Values in load labels are observations,
   never constants embedded in a load instruction. -/
namespace LLVM
open IMM Lowering

inductive Inst where
  | load (key : Nat)
  | store (key : Nat) (v : UInt32)
  | fence
  | exchange (key : Nat) (v : UInt32)
  | cas (key : Nat) (expected desired : UInt32)
  deriving Repr, DecidableEq

def lowerOne : Label → Inst
  | .read _ _ l _ => .load l
  | .write _ _ l v => .store l v.toUInt32
  | .fence _ => .fence

def lowerPair (read write : Label) (expected : Option UInt32) : Option Inst :=
  match read,write with
  | .read _ _ l _,.write _ _ k v =>
    if l ≠ k then none else some (match expected with
      | none => .exchange l v.toUInt32
      | some n => .cas l n v.toUInt32)
  | _,_ => none

def observe (result : UInt32) : Inst → List Action
  | .load l => [.load l result.toNat]
  | .store l v => [.store l v.toNat]
  | .fence => [.barrier]
  | .exchange l v => [.load l result.toNat,.store l v.toNat]
  | .cas l n v => if n = result then [.load l result.toNat,.store l v.toNat]
    else [.load l result.toNat]

def Sized (l : Label) := ∀ n, l.val = some n → n < 2^32

theorem singleton {l} (bound : Sized l) (result : UInt32)
    (read : l.reads → l.val = some result.toNat) :
    observe result (lowerOne l) = [lower l] := by
  cases l with
  | fence => rfl
  | read x m k v =>
    have e : v = result.toNat := Option.some.inj (read trivial)
    subst v; rfl
  | write x m k v =>
    have e := bound v rfl
    simp [observe,lowerOne,lower,Nat.mod_eq_of_lt e]

theorem pair (l : Nat) (v r : UInt32) (x y : Bool) (m n : Mode)
    (exp : Option UInt32) (success : ∀ a, exp = some a → a = r) :
    let i := Label.read x m l r.toNat
    let j := Label.write y n l v.toNat
    (lowerPair i j exp).map (observe r) = some [lower i,lower j] := by
  cases exp with
  | none => simp [lowerPair,observe,lower]
  | some a =>
    have e := success a rfl
    subst a; simp [lowerPair,observe,lower]

theorem failedCAS (l : Nat) (r expected desired : UInt32) (miss : expected ≠ r) :
    observe r (.cas l expected desired) = [.load l r.toNat] := by simp [observe,miss]

def render (i : Inst) (dst : Nat) : String :=
  match i with
  | .load l => s!"%v{dst} = load atomic i32, ptr @x{l} seq_cst, align 4"
  | .store l n => s!"store atomic i32 {n}, ptr @x{l} seq_cst, align 4"
  | .fence => "fence seq_cst"
  | .exchange l v => s!"%v{dst} = atomicrmw xchg ptr @x{l}, i32 {v} seq_cst, align 4"
  | .cas l n v => s!"%v{dst} = cmpxchg ptr @x{l}, i32 {n}, i32 {v} seq_cst seq_cst, align 4"

-- The translation validator only accepts a target event image after
-- checking decoded actions against the logical source and the schedule.
def Checked (p : Skeleton) (t : Event → Action) (k : Rank) (fromWrite : Event → Event) :=
  (∀ i, p.events i → t i = p.emit i) ∧
  (∀ ⦃a b⦄, p.events a → p.events b → k a = k b → a = b) ∧ Adv k p.sb ∧
  (∀ ⦃r⦄, p.events r → (t r).isLoad →
    p.events (fromWrite r) ∧ (t (fromWrite r)).isStore ∧ (t (fromWrite r)).loc = (t r).loc ∧
    (t (fromWrite r)).val = (t r).val ∧ k (fromWrite r) < k r) ∧
  (∀ ⦃r w⦄, p.events r → (t r).isLoad → p.events w → (t w).isStore →
    (t w).loc = (t r).loc → k w < k r → k w ≤ k (fromWrite r)) ∧
  (∀ ⦃r w⦄, p.rmw r w → k w = k r + 1)

theorem validate {p : Skeleton} {t k src} (wf : p.WellFormed) (h : Checked p t k src) :
    (p.graph k src).Legal := by
  obtain ⟨eq,inj,po,rd,last,fused⟩ := h
  apply Skeleton.refines wf
  refine ⟨fun a b => inj a b,po,?_,?_,fun e => fused e⟩
  · intro r er read
    have obs := rd er (by rwa [eq r er])
    rwa [eq r er,eq _ obs.1] at obs
  intro r w er rr ew ww loc lt
  exact last er (by rwa [eq _ er]) ew (by rwa [eq _ ew]) (by rwa [eq _ er,eq _ ew]) lt

-- The integrated source program leaves the result of the payload load free.
open Demo
def candidate (v result : UInt32) : Skeleton :=
  {program v.toNat with labels := fun i =>
    if i = take then .read false .plain 0 result.toNat else labels v.toNat i}

theorem layoutCandidate (v result) : (candidate v result).WellFormed := by
  have first := layout v.toNat
  refine ⟨first.live,?_,fun _ => rfl,fun h => False.elim h,fun h => False.elim h,fun h => False.elim h,first.closed,
    first.rmw,fun h => False.elim h,fun h => False.elim h⟩
  intro i k h eq
  by_cases e : i = take
  · subst i; simp [candidate,Label.loc] at eq
    subst k; change _ ∈ live; decide
  exact first.init h (by simpa [candidate,e,program] using eq)

-- Emission is independent of the nondeterministic read result.
theorem sameProgram (v r : UInt32) (i : Event) :
    lowerOne ((candidate v r).labels i) = lowerOne (labels v.toNat i) := by
  by_cases e : i = take
  · subst i; rfl
  simp [candidate,e]

theorem correctResult {v result : UInt32} {t k src}
    (h : Checked (candidate v result) t k src) :
    let g := (candidate v result).graph k src
    result = v ∧ Runtime.Steps g initial (finalState v.toNat) ∧ Runtime.Inv g (finalState v.toNat) := by
  let g := (candidate v result).graph k src
  have done : Completed g v.toNat := by
    refine ⟨validate (layoutCandidate v result) h,fun _ => Iff.rfl,?_,trivial,rfl⟩
    intro i _ ne
    change (candidate v result).labels i = _
    simp [candidate,ne]
  obtain ⟨p,q,eq⟩ := allCompleted done
  change some result.toNat = some v.toNat at eq
  exact ⟨UInt32.toNat_inj.mp (Option.some.inj eq),p,q⟩
end LLVM

namespace LLVM
open IMM Lowering Demo
theorem feasible (v : UInt32) :
    Checked (candidate v v) (program v.toNat).emit rank source := by
  have eq : candidate v v = program v.toNat := by
    have f : (fun i => if i = take then Label.read false .plain 0 v.toNat
      else labels v.toNat i) = labels v.toNat := by
      funext i
      by_cases h : i = take
      · subst i; rfl
      simp [h]
    unfold candidate
    rw [f]; rfl
  rw [eq]
  have h := serialRun v.toNat
  exact ⟨fun _ _ => rfl,fun _ _ a b => h.injective a b,h.program,
    fun _ r => h.read r,fun _ _ r => h.latest r,fun _ _ m => h.fused m⟩
end LLVM

namespace LLVM
open IMM Demo

-- A concrete target read observation for a successful path. The four
-- worker bodies are obtained from 'labels v' only. Which value is supplied
-- to payload load 13 is determined by the run, never by its instruction.
def instructions (v : UInt32) (i : Event) : Inst := lowerOne (labels v.toNat i)
def observation (v answer : UInt32) (i : Event) : Lowering.Action :=
  (observe (if i = take then answer else 1) (instructions v i)).headD .barrier

theorem decode (v answer : UInt32) (i : Event) (mem : i ∈ live) :
    observation v answer i = (candidate v answer).emit i := by
  have size : Sized ((candidate v answer).labels i) := by
    by_cases e : i = take
    · subst i; intro n eq
      change some answer.toNat = some n at eq
      rw [← Option.some.inj eq]; exact answer.toBitVec.isLt
    simp only [candidate,e,↓reduceIte]
    unfold labels; split <;> simp [Sized,Label.val] <;> exact v.toBitVec.isLt
  have read : ((candidate v answer).labels i).reads →
      ((candidate v answer).labels i).val = some (if i = take then answer else 1 : UInt32).toNat := by
    by_cases e : i = take
    · subst i; intro _; rfl
    simp only [candidate,e,↓reduceIte]
    simp only [live,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact fun _ => rfl | exact fun bad => False.elim bad | contradiction
  unfold observation instructions
  rw [← sameProgram v answer i, singleton size _ read]; rfl

-- Independent target contract on the emitted instruction observations.
-- Every entry in the global order is live, and only successful flag tests
-- reach the end. Initialization is included as the first six pseudo-stores.
structure CompletedSC (v answer : UInt32) (k : Rank) (src : Event → Event) : Prop where
  total : ∀ {a b}, a ∈ live → b ∈ live → k a = k b → a = b
  po : ∀ {a b}, a ∈ live → b ∈ live → before a b → k a < k b
  origin : ∀ {r}, r ∈ live → (observation v answer r).isLoad →
    src r ∈ live ∧ (observation v answer (src r)).isStore ∧
    (observation v answer (src r)).loc = (observation v answer r).loc ∧
    (observation v answer (src r)).val = (observation v answer r).val ∧ k (src r) < k r
  newest : ∀ {r w}, r ∈ live → (observation v answer r).isLoad → w ∈ live →
    (observation v answer w).isStore → (observation v answer w).loc =
    (observation v answer r).loc → k w < k r → k w ≤ k (src r)

theorem refineCompleted {v answer k src} (run : CompletedSC v answer k src) :
    answer = v ∧
    let g := (candidate v answer).graph k src
    g.Legal ∧ Runtime.Steps g initial (finalState v.toNat) ∧ Runtime.Inv g (finalState v.toNat) := by
  have checked : Checked (candidate v answer) (observation v answer) k src :=
    ⟨fun i hi => decode v answer i hi,fun _ _ ha hb => run.total ha hb,
      fun _ _ e => run.po e.1 e.2.1 e.2.2,fun _ a => run.origin a,
      fun _ _ a => run.newest a,fun _ _ h => False.elim h⟩
  exact ⟨(correctResult checked).1,validate (layoutCandidate v answer) checked,(correctResult checked).2⟩

theorem completesSC (v : UInt32) : CompletedSC v v rank source := by
  have h := feasible v
  have eq : ∀ i, i ∈ live → observation v v i = (program v.toNat).emit i :=
    fun i l => (decode _ _ _ l).trans (h.1 i l).symm
  have r := serialRun v.toNat
  refine ⟨fun a b => r.injective a b,fun a b e => r.program ⟨a,b,e⟩,?_,?_⟩
  · intro i hi rd
    rw [eq i hi] at rd
    have u := r.read hi rd
    rwa [eq _ hi,eq _ u.1]
  intro i j hi rd hj wr loc lt
  rw [eq _ hi] at rd
  rw [eq _ hj] at wr
  rw [eq _ hj,eq _ hi] at loc
  exact r.latest hi rd hj wr loc lt
end LLVM
