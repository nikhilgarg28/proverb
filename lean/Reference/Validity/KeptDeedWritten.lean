import Reference.Validity.KeptDeedTransport
import Reference.Validity.KeptDeedExamples

/-! A structured permission after RFC 0080 uses explicit transport.
An index proof already in the context does not change the type by itself.
The legacy chapter 8 equality step has its own distinct input judgment. -/
namespace Reference.Validity.KeptDeedWritten
open KeptDeedTransport KeptDeedExamples KeptDeedCheck KeptDeedBind KeptDeedTerms
open VersionRead TransportStep TransportCases

variable {V : Type} (val : Statement → V)

-- spec: logic.kept.deed logic.transport
def a : Statement := .rigid 7
-- spec: logic.kept.deed logic.transport
def b : Statement := .rigid 8
-- spec: logic.kept.deed logic.transport
def x : Statement := .rigid 9
-- spec: logic.kept.deed logic.transport
def y : Statement := .rigid 10

-- spec: logic.kept.deed logic.transport
def two : Template := ⟨2,[.rigid 8,.rigid 10]⟩

-- spec: logic.kept.deed logic.transport perm.value
theorem forward (same : val a = val b) :
    transfer val share start [proof val 0 a b same] (.present source) =
      .ok ⟨none,⟨17,2,[b,x]⟩⟩ := rfl

-- spec: logic.kept.deed logic.transport
theorem incomplete (same : val a = val b) :
    transfer val two start [proof val 0 a b same] (.present source) = .error () := rfl

-- spec: logic.kept.deed logic.transport
theorem complete (same : val a = val b) (other : val x = val y) :
    transfer val two start [proof val 0 a b same,proof val 1 x y other] (.present source) =
      .ok ⟨none,⟨17,2,[b,y]⟩⟩ := rfl

-- spec: logic.kept.deed
theorem missing : transfer val share start [] .omitted = .error () := rfl

-- spec: logic.kept.deed logic.transport perm.index-eq
theorem distinction (same : val a = val b) :
    KeptDeedExamples.change [(0,2)] = .ok ⟨none,⟨17,2,[b,x]⟩⟩ ∧
    transfer val share start [] (.present source) = .error () ∧
    transfer val share start [proof val 0 a b same] (.present source) =
      .ok ⟨none,⟨17,2,[b,x]⟩⟩ := ⟨rfl,rfl,rfl⟩

-- spec: logic.kept.deed logic.kept.loop logic.transport
structure AtSite where
  now : VersionPath.Versions
  arg : Operand
  proofs : List (Request val)

-- spec: logic.kept.deed logic.kept.loop
abbrev Row := Nat → AtSite val

variable (templates : Nat → Template)

-- spec: logic.kept.deed logic.kept.loop logic.transport
def test (x : Nat × Row val) : Except Unit Unit :=
  let i := x.2 x.1
  (transfer val (templates x.1) i.now i.proofs i.arg).map fun _ => ()

-- spec: logic.kept.deed logic.kept.loop logic.transport
def Supplied (k : Nat) (site : Row val) :=
  ∃ o, KeptDeedTransport.Valid val (templates k) (site k).now (site k).proofs (site k).arg o

-- spec: logic.kept.deed logic.kept.loop logic.transport
theorem tested (x : Nat × Row val) (u : Unit) :
    test val templates x = .ok u ↔ Supplied val templates x.1 x.2 := by
  cases u
  simp only [test,Supplied,← transferred]
  cases transfer val (templates x.1) (x.2 x.1).now (x.2 x.1).proofs (x.2 x.1).arg <;>
    simp [Except.map]

-- spec: logic.kept.deed logic.kept.loop
def gate :=
  Stage.ofDecision (test val templates) (fun x _ => Supplied val templates x.1 x.2)
    (tested val templates)

-- spec: logic.kept.deed logic.kept.loop
def stage := LoopExitBindings.stage (gate val templates)

-- spec: logic.kept.deed logic.kept.loop logic.transport
theorem checked (i : LoopExitBindings.Loop Nat (Row val)) (ks : List Nat) :
    (stage val templates).check i = .ok ks ↔
      (∀ k ∈ i.bindings, LoopExitBindings.Assigned i.edges k →
        Supplied val templates k i.entry ∧
        ∀ r ∈ i.edges, r.exit = .back → Supplied val templates k r.site) ∧
      ks = i.bindings.filter (LoopExitBindings.marked i.edges) :=
  (stage val templates).accepts i ks

-- spec: logic.kept.deed logic.kept.loop
def path (back : Operand) : LoopExitBindings.Loop Nat (Row val) :=
  ⟨fun _ => ⟨start,.present (kept 21 start),[]⟩,
    [⟨.back,fun _ => ⟨after,back,[]⟩,fun _ => true⟩],[1]⟩

-- spec: logic.kept.deed logic.kept.loop logic.version
theorem chain_loop :
    let s := stage val (fun _ => chain)
    s.check (path val (.present (kept 22 after))) = .ok [1] ∧
    s.check (path val (.present (kept 21 start))) = .error () ∧
    s.check (path val .omitted) = .error () := ⟨rfl,rfl,rfl⟩

/-- Checking the result type after a successful written transport is
idempotent. No equality hole, even from an empty context, is necessary
at that point. This is a theorem about the type, not a second move. -/
-- spec: logic.kept.deed logic.transport perm.index-eq
theorem exact_after (t : Template) (v : VersionPath.Versions)
    (qs : List (Request val)) (src : Operand) (out : Output)
    (ok : transfer val t v qs src = .ok out) (eqs : KeptDeedIndex.Solver) :
    KeptDeedIndex.Proved eqs (owned t v out.held).shape
      (expected (site t v out.held eqs) t) := by
  cases (transferred ..).mp ok
  refine ⟨rfl,[],?_,by simp⟩
  simp only [owned,expected,site,update,List.map_map,Function.comp_def]
  generalize number (book t v _) = f
  generalize t.indices.map _ = xs
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .same ih

end Reference.Validity.KeptDeedWritten
