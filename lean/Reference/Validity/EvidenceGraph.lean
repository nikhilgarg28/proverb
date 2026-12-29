import Reference.Validity.EvidenceOrder
import Reference.Validity.SignatureCycles
import Reference.Validity.NameGraph

/-! The ordering test and the earlier phase-specific projections
must agree at their shared boundaries. Edges in a combined graph
have already been resolved to the same identity space. -/
namespace Reference.Validity.EvidenceGraph
open EvidenceOrder ProofInputs ProofRecheck
open StrategyCycle (Edge)
open SignatureOrder (project Link)

-- spec: logic.unfold.checked logic.unfold.signature
theorem signature_path (ds : List Link) (a b : Item) :
    Path (ds.map project) (code a) (code b) ↔ SignatureOrder.Path ds a b :=
  (reached ..).symm.trans (SignatureOrder.reached ds a b)

-- spec: logic.unfold.checked logic.unfold.signature
theorem signature_cycle (ds : List Link) :
    Cycle (ds.map project) ↔ ∃ site, SignatureOrder.Closing ds site := by
  constructor
  · rintro ⟨e,mem,need,back⟩
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp mem
    cases u with
    | read logic _ _ => cases logic <;> exact False.elim (need rfl)
    | opens a site k => exact ⟨site,a,k,h,(signature_path ..).mp back⟩
  · rintro ⟨site,a,k,h,back⟩
    exact ⟨_,List.mem_map_of_mem h,(by intro eq; cases eq),(signature_path ..).mpr back⟩

-- spec: logic.unfold.checked logic.unfold.signature
theorem signature (ds : List Link) :
    SignatureCycles.inspect ds = .ok ds ↔ ∃ r, Order (ds.map project) r := by
  rw [SignatureCycles.accepted,and_iff_left rfl,SignatureOrder.feasible,feasible,signature_cycle]
  exact not_exists.symm

-- spec: logic.unfold.checked logic.unfold.dependencies
theorem uses (book : Book) (a : Item) (k : Nat) (body : Direct book a (.logical k))
    (r : Nat → Nat) (ok : Order (graph book) r) :
    r (code (.logical k)) < r (code a) ∧ ¬ Depends book (.logical k) a := by
  have mem := (generated book (edge a (.logical k))).mpr ⟨a,_,body,rfl⟩
  have decrease : r (code (.logical k)) < r (code a) :=
    (ok _ mem).2 (by intro eq; cases eq)
  exact ⟨decrease,fun back =>
    Nat.not_lt_of_ge (earlier _ _ ok _ _ ((path ..).mpr back)) decrease⟩

-- spec: logic.unfold.checked logic.strategy.names
theorem strategy (ds : NameGraph.Declarations) (r : Nat → Nat)
    (ok : Order (NameGraph.graph ds) r) :
    StrategyCycle.cyclic (NameGraph.graph ds) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨e,mem,kind,back⟩ := (StrategyCycle.detected ..).mp yes
  have strictEdge : e.kind ≠ .call := by rcases kind with h|h <;> rw [h] <;> simp
  exact impossible _ ⟨e,mem,strictEdge,back⟩ ⟨r,ok⟩

-- spec: logic.unfold.checked core.check.generic-logic
theorem through_helper (ds : List Edge) (a b c : Nat)
    (useProof : ⟨a,b,.opening⟩ ∈ ds) (via : Path ds b c) (back : Path ds c a) :
    circular ds = true := by
  apply (detected ..).mpr
  refine ⟨_,useProof,(by intro eq; cases eq),?_⟩
  change Path ds b a
  clear useProof
  induction via with
  | same => exact back
  | step e mem _ ih => exact .step e mem (ih back)

-- spec: logic.unfold.checked core.check.generic-logic
theorem calls (ds : List Edge) (ordinary : ∀ e ∈ ds, e.kind = .call) :
    circular ds = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨e,h,need,_⟩ := (detected ..).mp yes
  exact need (ordinary e h)

end Reference.Validity.EvidenceGraph
