import Reference.Validity.SignatureFields
import Reference.Validity.SignatureJobs

/-! Keyed declaration inputs after ordinary resolution. All local
signatures and bodies to check are listed in jobs. Prerequisites
outside this set have already been checked, e.g. imported signatures.
Refs in a body are its resolved uses before any substitution. -/
namespace Reference.Validity.SignatureProgram
open SignatureEntry SignatureCall SignatureOrder ProofInputs OpeningAudience

-- spec: logic.unfold.signature
structure Header where
  home : OpeningAccess.Home
  owner : Owner
  policy : VisibleOpening.Policy
  audience : Audience
  fields : List Field

-- spec: logic.unfold.signature
def frame (h : Header) : Frame := ⟨h.home,h.owner,h.policy,[]⟩

-- spec: logic.unfold.signature
inductive Ref where
  | call (id : Nat)
  | opening (location id : Nat)

-- spec: logic.unfold.signature
structure Program where
  jobs : List Item
  header : Nat → Header
  uses : Item → List Ref

-- spec: logic.unfold.signature
def body (logic : Bool) (k : Nat) : Item :=
  if logic then .logical k else .runtime k

-- spec: logic.unfold.signature
def reads (logic : Bool) (k : Nat) : Ref → List Link
  | .call n => [.read logic k n]
  | .opening loc n => [.read logic k n,.opens (body logic k) loc n]

-- spec: logic.unfold.signature
def links (p : Program) : Item → List Link
  | .signature k => (p.header k).fields.flatMap fun x =>
      (SignatureTree.sites x.term).map fun s => .opens (.signature k) s.location s.id
  | .logical k => .read true k k :: (p.uses (.logical k)).flatMap (reads true k)
  | .runtime k => .read false k k :: (p.uses (.runtime k)).flatMap (reads false k)

-- spec: logic.unfold.signature
def graph (p : Program) := p.jobs.flatMap (links p)

-- spec: logic.unfold.signature
theorem signature_link (p : Program) (k : Nat) (x : Field) (s : Site)
    (localJob : .signature k ∈ p.jobs) (field : x ∈ (p.header k).fields)
    (written : s ∈ SignatureTree.sites x.term) :
    .opens (.signature k) s.location s.id ∈ graph p :=
  List.mem_flatMap.mpr ⟨_,localJob,List.mem_flatMap.mpr
    ⟨_,field,List.mem_map.mpr ⟨_,written,rfl⟩⟩⟩

-- spec: logic.unfold.signature
theorem body_link (p : Program) (logic : Bool) (k : Nat) (u : Ref)
    (localJob : body logic k ∈ p.jobs) (used : u ∈ p.uses (body logic k))
    (e : Link) (dep : e ∈ reads logic k u) : e ∈ graph p := by
  refine List.mem_flatMap.mpr ⟨_,localJob,?_⟩
  cases logic <;> exact .tail _ (List.mem_flatMap.mpr ⟨_,used,dep⟩)

-- spec: logic.unfold.signature
theorem ordered (p : Program) (r : Item → Nat) (ok : Order (graph p) r) (k : Nat) :
    (.signature k ∈ p.jobs → ∀ x ∈ (p.header k).fields,
      ∀ s ∈ SignatureTree.sites x.term, r (.logical s.id) < r (.signature k)) ∧
    (∀ log, body log k ∈ p.jobs → r (.signature k) < r (body log k) ∧
      (∀ j, .call j ∈ p.uses (body log k) → r (.signature j) < r (body log k)) ∧
      (∀ loc j, .opening loc j ∈ p.uses (body log k) →
        r (.signature j) < r (body log k) ∧ r (.logical j) < r (body log k))) := by
  constructor
  · exact fun mem x field s site => ok _ (signature_link p k x s mem field site)
  · intro log mem
    have read (j : Nat) (h : Link.read log k j ∈ graph p) :
        r (.signature j) < r (body log k) := by cases log <;> exact ok _ h
    refine ⟨read _ (List.mem_flatMap.mpr ⟨_,mem,by cases log <;> exact .head _⟩),?_,?_⟩
    · intro j use
      exact read j (body_link p log k _ mem use _ (.head _))
    · intro loc j use
      exact ⟨read j (body_link p log k _ mem use _ (.head _)),
        ok _ (body_link p log k _ mem use _ (.tail _ (.head _)))⟩

-- spec: logic.unfold.signature
def plan (p : Program) : Except Link Program := (SignatureCycles.inspect (graph p)).map fun _ => p

-- spec: logic.unfold.signature
theorem accepted (p q : Program) : plan p = .ok q ↔ (∃ r, Order (graph p) r) ∧ p = q := by
  unfold plan
  rw [← SignatureCycles.clear,SignatureCycles.inspect]
  cases (graph p).find? (SignatureCycles.closes (graph p)) <;> simp [Except.map]

-- spec: logic.unfold.signature
theorem rejected (p : Program) (e : Link) :
    plan p = .error e ↔ SignatureCycles.First (graph p) e := by
  unfold plan
  rw [← SignatureCycles.rejected]
  cases SignatureCycles.inspect (graph p) <;> simp [Except.map]

-- spec: logic.unfold.signature
def stage : Stage Program Program Link :=
  ⟨fun p q => (∃ r, Order (graph p) r) ∧ p = q,fun p => SignatureCycles.First (graph p),
    plan,accepted,rejected⟩

-- spec: logic.unfold.signature
theorem context (h : Header) :
    (frame h).earlier = [] ∧ (frame h).owner = h.owner ∧
    (frame h).home = h.home ∧ (frame h).policy = h.policy := ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.SignatureProgram
