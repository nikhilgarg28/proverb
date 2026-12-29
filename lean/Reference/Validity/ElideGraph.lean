import Reference.Validity.ElideBody
import Reference.Validity.EvidenceOrder

/-! All erased calls impose strict rank constraints, including calls inside unchosen alternatives. The environment supplies the trusted allowlist and which resolved implementations belong to a marked trait member. Resolved identities are unique upstream. -/
namespace Reference.Validity.ElideGraph
open ElideBody StrategyCycle

-- spec: fn.erase
structure Policy where
  listed : Nat → Bool
  required : Nat → Bool

-- spec: fn.erase
def edges (ds : Program) : List Edge :=
  ds.flatMap fun d => (targets d).map fun n => ⟨d.name,n,.run⟩

-- spec: fn.erase
theorem edge (ds : Program) (e : Edge) :
    e ∈ edges ds ↔ ∃ d ∈ ds, ∃ n, Calls d n ∧ e = ⟨d.name,n,.run⟩ := by
  simp [edges,List.mem_flatMap,List.mem_map,targets_iff,eq_comm]

-- spec: fn.erase
def Decreases (ds : Program) (r : Nat → Nat) :=
  ∀ d ∈ ds, ∀ n, Calls d n → r n < r d.name

-- spec: fn.erase
theorem ranks (ds : Program) (r : Nat → Nat) :
    EvidenceOrder.Order (edges ds) r ↔ Decreases ds r := by
  constructor
  · intro ok d m n call
    exact (ok _ ((edge ..).mpr ⟨d,m,n,call,rfl⟩)).2 (by intro h; cases h)
  · intro ok e h
    obtain ⟨d,m,n,c,rfl⟩ := (edge ds e).mp h
    exact ⟨Nat.le_of_lt (ok d m n c),fun _ => ok d m n c⟩

-- spec: fn.erase
theorem acyclic (ds : Program) :
    EvidenceOrder.circular (edges ds) = false ↔ ∃ r, Decreases ds r := by
  simp only [← ranks,EvidenceOrder.feasible,← EvidenceOrder.detected,Bool.not_eq_true]

variable (p : Policy)

-- spec: fn.erase
def Local (ds : Program) :=
  ∀ d ∈ ds, (p.required d.name = true → d.marked = true) ∧ Approved p.listed ds d

-- spec: fn.erase
def Valid (ds out : Program) :=
  out = ds ∧ Local p ds ∧ ∃ r, Decreases ds r

-- spec: fn.erase
def check (ds : Program) : Except Unit Program :=
  if ds.all (fun d => (!p.required d.name || d.marked) && approve p.listed ds d) then
    if EvidenceOrder.circular (edges ds) then .error () else .ok ds
  else .error ()

-- spec: fn.erase
theorem checked (ds out : Program) : check p ds = .ok out ↔ Valid p ds out := by
  have guard (d : Decl) :
      (!p.required d.name || d.marked) = true ↔ (p.required d.name = true → d.marked = true) := by
    cases p.required d.name <;> simp
  rw [check,guard_success,exclude_success,Except.ok.injEq]
  simp only [List.all_eq_true,Bool.and_eq_true,guard,approved,Bool.not_eq_true,acyclic,
    Valid,Local,eq_comm (a := ds) (b := out)]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

-- spec: fn.erase
def stage := Stage.ofDecision (check p) (Valid p) (checked p)

-- spec: fn.erase
theorem accepts (ds out : Program) :
    (stage p).check ds = .ok out ↔ Valid p ds out := (stage p).accepts ..

-- spec: fn.erase
theorem rejects (ds : Program) :
    (stage p).check ds = .error () ↔ ¬ Local p ds ∨ EvidenceOrder.Cycle (edges ds) := by
  cases h : EvidenceOrder.circular (edges ds) with
  | true =>
    have cycle := (EvidenceOrder.detected ..).mp h
    refine iff_of_true ?_ (.inr cycle)
    rw [Stage.errors]
    rintro ⟨out,_,_,r⟩
    exact Bool.noConfusion (h.symm.trans ((acyclic ds).mpr r))
  | false =>
    have no : ¬ EvidenceOrder.Cycle (edges ds) := by rw [← EvidenceOrder.detected,h]; decide
    rw [Stage.errors,or_iff_left no]
    exact ⟨fun bad good => bad ⟨ds,rfl,good,(acyclic ds).mp h⟩,
      fun bad ⟨_,_,good,_⟩ => bad good⟩

-- spec: fn.erase
theorem recursive (ds : Program) (m : d ∈ ds) (c : Calls d d.name) :
    (stage p).check ds = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,_,r,ok⟩
  exact Nat.lt_irrefl _ (ok d m _ c)

-- spec: fn.erase
theorem implementation (ok : Valid p ds out) (mem : d ∈ ds)
    (req : p.required d.name = true) :
    d.marked = true ∧ ElideSlots.Invisible d.signature :=
  let h := ok.2.1 d mem
  ⟨h.1 req,(h.2 (h.1 req)).1⟩

-- spec: fn.erase
theorem forbidden (m : d ∈ ds) (mark : d.marked = true) (b : d.body = .code xs)
    (mem : a ∈ xs) (bad : ¬ Quiet ds a) : (stage p).check ds = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,good,_⟩
  have h := ((good d m).2 mark).2
  rw [b] at h
  exact bad (h a mem)

end Reference.Validity.ElideGraph
