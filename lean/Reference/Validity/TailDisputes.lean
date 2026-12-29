import Reference.Validity.TailCases

/-! Counterexamples for the unresolved part of RFC 0135. Syntactic
column agreement is necessary. Here it is insufficient to establish
that the outgoing telescope can be formed. No policy for deciding
these programs is installed in the language. -/
namespace Reference.Validity.TailDisputes
open TailEntry TailCompare TailJoin TailCases TailPipeline TailBind VersionRead

-- spec: fn.contract.tail.branches
def Closed (xs : List Entry) :=
  ∀ e ∈ xs, ∀ k, Ref.earlier k ∈ refs e.form.ty → ∃ d ∈ xs, d.key = k

-- spec: fn.contract.tail.branches
theorem closed (take : Kind → Bool) (ok : Closed xs) :
    Closed (pass take xs) ↔ ∀ e ∈ xs, take e.key.1 = true →
      ∀ k, Ref.earlier k ∈ refs e.form.ty → take k.1 = true := by
  rw [filtered]
  constructor
  · intro all e m yes k occurs
    obtain ⟨d,h,rfl⟩ := all e (List.mem_filter.mpr ⟨m,yes⟩) k occurs
    exact (List.mem_filter.mp h).2
  · intro all e m k occurs
    obtain ⟨inxs,yes⟩ := List.mem_filter.mp m
    obtain ⟨d,h,rfl⟩ := ok e inxs k occurs
    exact ⟨d,List.mem_filter.mpr ⟨h,all e inxs yes _ occurs⟩,rfl⟩

-- spec: fn.contract.tail.branches
def tokenFact : Entry :=
  ⟨(.proof,0),⟨.owned,.app (.rigid 12) (.ref (.earlier ticket.key))⟩,none⟩

-- spec: fn.contract.tail.branches
def second : Entry := {ticket with key := (.other,1), form.ty := .rigid 43}

-- spec: fn.contract.tail.branches
def plainFact : Entry := ⟨(.proof,1),⟨.owned,.rigid 18⟩,none⟩

-- spec: fn.contract.tail.branches
def left := arm 1 [ticket,tokenFact,plainFact]
-- spec: fn.contract.tail.branches
def right := arm 2 [ticket,second,tokenFact,plainFact]

-- spec: fn.contract.tail.branches
theorem dangling :
    Agree 9 left [right] .proof ∧ ¬Agree 9 left [right] .other ∧
    pass (agree 9 left [right]) (layout 9 left) = [tokenFact,plainFact] ∧
    ¬Closed [tokenFact,plainFact] := by
  refine ⟨(TailCompare.same 9 left [right] .proof).mp rfl,fun h => ?_,rfl,?_⟩
  · have bad := (TailCompare.same ..).mpr h
    cases bad
  · intro h
    obtain ⟨d,m,eq⟩ := h tokenFact List.mem_cons_self ticket.key List.mem_cons_self
    rcases List.mem_cons.mp m with rfl|m
    · cases eq
    · rcases List.mem_cons.mp m with rfl|m
      · cases eq
      · cases m

-- spec: fn.contract.tail fn.contract.tail.branches
theorem dependent_stays :
    gives {block 1 [tokenFact,plainFact] with before.hidden := [ticket.key]} =
      [plainFact] := rfl

-- spec: fn.contract.tail.branches
def byLabel (k : Option Nat) :=
  finish 9 (fun _ => k) (.named [(4,7)]) [arm 1 [ticket],arm 2 [ticket]]

-- spec: fn.contract.tail.branches
theorem labels_differ :
    byLabel (some 4) = boundAs ticket ∧ byLabel (some 5) = .error () ∧
    byLabel none = .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.TailDisputes
