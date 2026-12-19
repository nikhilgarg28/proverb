import Model
namespace Weak

variable {es : Trace} {a b c d : Event} {base : Edges}

theorem arrow {f : Event → Event → Bool} (ha : a ∈ es) (hb' : b ∈ es)
    (ok : f a b) : (a,b) ∈ arrows es f := by
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb',rfl⟩⟩,ok⟩

theorem extend {n : Nat} (ha : a ∈ es) (hb' : b ∈ es) (hc : c ∈ es)
    (left : (a,b) ∈ reach es base n) (right : (b,c) ∈ base) :
    (a,c) ∈ reach es base (n+1) := by
  rw [reach, List.mem_append]
  by_cases h : (a,c) ∈ reach es base n
  · exact Or.inl h
  right
  apply arrow ha hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
  exact ⟨by simpa using h, b,hb',List.contains_iff_mem.mpr left,List.contains_iff_mem.mpr right⟩

theorem keep {m n : Nat} (le : m ≤ n) (h : (a,b) ∈ reach es base m) :
    (a,b) ∈ reach es base n := by
  induction le with
  | refl => exact h
  | step _ ih => rw [reach, List.mem_append]; exact Or.inl ih

theorem rankBound (ok : consistent es) (edge : (a,b) ∈ hb es) (same : a.loc = b.loc) :
    a.rank ≤ b.before := by
  simp only [consistent, Bool.and_eq_true] at ok
  have coh := ok.2
  have h := List.all_eq_true.mp (show coherent es from coh) (a,b) edge
  simpa [same] using h

theorem programEdge (ha : a ∈ es) (hb' : b ∈ es) (p : po a b) :
    (a,b) ∈ hbBase es :=
  by unfold hbBase; apply arrow ha hb'; simp [p]

theorem sameLocation (ok : consistent es) (ha : a ∈ es) (hb' : b ∈ es)
    (p : po a b) (same : a.loc = b.loc) : a.rank ≤ b.before :=
  rankBound ok (keep (Nat.zero_le es.length) (programEdge ha hb' p)) same

-- An acquire consuming a release directly always synchronizes, even for
-- arbitrary intervening operations on other locations.
theorem direct (rel : a.op.release) (acq : b.op.acquire) (reads : rf a b) :
    sync es a b := by
  simp only [rf, Bool.and_eq_true, beq_iff_eq] at reads
  have eq := reads.2
  have loc := reads.1.2
  simp [sync, rel, acq, loc, eq]
  intros
  omega

-- A write sequenced before the publication is a lower bound on the value
-- version seen after acquisition. Also applies across a release sequence.
theorem handoff (ha : a ∈ es) (hb' : b ∈ es)
    (hc : c ∈ es) (hd : d ∈ es) (left : po a b) (mid : sync es b c)
    (right : po c d) : (a,d) ∈ hb es := by
  have n : 2 ≤ es.length := by
    match es with
    | [] => simp at ha
    | [_] => simp at ha hb'; simp [po,ha,hb'] at left
    | _::_::_ => simp
  have ab : (a,b) ∈ reach es (hbBase es) 0 := programEdge ha hb' left
  have bc : (b,c) ∈ hbBase es := by unfold hbBase; apply arrow hb' hc; simp [mid]
  have ac := extend ha hb' hc ab bc
  exact keep n (extend ha hc hd ac (programEdge hc hd right))

theorem publication (ok : consistent es) (ha : a ∈ es) (hb' : b ∈ es)
    (hc : c ∈ es) (hd : d ∈ es) (left : po a b) (mid : sync es b c)
    (right : po c d) (same : a.loc = d.loc) : a.rank ≤ d.before :=
  rankBound ok (handoff ha hb' hc hd left mid right) same

-- A single release/acquire handoff rules out reading initialization for the
-- payload when it was written at a positive rank.
theorem noStale (ok : consistent es) (ha : a ∈ es) (hb' : b ∈ es)
    (hc : c ∈ es) (hd : d ∈ es) (left : po a b) (rel : b.op.release)
    (acq : c.op.acquire) (source : rf b c) (right : po c d)
    (same : a.loc = d.loc) (written : 0 < a.rank) : d.before ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le written
    (publication ok ha hb' hc hd left (direct rel acq source) right same))

-- Projection of Handoff.c on the branch that observed the flag. Use the
-- outer two events only as program-order markers for the plain accesses.
-- No atomic value rule is used to decide whether those accesses race.
def orderedPayload (rel acq : Bool) : Bool :=
  let a : Event := ⟨0,0,.store 0 42 false,1⟩
  let b : Event := ⟨0,1,.store 1 1 rel,1⟩
  let c : Event := ⟨1,0,.load 1 acq,1⟩
  let d : Event := ⟨1,1,.load 0 false,1⟩
  (hb [a,b,c,d]).contains (a,d)

theorem payloadIff (r a : Bool) : orderedPayload r a = (r && a) := by
  cases r <;> cases a <;> decide

#print axioms payloadIff
#print axioms noStale
#print axioms sameLocation
end Weak
