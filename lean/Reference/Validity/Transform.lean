import Reference.Validity.Stage

/-! A site fires only when its inputs are available. The scheduler chooses a
site. A blocked attempt contributes no edge to a derivation. -/
namespace Reference.Validity
universe u v w

inductive Change (S : Type u) (E : Type v) where
  | blocked
  | advance (state : S)
  | reject (code : E)
  deriving DecidableEq

namespace Change

-- plumbing: lift progress through a surrounding program context
def map (f : A → B) : Change A E → Change B E
  | .blocked => .blocked
  | .advance a => .advance (f a)
  | .reject e => .reject e

-- plumbing: turn an attempted application into a transition; blocked has no successor
def next : Change S E → Option (Except E S)
  | .blocked => none
  | .advance s => some (.ok s)
  | .reject e => some (.error e)

end Change

-- plumbing: a scheduled edge names an enabled site and retains its actual diagnostic
def Fires (apply : Site → S → Change S E) : Except E S → Except E S → Prop
  | .ok s, t => ∃ site, (apply site s).next = some t
  | .error _, _ => False

inductive Slot (A : Type u) where
  | pending
  | filled (value : A)
  deriving DecidableEq

/-- A site specialized to its input and premises. The postcondition can
describe the entire outcome. No diagnostic is synthesized from a failed
premise. For a mathematical law the result is its proof in PLift. -/
structure RuleTask (A : Type u) (E : Type v) where
  run : Unit → Except E A
  post : Except E A → Prop
  certified : post (run ())

namespace RuleTask

-- plumbing: a covered decision runs once its premises have been supplied
def apply (ready : Option (RuleTask A E)) : Slot A → Change (Slot A) E
  | .filled _ => .blocked
  | .pending =>
    match ready with
    | none => .blocked
    | some rule => match rule.run () with
      | .ok value => .advance (.filled value)
      | .error code => .reject code

theorem advance_iff (r : RuleTask A E) :
    apply (some r) .pending = .advance (.filled a) ↔ r.run () = .ok a := by
  cases h : r.run () <;> simp [apply, h]

theorem reject_iff (r : RuleTask A E) :
    apply (some r) .pending = .reject code ↔ r.run () = .error code := by
  cases h : r.run () <;> simp [apply, h]

theorem advance_sound (r : RuleTask A E) (h : apply (some r) .pending = .advance (.filled a)) :
    r.post (.ok a) := (advance_iff r).mp h ▸ r.certified

theorem reject_sound (r : RuleTask A E) (h : apply (some r) .pending = .reject code) :
    r.post (.error code) := (reject_iff r).mp h ▸ r.certified

-- plumbing: retain the computed value and its independently proved postcondition
def observe (read : Unit → A) (property : A → Prop) (h : property (read ())) : RuleTask A Empty where
  run _ := .ok (read ())
  post := fun | .ok a => property a | .error e => nomatch e
  certified := h

-- plumbing: execute a checker operation with a proved exact outcome
def exactResult (read : Unit → Except E A) (expected : Except E A) (h : read () = expected) : RuleTask A E where
  run := read
  post result := result = expected
  certified := h

/-- An exhaustive success characterization can justify rejection even when
the rule leaves the diagnostic code unspecified. The output domain must
quantify over every result of the native checker. -/
-- plumbing: convert an exhaustive success iff into a verdict without inventing a diagnostic code
def ofAcceptance (read : Unit → Except E A) (valid : A → Prop)
    (agree : ∀ a, read () = .ok a ↔ valid a) : RuleTask A Unit where
  run _ := (read ()).mapError fun _ => ()
  post := fun | .ok a => valid a | .error _ => ¬ ∃ a, valid a
  certified := by
    cases h : read () with
    | ok a => exact (agree a).mp h
    | error e =>
      rintro ⟨a,ok⟩
      cases h.symm.trans ((agree a).mpr ok)

-- plumbing: discharge a logical obligation with its actual typed proof
def evidence {claim : Prop} (proof : claim) : RuleTask (PLift claim) Empty :=
  observe (fun _ => ⟨proof⟩) (fun _ => claim) proof

end RuleTask

-- plumbing: retain the two independent judgments and native diagnostic of a stage
def Stage.task (p : Stage I O E) (i : I) : RuleTask O E where
  run _ := p.check i
  post := fun | .ok o => p.valid i o | .error e => p.rejects i e
  certified := by
    cases h : p.check i with
    | ok o => exact (p.accepts i o).mp h
    | error e => exact (p.errors i e).mp h

theorem Stage.advance_iff (p : Stage I O E) :
    RuleTask.apply (some (p.task i)) .pending = .advance (.filled o) ↔ p.valid i o :=
  (RuleTask.advance_iff _).trans (p.accepts i o)

theorem Stage.reject_iff (p : Stage I O E) :
    RuleTask.apply (some (p.task i)) .pending = .reject e ↔ p.rejects i e :=
  (RuleTask.reject_iff _).trans (p.errors i e)

/-- The reachable slot at a certified site has one pending step. This is
also the atomic boundary view of a stage with an internal scheduler. -/
-- plumbing: normalize a supplied site, retaining its full successful result
def RuleTask.normalization (r : RuleTask A E) : Normalization
    (Fires (fun (_ : Unit) => RuleTask.apply (some r)))
    (fun s o => match s with
      | .ok (.filled a) => o = some a
      | .error _ => o = none
      | .ok .pending => False) where
  meaning := fun
    | .ok .pending => (r.run ()).toOption
    | .ok (.filled a) => some a
    | .error _ => none
  smaller t s := (match t with | .ok .pending => 1 | _ => 0 : Nat) <
                  (match s with | .ok .pending => 1 | _ => 0 : Nat)
  wellFounded := (measure (fun s : Except E (Slot A) => match s with | .ok .pending => 1 | _ => 0)).wf
  preserves := by
    rintro (e | (_ | a)) t h
    · exact False.elim h
    all_goals obtain ⟨_, eq⟩ := h
    · cases v : r.run () <;> simp [RuleTask.apply, Change.next, v] at eq <;> subst t <;> rfl
    · cases eq
  decreases := by
    rintro (e | (_ | a)) t h
    · exact False.elim h
    all_goals obtain ⟨_, eq⟩ := h
    · cases v : r.run () <;> simp [RuleTask.apply, Change.next, v] at eq <;> subst t <;> exact Nat.zero_lt_one
    · cases eq
  reads := by rintro (e | (_ | a)) o h <;> simp_all
  stops := by
    rintro (e | (_ | a)) o done t step
    · exact step
    · exact done
    · obtain ⟨_, h⟩ := step; cases h
  progress := by
    rintro (e | (_ | a))
    · exact .inl ⟨none, rfl⟩
    · right
      cases h : r.run () with
      | error e => exact ⟨.error e, (), by simp [RuleTask.apply, h, Change.next]⟩
      | ok a => exact ⟨.ok (.filled a), (), by simp [RuleTask.apply, h, Change.next]⟩
    · exact .inl ⟨some a, rfl⟩

-- plumbing: transfer the existing all-schedules proof along exact edge correspondence
def Normalization.relabel {r q : S → S → Prop} {final : S → O → Prop}
    (p : Normalization r final) (edges : ∀ s t, q s t ↔ r s t) : Normalization q final where
  meaning := p.meaning
  smaller := p.smaller
  wellFounded := p.wellFounded
  preserves h := p.preserves ((edges ..).mp h)
  decreases h := p.decreases ((edges ..).mp h)
  reads := p.reads
  stops done t h := p.stops done t ((edges ..).mp h)
  progress s := (p.progress s).imp_right (fun ⟨t, h⟩ => ⟨t, (edges ..).mpr h⟩)

/-- Obligations for rules on a shared state. Every enabled rule must justify
its own changes, including preservation of any later diagnostic witness.
Progress and the finished-program representation belong to the whole stage. -/
structure ScheduledRules (Site S O E : Type) where
  apply : Site → S → Change S E
  finish : S → Option O
  meaning : S → Option O
  fault : S → E → Prop
  rank : S → Nat
  advance : ∀ {site s t}, apply site s = .advance t →
    meaning s = meaning t ∧ rank t < rank s ∧ ∀ e, fault t e → fault s e
  reject : ∀ {site s e}, apply site s = .reject e → meaning s = none ∧ fault s e
  finished : ∀ {s o}, finish s = some o → meaning s = some o ∧ ∀ site, apply site s = .blocked
  progress : ∀ s, finish s = none → ∃ site, apply site s ≠ .blocked

namespace ScheduledRules
variable (p : ScheduledRules Site S O E)

-- plumbing: observe the complete program or semantic rejection
def Final : Except E S → Option O → Prop
  | .ok s, verdict => ∃ o, p.finish s = some o ∧ verdict = some o
  | .error _, verdict => verdict = none

-- plumbing: a rejection removes all remaining work
private def weight : Except E S → Nat
  | .ok s => p.rank s + 1
  | .error _ => 0

-- plumbing: combine all registered sites, independent of scheduling order
def normalization : Normalization (Fires p.apply) p.Final where
  meaning := fun | .ok s => p.meaning s | .error _ => none
  smaller t s := p.weight t < p.weight s
  wellFounded := (measure p.weight).wf
  preserves := by
    rintro (e | s) t h
    · exact False.elim h
    obtain ⟨i,h⟩ := h
    cases eq : p.apply i s <;> rw [eq] at h <;> cases h
    · exact (p.advance eq).1
    · exact (p.reject eq).1
  decreases := by
    rintro (e | s) t h
    · exact False.elim h
    obtain ⟨i,h⟩ := h
    cases eq : p.apply i s <;> rw [eq] at h <;> cases h
    · exact Nat.succ_lt_succ (p.advance eq).2.1
    · exact Nat.zero_lt_succ _
  reads := by
    rintro (e | s) o h
    · exact h.symm
    · obtain ⟨_,done,rfl⟩ := h; exact (p.finished done).1
  stops := by
    rintro (e | s) o h t step
    · exact step
    · obtain ⟨_,done,_⟩ := h
      obtain ⟨i,edge⟩ := step
      rw [(p.finished done).2 i] at edge
      cases edge
  progress := by
    rintro (e | s)
    · exact .inl ⟨none,rfl⟩
    · cases h : p.finish s with
      | some o => exact .inl ⟨some o, o, h, rfl⟩
      | none =>
        obtain ⟨i,ready⟩ := p.progress s h
        cases eq : p.apply i s with
        | blocked => exact False.elim (ready eq)
        | advance t => exact .inr ⟨.ok t,i,by simp [eq, Change.next]⟩
        | reject e => exact .inr ⟨.error e,i,by simp [eq, Change.next]⟩

-- plumbing: keep terminal diagnostics distinct for justification on the original input
private def permitted : Except E S → E → Prop
  | .ok s, e => p.fault s e
  | .error actual, e => actual = e

private theorem trace (path : Steps (Fires p.apply) a b) (h : p.permitted b e) : p.permitted a e := by
  induction path with
  | refl => exact h
  | @next a b _ edge _ ih =>
    have later := ih h
    cases a with
    | error _ => exact False.elim edge
    | ok s =>
      obtain ⟨i,edge⟩ := edge
      cases eq : p.apply i s <;> rw [eq] at edge <;> cases edge
      · exact (p.advance eq).2.2 _ later
      · cases later; exact (p.reject eq).2

theorem reported (path : Steps (Fires p.apply) (.ok s) (.error e)) : p.fault s e :=
  p.trace path rfl

end ScheduledRules

inductive Phase (I M O : Type) where
  | first (input : I)
  | second (middle : M)
  | done (output : O)

inductive PhaseSite where
  | first | second

-- plumbing: scheduling a dependent stage before its input exists is blocked
def handoff (p : Stage I M E) (q : Stage M O F) :
    PhaseSite → Phase I M O → Change (Phase I M O) (Sum E F)
  | .first, .first i => match p.check i with
    | .ok m => .advance (.second m)
    | .error e => .reject (.inl e)
  | .second, .second m => match q.check m with
    | .ok o => .advance (.done o)
    | .error f => .reject (.inr f)
  | _, _ => .blocked

/-- A valid intermediate is the actual value consumed at the second site. -/
theorem handoff_accepts (p : Stage I M E) (q : Stage M O F) :
    (∃ m, handoff p q .first (.first i) = .advance (.second m) ∧
          handoff p q .second (.second m) = .advance (.done o)) ↔
      (p.thenDo q).valid i o := by
  change _ ↔ ∃ m, p.valid i m ∧ q.valid m o
  simp only [← p.accepts, ← q.accepts]
  cases hp : p.check i with
  | error e => simp [handoff, hp]
  | ok m => simp [handoff, hp]; cases q.check m <;> simp

theorem handoff_rejects (p : Stage I M E) (q : Stage M O F) :
    (handoff p q .first (.first i) = .reject e ∨
      ∃ m, handoff p q .first (.first i) = .advance (.second m) ∧
        handoff p q .second (.second m) = .reject e) ↔ (p.thenDo q).rejects i e := by
  cases e <;> simp only [Stage.thenDo, ← p.errors, ← q.errors, ← p.accepts]
  all_goals cases hp : p.check i with
    | error _ => simp [handoff, hp]
    | ok m => simp [handoff, hp]; cases q.check m <;> simp

end Reference.Validity
