import Proverb.CoreSpec.WriteProjection

/-! Check what the existing Core release path actually provides to a
projected place. In particular a list of initialized yielded components
is not sufficient evidence for a reconstructed dependent record. -/
namespace Proverb.CoreSpec.Kernel.Protection

variable {M L : Type}

private abbrev Component (M L : Type) := String × CTy M L × Content M L

private theorem ready_components (fs : List (Component M L)) (ob : Bool) (ts : List M)
    (h : yieldedWhole (.opened fs ob) = .ok ts) :
    Forall₂ (fun (e : Component M L) t => e.2.2 = .whole t) fs ts := by
  induction fs generalizing ts with
  | nil =>
    change Except.ok [] = (Except.ok ts : Chk _) at h
    cases h
    exact .nil
  | cons e fs ih =>
    simp only [yieldedWhole, List.mapM_cons] at h
    cases eq : e.2.2 with
    | moved | opened | anyOpen => rw [eq] at h; cases h
    | whole t =>
      rw [eq] at h
      cases g : yieldedWhole (.opened fs ob) with
      | error err =>
        simp only [yieldedWhole] at g
        rw [g] at h
        cases h
      | ok xs =>
        have rest := ih xs g
        simp only [yieldedWhole] at g
        rw [g] at h
        cases h
        exact .cons eq rest

theorem yielded_checked {c : Content M L} {ts : List M} (h : yieldedWhole c = .ok ts) :
    YieldedWhole c ts := by
  cases c with
  | whole t => cases h; exact .one
  | opened fs ob => exact .many (ready_components fs ob ts h)
  | moved | anyOpen => cases h

theorem no_hole {fs : List (Component M L)} {ob : Bool} {ts : List M}
    (h : yieldedWhole (.opened fs ob) = .ok ts) :
    ∀ e ∈ fs, ∃ t, e.2.2 = .whole t := by
  have all := ready_components fs ob ts h
  clear h
  induction all with
  | nil => simp
  | cons eq _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with same | rest
    · subst e
      exact ⟨_,eq⟩
    · exact ih e rest

/-- The executable rule distinguishes a single place from a tuple
of separate yields using the mode installed by yieldedLocal. -/
theorem accessor_checked {l : Local M L} {ts : List M}
    (ok : accessorValues l = .ok ts) : AccessorValues l ts := by
  obtain ⟨ty,mode,c⟩ := l
  cases mode with
  | yielded => exact yielded_checked ok
  | owned | lent =>
    cases c <;> cases ok
    exact ⟨_,rfl,rfl⟩

/-- The executable check for outstanding holds cannot be bypassed by
using an accessor or a shared projection. -/
theorem no_live_child [DecidableEq M] {K : Logic M L} {D : Decls M L} {O : Oracle M L}
    {before after : State M L} {name : String} {binds : List String} {g g' : Gen M L}
    (release : releases K D O before name binds g = .ok (after, g')) :
    ∀ e ∈ before.held, e.1.root ≠ .loc name := by
  by_cases ok : before.held.all (fun e => e.1.root != .loc name) = true
  · simpa [List.all_eq_true] using ok
  have refused := Bool.eq_false_iff.mpr ok
  unfold releases at release
  cases found : before.holds.find? (·.name == name) with
  | none => simp only [found] at release; cases release
  | some h =>
    cases entered : (!h.entered || h.exited) <;>
      simp only [found, entered, refused, need] at release <;> cases release

/-- The checker of the representation operation must require a
reassembled record at its precise snapshot type. This is a condition
on a single record. Tuple yields have their own release rule. -/
def reassembled (K : Logic M L) (scope : List (String × L)) (ty : CTy M L)
    (c : Content M L) (value : M) : Prop :=
  c = .whole value ∧ K.hasType scope value (K.snap ty)

/-- Use the whole-value typing invariant at the local's own type.
A proof about the last field alone cannot discharge this premise. -/
theorem restore_single {K : Logic M L} {scope : List (String × L)} {l : Local M L}
    {ts : List M} {exclusive : Bool} (single : l.access = .lent exclusive)
    (typed : ∀ t, l.content = .whole t → K.hasType scope t (K.snap l.ty))
    (ok : accessorValues l = .ok ts) :
    ∃ t, reassembled K scope l.ty l.content t ∧ ts = [t] := by
  have h := accessor_checked ok
  simp only [AccessorValues, single] at h
  obtain ⟨t,whole,eq⟩ := h
  exact ⟨t,⟨whole,typed t whole⟩,eq⟩

/-- Recover the actual term threaded into final contracts by a successful
single-place release. In particular this term is the entire restored
value, after all children have been closed. -/
theorem released_snapshot [DecidableEq M]
    {K : Logic M L} {D : Decls M L} {O : Oracle M L}
    {before after : State M L} {name : String} {binds : List String}
    {h : Hold M L} {l : Local M L} {σ : Inst M L} {g g' : Gen M L}
    {finals : List (String × L)} {ws : List (RPlace M × M)} {result : String}
    (held : before.holds.find? (·.name == name) = some h)
    (accessor : h.kind = .accessor σ finals ws result)
    (look : before.lookup name = some l) (single : l.access = .lent true)
    (typed : ∀ t, l.content = .whole t → K.hasType before.logic t (K.snap l.ty))
    (release : releases K D O before name binds g = .ok (after, g')) :
    (∀ e ∈ before.held, e.1.root ≠ .loc name) ∧
    ∃ t s ι, reassembled K before.logic l.ty l.content t ∧
      writesAll K D O (before.dropHold name) ws g = .ok (s, g') ∧
      gives K s (σ.bind (finalName result) (resultTerm K l.ty [t])) binds finals =
        .ok (after, ι) := by
  have free := no_live_child release
  refine ⟨free, ?_⟩
  have children : (before.held.all fun e => e.1.root != .loc name) = true := by
    simpa [List.all_eq_true] using free
  unfold releases at release
  rw [held] at release
  cases entered : (!h.entered || h.exited) with
  | false =>
    simp only [entered, need] at release
    cases release
  | true =>
    simp only [entered, children, need, look, accessor, ite_true] at release
    cases values : accessorValues l with
    | error => rw [values] at release; cases release
    | ok ts =>
      obtain ⟨t,ready,rfl⟩ := restore_single single typed values
      rw [values] at release
      cases stored : writesAll K D O (before.dropHold name) ws g with
      | error =>
        simp [bind, StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
          Except.bind, pure, Except.pure, stored] at release
      | ok r =>
        obtain ⟨s, g''⟩ := r
        cases provided :
            gives K s (σ.bind (finalName result) (resultTerm K l.ty [t])) binds finals with
        | error =>
          simp [bind, StateT.bind, StateT.pure, StateT.lift, liftM, monadLift,
            MonadLift.monadLift, Except.bind, pure, Except.pure, stored, provided] at release
        | ok pair =>
          obtain ⟨actual, ι⟩ := pair
          simp [bind, StateT.bind, StateT.pure, StateT.lift, liftM, monadLift,
            MonadLift.monadLift, Except.bind, pure, Except.pure, stored, provided] at release
          obtain ⟨rfl, rfl⟩ := release
          exact ⟨t,s,ι,ready,rfl,provided⟩

theorem one_result {K : Logic M L} {scope : List (String × L)} {ty : CTy M L}
    {c : Content M L} {v : M} (ok : reassembled K scope ty c v) :
    yieldedWhole c = .ok [v] ∧ K.hasType scope v (K.snap ty) := by
  rw [ok.1]
  exact ⟨rfl, ok.2⟩

/-- An opened list can have all its fields initialized while still
carrying a parent obligation. The existing multi-result accessor
condition therefore cannot be the only check for a record lens. -/
theorem parent_control (name : String) (ty : CTy M L) (t : M)
    (K : Logic M L) (scope : List (String × L)) (parent : CTy M L) :
    yieldedWhole (.opened [(name, ty, .whole t)] true) = .ok [t] ∧
    ∀ v, ¬reassembled K scope parent (.opened [(name, ty, .whole t)] true) v := by
  refine ⟨rfl, ?_⟩
  intro v bad
  cases bad.1

end Proverb.CoreSpec.Kernel.Protection
