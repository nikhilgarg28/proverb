import Reference.Validity.CaptureScope

/-! Scope of a resolved use. The proof and call judgments choose
premises and operands. Here we check every dependency of that choice,
including uses at any depth and any new capture at each boundary. -/
namespace Reference.Validity.CaptureAccess
open CaptureScope

-- spec: fn.capture.all
inductive Use where
  | direct (a : Local)
  | global (g : Global)
  | permission (ids : List Nat)
  | hole (premises : List Nat)

-- spec: fn.capture.all
def Visible (s : World) : Use → Prop
  | .direct a => a ∈ s.locals
  | .global g => g ∈ s.globals
  | .permission ids => ∀ i ∈ ids, Local.permission i ∈ s.locals
  | .hole ps => ∀ p ∈ ps, Local.fact p ∈ s.locals

-- spec: fn.capture.all
def test (s : World) : Use → Bool
  | .direct a => contains s.locals a
  | .global g => s.globals.any fun a => decide (g = a)
  | .permission ids => ids.all fun i => contains s.locals (.permission i)
  | .hole ps => ps.all fun p => contains s.locals (.fact p)

-- spec: fn.capture.all
theorem tested (s : World) (u : Use) : test s u = true ↔ Visible s u := by
  cases u with
  | direct => exact present ..
  | global =>
    simp only [test,Visible,List.any_eq_true,decide_eq_true_eq]
    exact ⟨by rintro ⟨_,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩
  | permission | hole => simp only [test,Visible,List.all_eq_true,present]

-- spec: fn.capture.all
def useAt (us : List Use) (s : World) : Except Unit World :=
  if us.all (test s) then .ok s else .error ()

-- spec: fn.capture.all
def Uses (us : List Use) (s t : World) := (∀ u ∈ us, Visible s u) ∧ s = t

-- spec: fn.capture.all
theorem permitted (us : List Use) (s t : World) : useAt us s = .ok t ↔ Uses us s t := by
  unfold useAt Uses; split
  · next yes =>
    simp only [List.all_eq_true,tested] at yes
    rw [Except.ok.injEq]; exact ⟨fun e => ⟨yes,e⟩,And.right⟩
  · next no =>
    simp only [List.all_eq_true,tested] at no
    exact iff_of_false (by intro e; cases e) (fun h => no h.1)

-- spec: fn.capture.all
def site (us : List Use) := Stage.ofDecision (useAt us) (Uses us) (permitted us)

-- spec: fn.capture.all
inductive Passes : List Layer → World → World → Prop where
  | here : Passes [] s s
  | enter : Enters l s t → Passes ls t u → Passes (l :: ls) s u

-- spec: fn.capture.all
def descend : List Layer → World → Except Unit World
  | [],s => .ok s
  | l :: ls,s => enter l s >>= descend ls

-- spec: fn.capture.all
theorem passes (ls : List Layer) (s t : World) :
    descend ls s = .ok t ↔ Passes ls s t := by
  induction ls generalizing s with
  | nil =>
    rw [descend,Except.ok.injEq]
    exact ⟨by rintro rfl; constructor,by intro h; cases h; rfl⟩
  | cons l ls ih =>
    rw [descend,bind_ok]
    simp only [entered,ih]
    constructor
    · rintro ⟨_,a,b⟩; exact .enter a b
    · intro h; cases h with
      | enter a b => exact ⟨_,a,b⟩

-- spec: fn.capture.all
def stage (ls : List Layer) := Stage.ofDecision (descend ls) (Passes ls) (passes ls)

-- spec: fn.capture.all
def pipeline (ls : List Layer) (us : List Use) := (stage ls).thenDo (site us)

-- spec: fn.capture.all
theorem accessed (ls : List Layer) (us : List Use) (s t : World) :
    (pipeline ls us).check s = .ok t ↔ Passes ls s t ∧ ∀ u ∈ us, Visible t u := by
  rw [Stage.accepts]
  change (∃ v, Passes ls s v ∧ Uses us v t) ↔ _
  exact ⟨by rintro ⟨_,h,a,rfl⟩; exact ⟨h,a⟩,fun h => ⟨_,h.1,h.2,rfl⟩⟩

-- spec: fn.capture.all
theorem adjacent (ok : Passes (outer :: inner :: ls) s t)
    (listed : c ∈ source inner) (m : p ∈ reads c) : Origin outer p := by
  cases ok with
  | enter a rest =>
    cases rest with
    | enter b _ =>
      obtain ⟨_,rfl⟩ := a
      exact (only ..).mp (b.1 c listed p m)

-- spec: fn.capture.all
theorem split (before after : List Layer) (s t : World) :
    Passes (before ++ after) s t ↔ ∃ u, Passes before s u ∧ Passes after u t := by
  induction before generalizing s with
  | nil =>
    constructor
    · exact fun h => ⟨s,.here,h⟩
    · rintro ⟨_,h,e⟩; cases h; exact e
  | cons l ls ih =>
    constructor
    · intro h; cases h with
      | enter a b =>
        obtain ⟨u,g,e⟩ := (ih _).mp b; exact ⟨_,.enter a g,e⟩
    · rintro ⟨u,g,e⟩; cases g with
      | enter a b => exact .enter a ((ih _).mpr ⟨_,b,e⟩)

-- spec: fn.capture.all
theorem no_skip (ok : Passes (pre ++ outer :: inner :: rest) s t)
    (listed : c ∈ source inner) (m : p ∈ reads c) : Origin outer p := by
  obtain ⟨_,_,h⟩ := (split ..).mp ok
  exact adjacent h listed m

-- spec: fn.capture.all
theorem globals (ok : Passes ls s t) (g : Global) (outside : g ∈ s.globals) :
    g ∈ t.globals := by
  induction ok with
  | here => exact outside
  | enter a _ ih =>
    obtain ⟨_,rfl⟩ := a
    exact ih ((unlisted ..).mpr (.inl outside))

end Reference.Validity.CaptureAccess
