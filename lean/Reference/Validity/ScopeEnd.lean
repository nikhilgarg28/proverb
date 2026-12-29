import Reference.Validity.EmptyTicket

/-! Decision at the point of Core 'end'. The type context has already
classified whole values. 'supplied' is nonplain, including an abstract
drop dictionary. 'own' means a written destructor applicable here.
A value V carries its current term and holdings. An open record remembers
how to reconstruct that term from the current fields in declaration order.
No opening history, byte size or runtime flags enter the end test. -/
namespace Reference.Validity.ScopeEnd
open LinearHome

-- spec: core.check.end values.open.owned
inductive Duty where
  | plain | supplied | own | linear
  deriving DecidableEq

-- spec: core.check.end values.open.owned values.open.close
inductive Tree (V : Type) where
  | moved
  | whole (d : Duty) (v : V)
  | opened (d : Duty) (parent : Parent) (build : List V → V) (fields : List (Tree V))

variable {V : Type}

-- spec: core.check.end values.open.owned
def free : Parent → Bool
  | some (.linear,_) => false
  | _ => true

-- spec: core.check.end values.open.owned
theorem no_ticket (p : Parent) :
    free p = true ↔ ∀ k, p ≠ some (.linear,k) := by
  cases p with
  | none => simp [free]
  | some p => rcases p with ⟨k,n⟩; cases k <;> simp [free]

-- spec: core.check.end values.open.owned
theorem opening (b : Bundle V) :
    free b.parent = true ↔ EmptyTicket.finish (unpack b) = .ok (unpack b) := by
  rw [EmptyTicket.finished, no_ticket, and_iff_left rfl]
  rfl

-- spec: core.check.end core.check.return
inductive Clean : Tree V → Prop where
  | moved : Clean .moved
  | plain : Clean (.whole .plain v)
  | openFields : d ≠ .own → (∀ k, p ≠ some (.linear,k)) →
      (∀ f ∈ fs, Clean f) → Clean (.opened d p b fs)

-- spec: core.check.end core.check.return
def clean : Tree V → Bool
  | .moved => true
  | .whole d _ => d == .plain
  | .opened d p _ fs => d != .own && free p && fs.all clean

-- spec: core.check.end core.check.return
theorem recognized (t : Tree V) : clean t = true ↔ Clean t := by
  induction t using Tree.rec (motive_2 := fun fs =>
      ∀ f ∈ fs, clean f = true ↔ Clean f) with
  | nil _ h => cases h
  | cons f fs hf hs a h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact hf
    · exact hs _ h
  | moved => exact ⟨fun _ => .moved, fun _ => by simp [clean]⟩
  | whole d v =>
    simp only [clean,beq_iff_eq]
    exact ⟨by rintro rfl; exact .plain,by intro h; cases h; rfl⟩
  | opened d p b fs ih =>
    simp only [clean,Bool.and_eq_true,bne_iff_ne,no_ticket,List.all_eq_true]
    constructor
    · exact fun ⟨⟨hd,hp⟩,h⟩ => .openFields hd hp (fun f m => (ih f m).mp (h f m))
    · rintro (_|_|⟨hd,hp,h⟩)
      exact ⟨⟨hd,hp⟩,fun f m => (ih f m).mpr (h f m)⟩

-- spec: core.check.end
inductive Inside : Tree V → Tree V → Prop where
  | here {t : Tree V} : Inside t t
  | child {t f : Tree V} {fs : List (Tree V)} : f ∈ fs → Inside t f → Inside t (.opened d p b fs)

-- spec: core.check.end core.check.return
theorem descendant {s t : Tree V} (path : Inside s t) (h : Clean t) : Clean s := by
  induction path with
  | here => exact h
  | child mem _ ih =>
    cases h with
    | openFields _ _ he => exact ih (he _ mem)

-- spec: core.check.end core.check.return values.open.owned
theorem nested_drop {t : Tree V} (path : Inside (.opened .own p b fs) t) : ¬ Clean t := by
  intro h
  cases descendant path h with
  | openFields ne => exact ne rfl

-- spec: core.check.end values.open.owned
theorem nested_ticket {t : Tree V} (path : Inside (.opened d (some (.linear,k)) b fs) t) :
    ¬ Clean t := by
  intro h
  cases descendant path h with
  | openFields _ absent => exact absent k rfl

-- spec: core.check.end
structure Hold where
  root : Nat
  path : List Nat

-- spec: core.check.end
structure Frame (V : Type) where
  locals : Nat → Option (Tree V)
  holds : List Hold

-- spec: core.check.end
def remove (g : Frame V) (x : Nat) : Frame V :=
  {g with locals := fun y => if y = x then none else g.locals y}

-- spec: core.check.end
def Ends (x : Nat) (g out : Frame V) :=
  (∃ t, g.locals x = some t ∧ Clean t) ∧
    (∀ h ∈ g.holds, h.root ≠ x) ∧ out = remove g x

-- spec: core.check.end
def finish (x : Nat) (g : Frame V) : Except Unit (Frame V) :=
  match g.locals x with
  | none => .error ()
  | some t =>
    if clean t && g.holds.all (fun h => decide (h.root ≠ x)) then .ok (remove g x)
    else .error ()

-- spec: core.check.end
theorem finished (x : Nat) (g out : Frame V) :
    finish x g = .ok out ↔ Ends x g out := by
  unfold Ends finish
  cases g.locals x with
  | none => simp
  | some t =>
    simp only [Option.some.injEq,exists_eq_left']
    split <;> simp only [Bool.and_eq_true,recognized,List.all_eq_true,decide_eq_true_eq] at *
    · rename_i yes
      exact ⟨fun h => ⟨yes.1,yes.2,(Except.ok.inj h).symm⟩,
        fun h => congrArg Except.ok h.2.2.symm⟩
    · rename_i no
      exact iff_of_false (by intro h; cases h) (fun h => no ⟨h.1,h.2.1⟩)

-- spec: core.check.end
def stage (V : Type) (x : Nat) : Stage (Frame V) (Frame V) Unit :=
  Stage.ofDecision (finish x) (Ends x) (finished x)

-- spec: core.check.end
theorem held_part (g : Frame V) (h : Hold) (mem : h ∈ g.holds) :
    finish h.root g = .error () := by
  cases e : finish h.root g with
  | error u => cases u; rfl
  | ok o => exact False.elim (((finished ..).mp e).2.1 h mem rfl)

-- spec: core.check.end
theorem independent {g a b : Frame V} (ne : x ≠ y) (hx : Ends x g a) (hy : Ends y g b) :
    ∃ out, Ends y a out ∧ Ends x b out := by
  rcases hx with ⟨hx,kx,rfl⟩
  rcases hy with ⟨hy,ky,rfl⟩
  refine ⟨remove (remove g x) y,⟨?_,ky,rfl⟩,?_,kx,?_⟩
  · simpa [remove,Ne.symm ne] using hy
  · simpa [remove,ne] using hx
  · unfold remove
    congr 1
    funext z
    by_cases a : z = x <;> by_cases b : z = y <;> simp [a,b]

end Reference.Validity.ScopeEnd
