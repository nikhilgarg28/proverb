import Reference.Validity.Stage

/-! Resolved field paths after place and alias analysis. A place's
clock is local to that path. It counts overlapping writes on one
history. A state read includes the place identity as well as the clock.
No equality of clocks across distinct histories is used. -/
namespace Reference.Validity.VersionPath

-- spec: logic.version
structure Place where
  home : Nat
  path : List Nat
  deriving DecidableEq

-- spec: logic.version
abbrev Versions := Place → Nat

-- spec: logic.version
def related : List Nat → List Nat → Bool
  | [],_ | _,[] => true
  | a :: p,b :: q => decide (a = b) && related p q

-- spec: logic.version
def Overlap (x y : Place) :=
  x.home = y.home ∧ (x.path <+: y.path ∨ y.path <+: x.path)

-- spec: logic.version
theorem comparable (p q : List Nat) :
    related p q = true ↔ p <+: q ∨ q <+: p := by
  induction p generalizing q with
  | nil => exact ⟨fun _ => .inl ⟨q,rfl⟩,fun _ => rfl⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨fun _ => .inr ⟨_,rfl⟩,fun _ => rfl⟩
    | cons b q =>
      rw [related,Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro ⟨rfl,⟨s,rfl⟩|⟨s,rfl⟩⟩
        · exact .inl ⟨s,rfl⟩
        · exact .inr ⟨s,rfl⟩
      · rintro (⟨s,eq⟩|⟨s,eq⟩) <;> rw [List.cons_append,List.cons.injEq] at eq
        · exact ⟨eq.1,.inl ⟨s,eq.2⟩⟩
        · exact ⟨eq.1.symm,.inr ⟨s,eq.2⟩⟩

-- spec: logic.version
def touches (x y : Place) := decide (x.home = y.home) && related x.path y.path

-- spec: logic.version
theorem overlap (x y : Place) : touches x y = true ↔ Overlap x y := by
  rw [touches,Bool.and_eq_true,decide_eq_true_eq,comparable,Overlap]

-- spec: logic.version
def write (w : Place) (v : Versions) : Versions :=
  fun p => if touches w p then (v p).succ else v p

-- spec: logic.version
def Written (w : Place) (v u : Versions) :=
  ∀ p, (Overlap w p → u p = (v p).succ) ∧ (¬Overlap w p → u p = v p)

-- spec: logic.version
theorem written (w : Place) (v u : Versions) : write w v = u ↔ Written w v u := by
  constructor
  · rintro rfl p; unfold write
    exact ⟨fun h => ite_eq_left ((overlap ..).mpr h),
      fun h => ite_eq_right (fun t => h ((overlap ..).mp t))⟩
  · intro h; funext p; unfold write; split
    · next t => exact ((h p).1 ((overlap ..).mp t)).symm
    · next t => exact ((h p).2 (fun m => t ((overlap ..).mpr m))).symm

-- spec: logic.version
def stage (w : Place) : Stage Versions Versions Unit :=
  Stage.ofDecision (fun v => Except.ok (ε := Unit) (write w v)) (Written w)
    (fun v u => by rw [Except.ok.injEq,written])

-- spec: logic.version
theorem self (p : Place) (v : Versions) : write p v p = (v p).succ :=
  (((written ..).mp rfl) p).1 ⟨rfl,.inl ⟨[],List.append_nil _⟩⟩

-- spec: logic.version
theorem parent (p : Place) (xs : List Nat) (v : Versions) :
    write ⟨p.home,p.path ++ xs⟩ v p = (v p).succ :=
  (((written ..).mp rfl) p).1 ⟨rfl,.inr ⟨xs,rfl⟩⟩

-- spec: logic.version
theorem sibling (base xs ys : List Nat) (diff : a ≠ b) (i : Nat) :
    ¬Overlap ⟨i,base ++ a :: xs⟩ ⟨i,base ++ b :: ys⟩ := by
  rw [← overlap,touches]
  suffices related (base ++ a :: xs) (base ++ b :: ys) = false by
    rw [this,Bool.and_false]; intro h; cases h
  induction base with
  | nil => simp only [List.nil_append,related,decide_eq_false diff,Bool.false_and]
  | cons _ _ ih =>
    rw [List.cons_append,List.cons_append,related,ih,Bool.and_false]

-- spec: logic.version
def run (v : Versions) : List Place → Versions
  | [] => v
  | w :: ws => run (write w v) ws

-- spec: logic.version
theorem monotone (v : Versions) (xs : List Place) (p : Place) :
    v p ≤ run v xs p := by
  induction xs generalizing v with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    exact Nat.le_trans (show v p ≤ write w v p by
      unfold write; split <;> first | exact Nat.le_refl _ | exact Nat.le_succ _) (ih _)

-- spec: logic.version fn.capture.fact
theorem unchanged (v : Versions) (xs : List Place) (p : Place) :
    run v xs p = v p ↔ ∀ w ∈ xs, ¬Overlap w p := by
  induction xs generalizing v with
  | nil => simp [run]
  | cons w ws ih =>
    rw [run,List.forall_mem_cons]
    have step := ((written w v _).mp rfl) p
    constructor
    · intro eq
      have no : ¬Overlap w p := by
        intro bad
        have m := monotone (write w v) ws p
        rw [eq,step.1 bad] at m
        exact Nat.not_succ_le_self _ m
      exact ⟨no,(ih _).mp (eq.trans (step.2 no).symm)⟩
    · rintro ⟨no,h⟩; rw [(ih _).mpr h,step.2 no]

end Reference.Validity.VersionPath
