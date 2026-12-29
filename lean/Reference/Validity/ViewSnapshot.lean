import Reference.Validity.Traversal

/-! A slice or byte sequence as observed in a single version. Width is
the number of bits of the target's usize. No bound on the size of
an element, and no test on a runtime pointer, enters this judgment. -/
namespace Reference.Validity.ViewSnapshot

-- spec: core.ctx.unsized core.check.len types.slice
structure Snap (w : Nat) (A : Type) where
  items : List A
  fits : items.length < 2^w

variable {w : Nat} {A : Type}

-- spec: core.check.len types.slice
def size (s : Snap w A) : Fin (2^w) := ⟨s.items.length,s.fits⟩

-- spec: core.check.len types.slice
theorem maximum (s : Snap w A) : (size s).val = s.items.length ∧
    s.items.length ≤ 2^w - 1 := by
  have h := s.fits
  exact ⟨rfl,by omega⟩

-- spec: core.ctx.unsized types.slice
def record (w : Nat) (xs : List A) : Except Unit (Snap w A) :=
  if h : xs.length < 2^w then .ok ⟨xs,h⟩ else .error ()

-- spec: core.ctx.unsized types.slice
theorem recorded (w : Nat) (xs : List A) (s : Snap w A) :
    record w xs = .ok s ↔ s.items = xs := by
  cases s with
  | mk ys fits =>
    unfold record
    split
    · simp [eq_comm]
    · simp
      intro e; subst ys; contradiction

-- spec: core.ctx.unsized types.slice
def stage (w : Nat) (A : Type) : Stage (List A) (Snap w A) Unit :=
  Stage.ofDecision (record w) (fun xs s => s.items = xs) (recorded w)

-- spec: core.ctx.unsized types.slice
def next (s : Snap w A) (ys : List A) : Except Unit (Snap w A) :=
  if h : ys.length = s.items.length then .ok ⟨ys,h ▸ s.fits⟩ else .error ()

-- spec: core.ctx.unsized types.slice
def Version (s : Snap w A) (ys : List A) (t : Snap w A) : Prop :=
  t.items = ys ∧ t.items.length = s.items.length

-- spec: core.ctx.unsized types.slice
theorem changed (s : Snap w A) (ys : List A) (t : Snap w A) :
    next s ys = .ok t ↔ Version s ys t := by
  cases t
  unfold next Version
  split <;> simp [eq_comm] <;> rintro rfl <;> assumption

-- spec: core.ctx.unsized types.slice
def versionStage (s : Snap w A) : Stage (List A) (Snap w A) Unit :=
  Stage.ofDecision (next s) (Version s) (changed s)

-- spec: core.ctx.unsized types.slice
inductive History : Snap w A → List (List A) → Snap w A → Prop where
  | start : History s [] s
  | write : History s ys t → Version t xs u → History s (xs :: ys) u

-- spec: core.ctx.unsized types.slice core.check.len
theorem stable {s t : Snap w A} {ys : List (List A)} (h : History s ys t) :
    size t = size s ∧ ∀ xs ∈ ys, xs.length = (size s).val := by
  induction h with
  | start => simp
  | write _ step ih =>
    obtain ⟨rfl,e⟩ := step
    have a := congrArg Fin.val ih.1
    exact ⟨Fin.ext (e.trans a),by
      intro xs mem
      rcases List.mem_cons.mp mem with rfl|b
      · exact e.trans a
      · exact ih.2 xs b⟩

-- spec: core.ctx.unsized types.slice
theorem resize (s : Snap w A) (ys : List A) (h : ys.length ≠ s.items.length) :
    next s ys = .error () := by simp [next,h]

-- spec: types.slice core.check.len
theorem last (s : Snap w A) (h : 0 < (size s).val) :
    (size s).val - 1 < 2^w ∧ (size s).val - 1 < s.items.length := by
  have below := Nat.sub_lt h (Nat.zero_lt_succ 0)
  exact ⟨Nat.lt_trans below s.fits,below⟩

end Reference.Validity.ViewSnapshot
