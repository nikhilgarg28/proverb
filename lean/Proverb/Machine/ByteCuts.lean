import Proverb.Machine.ByteViews

/-! Runtime tests and cuts of a reference (RFC 0111). Addresses in the
alignment calculation are the addresses observed at run time, not byte
offsets from a block whose guaranteed alignment may be smaller. All the
resulting places use offsets in the original block. -/
namespace Proverb.Machine.ByteCuts

/-- Stop at the first aligned element, or return the entire source.
No element of the run is inspected, even for an empty slice. -/
def front (addr step align : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if addr % align = 0 then 0 else 1 + front (addr + step) step align n

theorem front_spec (addr step align n : Nat) :
    front addr step align n ≤ n ∧
    (front addr step align n < n → (addr + front addr step align n * step) % align = 0) := by
  induction n generalizing addr with
  | zero => simp [front]
  | succ n ih =>
    rw [front]
    split
    · rename_i h
      simp [h]
    · obtain ⟨le, aligned⟩ := ih (addr + step)
      refine ⟨by omega, fun h => ?_⟩
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      exact aligned (by omega)

structure Cut where
  before : Nat
  /-- Length of the middle in source elements. -/
  span : Nat
  /-- Length of the very same region in destination elements. -/
  count : Nat
  after : Nat
  deriving Repr

/-- A block contains `b / gcd(a,b)` source elements. Counting
blocks this way avoids forming the product of the two strides. -/
def cut (addr a b align n : Nat) : Cut :=
  if a = 0 then ⟨n, 0, 0, 0⟩ else
  let p := front addr a align n
  let g := a.gcd b
  let width := b / g
  let blocks := (n - p) / width
  ⟨p, blocks * width, blocks * (a / g), (n - p) % width⟩

theorem cut_spec (addr a b align n : Nat) :
    let r := cut addr a b align n
    r.before + r.span + r.after = n ∧
    r.span * a = r.count * b ∧
    (0 < r.count → (addr + r.before * a) % align = 0) := by
  by_cases empty : a = 0
  · simp [cut, empty]
  simp only [cut, ite_eq_right empty]
  let p := front addr a align n
  let g := a.gcd b
  let w := b / g
  let k := (n - p) / w
  have hp : p ≤ n := (front_spec addr a align n).1
  change p + k * w + (n - p) % w = n ∧ k * w * a = k * (a / g) * b ∧
    (0 < k * (a / g) → (addr + p * a) % align = 0)
  refine ⟨?_, ?_, fun pos => ?_⟩
  · have h : (n - p) % w + k * w = n - p := by
      rw [Nat.mul_comm k w]
      exact Nat.mod_add_div (n - p) w
    omega
  · have ha : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have hb : w * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    calc
      _ = k * w * (a / g * g) := by rw [ha]
      _ = k * (a / g) * (w * g) := by rw [Nat.mul_mul_mul_comm]
      _ = _ := by rw [hb]
  · apply (front_spec addr a align n).2
    by_cases h : p < n
    · exact h
    have e : p = n := Nat.le_antisymm hp (Nat.le_of_not_gt h)
    simp [k, e] at pos

variable {V : Values} {t u : V.Ty} {A B : Type}

/-- A successful length and alignment check returns the count of
whole elements. Exclude a zero stride even on the empty slice. -/
def extent (addr bytes step align : Nat) : Option Nat :=
  if step ≠ 0 ∧ bytes % step = 0 ∧ addr % align = 0 then some (bytes / step) else none

theorem extent_spec {addr bytes step align n : Nat} (h : extent addr bytes step align = some n) :
    step ≠ 0 ∧ n * step = bytes ∧ addr % align = 0 := by
  unfold extent at h
  split at h
  · rename_i ok
    cases h
    exact ⟨ok.1, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ok.2.1), ok.2.2⟩
  · contradiction

/-- A reference keeps its input location. Only its destination
element count is computed. Check validity only after the two cheap
tests have succeeded. -/
def tryRun (addr : Nat) (bs : List AByte) (sourceWidth width align : Nat)
    (check : List AByte → Bool) : Option Nat := do
  if sourceWidth = 0 then none else
    let n ← extent addr bs.length width align
    if check bs then some n else none

/-- The destination reader sees exactly the bytes of the live run.
The predicate may describe a whole slice, including an empty one.
No conclusion about validity follows from failure. -/
theorem tryRun_sound (src : Writer V t A) {block : Block V} {loc : Loc}
    {n : Nat} {xs : Nat → A} (run : ValueRun src.toReader block loc n xs)
    {check : List AByte → Bool} {reads : List AByte → B → Prop}
    (correct : ∀ bs, check bs = true ↔ ∃ y, reads bs y)
    {addr width align count : Nat}
    (ok : tryRun addr (block.read loc.addr.off (n * V.size t)) (V.size t) width align check = some count) :
    V.size t ≠ 0 ∧ width ≠ 0 ∧ count * width = n * V.size t ∧ addr % align = 0 ∧
      ∃ y, reads (runBytes src.toReader n xs) y := by
  unfold tryRun at ok
  split at ok
  · contradiction
  rename_i srcWidth
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨k, ek, hk⟩ := ok
  split at hk
  · rename_i valid
    cases hk
    obtain ⟨pos, len, aligned⟩ := extent_spec ek
    rw [Block.read_length] at len
    rw [run_read src run] at valid
    exact ⟨srcWidth, pos, len, aligned, (correct _).mp valid⟩
  · contradiction

/-- Each element returned by the cut decodes directly from the
borrowed block. The proof uses only that the source is all data and
the destination accepts any data of its width. -/
theorem middle (src : Writer V t A) (dst : Reader V u B) (any : dst.Any)
    {block : Block V} {loc : Loc} {n : Nat} {xs : Nat → A}
    (run : ValueRun src.toReader block loc n xs) (addr : Nat) :
    let r := cut addr (V.size t) (V.size u) (V.align u) n
    ∀ i < r.count, (addr + r.before * V.size t) % V.align u = 0 ∧
      ∃ y, dst.read (block.read (loc.addr.off + (r.before * V.size t + i * V.size u))
        (V.size u)) = some y := by
  intro r i hi
  have h := cut_spec addr (V.size t) (V.size u) (V.align u) n
  dsimp only at h
  change r.before + r.span + r.after = n ∧ r.span * V.size t = r.count * V.size u ∧
    (0 < r.count → (addr + r.before * V.size t) % V.align u = 0) at h
  obtain ⟨total, same, aligned⟩ := h
  refine ⟨aligned (by omega), any _ (Block.read_length _ _ _) ?_⟩
  intro c hc
  obtain ⟨j, hj, rfl⟩ := Block.read_mem hc
  rw [Nat.add_assoc]
  apply run_data src run
  have h1 := Nat.mul_le_mul_right (V.size u) hi
  rw [Nat.succ_mul, ← same] at h1
  have h2 := Nat.mul_le_mul_right (V.size t) (show r.before + r.span ≤ n by omega)
  rw [Nat.add_mul] at h2
  omega

end Proverb.Machine.ByteCuts
