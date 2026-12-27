import BranchSemantics

/- A separate global property. Count every occurrence of a given linear
   payload. Its index can change on a transfer. No identity assumption on
   the payloads or restriction on the choice of branch is needed. -/
namespace Ground.Branch
variable {n : Nat} {k : Kinds n} {s t : State n} {i : Fin n} {p : Block n}
  {m : Memory n} {f : Effect n} {c : Code n}

def units (k : Kinds n) (v : Nat) (i : Fin n) (w : Nat) : Nat :=
  if k i = .linear ∧ w = v then 1 else 0

def introduced (k : Kinds n) (v : Nat) (g : Choices) : Block n → Nat
  | .act (.init i w) => units k v i w
  | .act _ => 0
  | .seq x y => introduced k v g x + introduced k v g y
  | .branch r x y => if g r then introduced k v g x else introduced k v g y

def passed (k : Kinds n) (v : Nat) : Event n → Bool
  | .passed i w => decide (k i = .linear ∧ w = v)
  | .dropped .. => false

def stock (k : Kinds n) (v : Nat) (s : State n) (m : Memory n) : Nat :=
  (List.finRange n).countP fun i => decide (s i = .live ∧ k i = .linear ∧ m i = v)

private theorem frame (i : Fin n) (a b : Mask n) (h : ∀ j, j ≠ i → a j = b j) :
    (List.finRange n).countP a + (if b i then 1 else 0) =
    (List.finRange n).countP b + (if a i then 1 else 0) := by
  have perm := List.perm_cons_erase (show i ∈ List.finRange n by simp)
  have eq : ((List.finRange n).erase i).countP a = ((List.finRange n).erase i).countP b := by
    apply List.countP_congr
    intro j mem
    rw [h j (by rintro rfl; exact (List.nodup_finRange n).not_mem_erase mem)]
  rw [perm.countP_eq a, perm.countP_eq b, List.countP_cons, List.countP_cons, eq]
  omega

theorem acquire (k : Kinds n) (v w : Nat) (m : Memory n) (h : s i = .fresh) :
    stock k v (put s i .live) (put m i w) = stock k v s m + units k v i w := by
  unfold stock
  have q := frame i (fun j => decide (put s i .live j = .live ∧ k j = .linear ∧ put m i w j = v))
    (fun j => decide (s j = .live ∧ k j = .linear ∧ m j = v)) (by intro j ne; simp [put,ne])
  simp only [show put s i .live i = .live by simp [put], show put m i w i = w by simp [put],
    h, decide_eq_true_eq, reduceCtorEq, false_and, true_and, ↓reduceIte, Nat.add_zero] at q
  exact q

theorem relinquish (k : Kinds n) (v : Nat) (m : Memory n) (h : s i = .live) :
    stock k v (consume k s i) m + units k v i (m i) = stock k v s m := by
  unfold consume
  split
  · simp_all [units]
  · have q := frame i (fun j => decide (put s i .spent j = .live ∧ k j = .linear ∧ m j = v))
      (fun j => decide (s j = .live ∧ k j = .linear ∧ m j = v)) (by intro j ne; simp [put,ne])
    simp only [show put s i .spent i = .spent by simp [put], h, decide_eq_true_eq,
      reduceCtorEq, false_and, true_and, ↓reduceIte, Nat.add_zero] at q
    exact q

theorem carried (v : Nat) (m : Memory n) (d : CanTrim k s t) :
    stock k v s m = stock k v t m := by
  apply List.countP_congr
  simp only [decide_eq_true_eq]
  simp only [CanTrim, clearable, trim, decide_eq_true_eq] at d
  grind

theorem no_pass (k : Kinds n) (s t : State n) (m : Memory n) (v : Nat) :
    (releases k s t m).countP (passed k v) = 0 := by
  apply List.countP_eq_zero.mpr
  intro e h
  obtain ⟨i,_,h⟩ := List.mem_filterMap.mp h
  split at h
  · cases h; simp [passed]
  · contradiction

theorem balance (h : Meaning k s p t f) (v : Nat) (g : Choices) (m : Memory n) :
    stock k v t (f g m).1 + (f g m).2.countP (passed k v) =
      stock k v s m + introduced k v g p := by
  induction h generalizing m with
  | @act s t a h =>
    cases h with
    | init fresh => simpa [effect, introduced] using acquire k v _ m fresh
    | read => simp [effect, introduced]
    | pass hi => simpa [effect, introduced, passed, units, List.countP_cons] using relinquish k v m hi
    | @transfer i j hi hj same =>
      have fresh : consume k s i j = .fresh := by
        have ne : j ≠ i := by grind
        unfold consume; split <;> simp [put,ne,hj]
      have eq : units k v j (m i) = units k v i (m i) := by simp [units, same]
      simp only [effect, introduced, List.countP_nil, Nat.add_zero, acquire k v (m i) m fresh, eq]
      exact relinquish k v m hi
  | @seq u f b l s t a _ _ left right =>
    simp only [before, introduced, List.countP_append]
    specialize left m
    specialize right (f g m).1
    omega
  | branch _ _ j left right =>
    obtain ⟨a,b⟩ := sides j
    simp only [introduced]
    split
    · simp only [leave, List.countP_append, no_pass, Nat.add_zero, ← carried v _ a]
      exact left m
    · simp only [leave, List.countP_append, no_pass, Nat.add_zero, ← carried v _ b]
      exact right m

-- Each linear payload reaches the consuming sink as many times as it was
-- introduced along the chosen route, including after transfers between locals.
-- spec: types.class.discard
theorem linearCount (h : (compile k).check p = .ok c) (v : Nat) (g : Choices) (b : Memory n) :
    (run g b (erase k c)).2.countP (passed k v) = introduced k v g p := by
  obtain ⟨_,t,f,meaning,ok,events⟩ := throughErasure h
  have closed : stock k v t (f g b).1 = 0 := by
    apply List.countP_eq_zero.mpr
    simp [clearable, live] at ok
    simp; grind
  have initial : stock k v (empty n) b = 0 := by simp [stock, empty]
  rw [events g b b]
  simpa [leave, no_pass, closed, initial] using balance meaning v g b

end Ground.Branch
