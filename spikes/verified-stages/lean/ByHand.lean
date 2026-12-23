import Scopes

/-!
The same theorem as `scopes.resolve_ok`, about the same exported code, but
proved here by hand. It uses the exported definitions and the rules in
`Run.lean`, and nothing of the proof written in Proverb. It is here to
compare the length of the two proofs.
-/
set_option autoImplicit false
namespace Proverb.ByHand

/-- going one token further counts that token -/
theorem count_next (w : Nat) (hw : w ≠ 0) (ts : List Nat) : ∀ p q, p ≤ q →
    scopes.count w ts p (q + 1) = scopes.count w ts p q + if scopes.nth ts p q = w then 1 else 0 := by
  have start (ts : List Nat) (p : Nat) : scopes.count w ts p p = 0 := by
    rw [scopes.count_is]; cases ts <;> simp [scopes.pick_is]
  induction ts with
  | Nil => intro p q _; rw [scopes.count_is, scopes.count_is w _ p q, scopes.nth_is]; grind
  | Cons t r ih =>
    intro p q h
    rw [scopes.count_is, scopes.count_is w _ p q, scopes.nth_is]
    by_cases p = q <;> grind [scopes.pick_is, scopes.is_is]

/-- the nesting at `p` is `skip` above the lowest nesting from `p` to `i` -/
def floor (ks : List Nat) (i p skip : Nat) : Prop :=
  scopes.below ks p i (scopes.count 1 ks 0 p) (scopes.count 2 ks 0 p + skip) ∧
  ∃ k, p ≤ k ∧ k ≤ i ∧ scopes.count 1 ks 0 p + scopes.count 2 ks 0 k = scopes.count 1 ks 0 k + scopes.count 2 ks 0 p + skip

/-- how many closed blocks the walk is inside of, after passing a token -/
def after (kind skip : Nat) : Nat := if kind = 1 then skip - 1 else if kind = 2 then skip + 1 else skip

theorem floor_step (ks : List Nat) (i q skip : Nat) (hq : q < i) (f : floor ks i (q + 1) skip) :
    floor ks i q (after (scopes.nth ks 0 q) skip) := by
  have o := count_next 1 (by decide) ks 0 q (by omega)
  have c := count_next 2 (by decide) ks 0 q (by omega)
  obtain ⟨lo, k, hk⟩ := f
  rw [scopes.below_is] at lo
  constructor
  · rw [scopes.below_is]
    intro j _
    by_cases j = q
    · grind [after]
    · have := lo j; grind [after]
  · by_cases scopes.nth ks 0 q = 1 ∧ skip = 0
    · exact ⟨q, by grind [after]⟩
    · exact ⟨k, by grind [after]⟩

theorem passed_ok (kind : U32) (skip room : U64) (h : skip.1 < room.1) :
    (scopes.passed kind skip room).Sat fun r => r.1 = after kind.1 skip.1 := by
  have : room.1 ≤ 18446744073709551615 := room.2
  simp only [scopes.passed, U32.lit, U64.lit, U64.sub, subAt, U64.add, addAt, after, bind, pure]
  grind [Run.Sat]

theorem hit_ok (kind n name : U32) (skip : U64) :
    scopes.hit kind n name skip = .ret (decide (kind.1 = 3 ∧ n.1 = name.1 ∧ skip.1 = 0)) := by
  simp only [scopes.hit, U32.lit, U64.lit, pure]
  grind

theorem resolve_ok (ks : (List Nat)) (ns : (List Nat)) (kinds : (Slice U32)) (names : (Slice U32)) (i : U64) (name : U32)
    (h_ : (i.1 ≤ (List.length U32 kinds.1)))
    (len : ((List.length U32 kinds.1) = (List.length U32 names.1)))
    (hk : (∀ k1 : Nat, (∀ h2 : (k1 < (List.length U32 kinds.1)), ((List.get U32 kinds.1 k1 h2).1 = (scopes.nth ks 0 k1)))))
    (hn : (∀ k1 : Nat, (∀ h2 : (k1 < (List.length U32 names.1)), ((List.get U32 names.1 k1 h2).1 = (scopes.nth ns 0 k1)))))
    (fuel : Nat) :
    (scopes.resolve fuel kinds names i name).Sat fun (r : (OptionModel U64)) =>
      (scopes.valid ks ns name.1 i.1 (OptionModel.map (·.1) r)) := by
  refine Sat.loop
    (fun (p, skip) => p.1 ≤ i.1 ∧ skip.1 + p.1 ≤ i.1 ∧ floor ks i.1 p.1 skip.1 ∧ scopes.none_from ks ns name.1 i.1 p.1)
    (fun _ => scopes.none_from ks ns name.1 i.1 0) ?start ?turn ?exit
  case start =>
    refine ⟨Nat.le_refl _, by simp [U64.lit], ⟨?_, i.1, by simp [U64.lit]⟩, ?_⟩
    · grind [scopes.below_is, U64.lit]
    · grind [scopes.none_from_is]
  case exit => exact fun (_, _) h => (scopes.valid_is ..).mpr h
  case turn =>
    intro (p, skip) ⟨hp, room, f, before⟩
    refine Sat.cond (fun c => ?_) (fun c => ?_)
    · have pos : 1 ≤ p.1 := by simpa [Nat.blt, U64.lit] using c
      refine Sat.arith (U64.sub_ok _ _ pos) ?_
      generalize hq : U64.difference p (U64.lit 1) = q
      have hq : p.1 = q.1 + 1 := by simp [← hq, U64.difference, U64.lit]; omega
      rw [hq] at f before
      have kind := hk q.1 (by omega)
      have found := hn q.1 (by omega)
      refine Sat.get (by omega) (Sat.get (by omega) (Sat.call (passed_ok _ _ _ (by omega)) fun now hnow => ?_))
      rw [kind] at hnow
      have f := hnow ▸ floor_step ks i.1 q.1 skip.1 (by omega) f
      refine Sat.arith (hit_ok ..) (Sat.cond (fun c => ?_) (fun c => ?_))
      · refine (scopes.valid_is ..).mpr ⟨?_, before⟩
        grind [scopes.visible_is, floor]
      · refine ⟨by omega, by grind [after], f, ?_⟩
        have := f.2
        grind [scopes.none_from_is, scopes.visible_is, scopes.below_is]
    · have : p.1 = 0 := by cases h : p.1 <;> simp_all [Nat.blt, Nat.ble, U64.lit]
      exact this ▸ before
end Proverb.ByHand
#print axioms Proverb.ByHand.resolve_ok
