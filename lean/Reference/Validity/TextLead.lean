import Reference.Validity.TextPoint

/-! A match of complete character bytes in valid text cannot begin
in a continuation byte. Prove this without assuming either endpoint
is already a boundary in the logical occurrence test. -/
namespace Reference.Validity.TextLead
open TextPoint ViewDecode
open String (utf8EncodeChar)

-- spec: text.boundary text.search
def Lead (b : UInt8) := b.toNat < 128 ∨ 192 ≤ b.toNat

-- spec: text.search text.decode
theorem width (c : Char) :
    1 ≤ (utf8EncodeChar c).length ∧ (utf8EncodeChar c).length ≤ 4 := by
  unfold String.utf8EncodeChar
  dsimp only
  repeat' split
  all_goals simp only [List.length_cons,List.length_nil] <;> decide

-- spec: text.boundary text.search
theorem bits (c : Char) :
    ∃ b bs, utf8EncodeChar c = b :: bs ∧ Lead b ∧ ∀ t ∈ bs, ¬ Lead t := by
  have more (n : Nat) : ¬ Lead (UInt8.ofNat (n % 64 + 128)) := by
    unfold Lead
    rw [UInt8.toNat_ofNat']
    intro h; rcases h with h|h <;> omega
  unfold String.utf8EncodeChar
  dsimp only
  repeat' split
  · refine ⟨_,_,rfl,.inl ?_,by simp⟩
    rw [UInt8.toNat_ofNat']; omega
  · refine ⟨_,_,rfl,.inr ?_,?_⟩
    · rw [UInt8.toNat_ofNat']; omega
    · intro t h; rcases List.mem_singleton.mp h with rfl; apply more
  · refine ⟨_,_,rfl,.inr ?_,?_⟩
    · rw [UInt8.toNat_ofNat']; omega
    · intro t h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> apply more
  · refine ⟨_,_,rfl,.inr ?_,?_⟩
    · rw [UInt8.toNat_ofNat']; omega
    · intro t h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> apply more

-- spec: text.boundary text.search
theorem origin (cs : List Char) (i : Nat) (x : UInt8)
    (found : (encode cs)[i]? = some x) (lead : Lead x) : Boundary (encode cs) i := by
  induction cs generalizing i with
  | nil => cases i <;> contradiction
  | cons c cs ih =>
    have e : encode (c :: cs) = utf8EncodeChar c ++ encode cs := rfl
    rw [e] at found ⊢
    rcases Nat.lt_or_ge i (utf8EncodeChar c).length with inside|later
    · rw [List.getElem?_append_left inside] at found
      obtain ⟨b,bs,bitsEq,_,tail⟩ := bits c
      cases i with
      | zero => exact ⟨[],c :: cs,rfl,rfl⟩
      | succ i =>
        rw [bitsEq,List.getElem?_cons_succ] at found
        exact False.elim (tail _ (List.mem_of_getElem? found) lead)
    · rw [List.getElem?_append_right later] at found
      obtain ⟨a,b,eq,p⟩ := ih _ found
      refine ⟨c :: a,b,?_,?_⟩
      · change _ = (utf8EncodeChar c ++ encode a) ++ encode b
        rw [List.append_assoc,eq]
      · change _ = (utf8EncodeChar c ++ encode a).length
        rw [List.length_append]; omega

-- spec: text.boundary text.search
theorem interior {xs : List UInt8} (v : Valid xs) (i : Nat) (h : i < xs.length) :
    Boundary xs i ↔ Lead xs[i] := by
  constructor
  · intro cut
    obtain ⟨c,cs,e⟩ := starting cut h
    obtain ⟨b,bs,t,head,_⟩ := bits c
    rw [List.drop_eq_getElem_cons h,t,List.cons_append] at e
    exact (List.cons.inj e).1.symm ▸ head
  · obtain ⟨cs,rfl⟩ := v
    exact origin cs i _ (List.getElem?_eq_getElem h)

end Reference.Validity.TextLead
