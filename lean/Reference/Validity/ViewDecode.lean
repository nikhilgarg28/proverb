import Reference.Validity.Traversal

/-! A constructive test of membership in the image of the standard UTF-8
encoder. The candidate need only be correct on encodings. Re-encoding
checks every byte, including overlong, truncated and surrogate forms. -/
namespace Reference.Validity.ViewDecode

-- spec: text.str.valid text.bytes
def encode (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

-- spec: text.str.valid text.bytes
def Valid (xs : List UInt8) := ∃ cs, encode cs = xs

-- spec: text.str.valid
theorem standard (xs : List UInt8) : Valid xs ↔ xs.toByteArray.IsValidUTF8 := by
  constructor
  · rintro ⟨cs,rfl⟩
    exact .intro cs rfl
  · rintro ⟨cs,h⟩
    exact ⟨cs,List.toByteArray_inj.mp h.symm⟩

-- spec: text.str.valid text.bytes
def tail (xs : List UInt8) (i : Nat) : Nat := (xs[i]?.getD 0).toNat - 128

-- spec: text.str.valid text.bytes
def candidate : List UInt8 → Nat
  | [] => 0
  | b :: xs =>
    let a := b.toNat
    if a < 128 then a
    else if a < 224 then (a - 192) * 64 + tail xs 0
    else if a < 240 then (a - 224) * 4096 + tail xs 0 * 64 + tail xs 1
    else (a - 240) * 262144 + tail xs 0 * 4096 + tail xs 1 * 64 + tail xs 2

-- spec: text.str.valid text.bytes
theorem first (c : Char) (xs : List UInt8) :
    candidate (String.utf8EncodeChar c ++ xs) = c.toNat := by
  have v := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at v
  change _ = c.val.toNat
  unfold String.utf8EncodeChar
  dsimp only
  have t0 (x : UInt8) (l : List UInt8) : tail (x :: l) 0 = x.toNat - 128 := rfl
  have ts (x : UInt8) (l : List UInt8) (i : Nat) : tail (x :: l) (i+1) = tail l i := rfl
  repeat' split
  all_goals simp only [List.cons_append,List.nil_append]
  all_goals rw [candidate]
  all_goals simp only [t0,ts,UInt8.toNat_ofNat']
  all_goals repeat' split
  all_goals omega

-- spec: text.str.valid text.bytes
def guess : Nat → List UInt8 → List Char
  | 0,_ => []
  | n+1,xs =>
    if xs = [] then [] else
    let c := Char.ofNat (candidate xs)
    c :: guess n (xs.drop (String.utf8EncodeChar c).length)

-- spec: text.str.valid text.bytes
theorem recover (cs : List Char) (n : Nat) (enough : (encode cs).length ≤ n) :
    guess n (encode cs) = cs := by
  induction cs generalizing n with
  | nil => cases n <;> rfl
  | cons c cs ih =>
    have e : encode (c :: cs) = String.utf8EncodeChar c ++ encode cs := rfl
    have positive := List.length_pos_iff.mpr (String.utf8EncodeChar_ne_nil (c := c))
    rw [e,List.length_append] at enough
    have ne : encode (c :: cs) ≠ [] := List.length_pos_iff.mp (by
      rw [e,List.length_append]; omega)
    cases n with
    | zero => omega
    | succ n =>
      rw [guess,ite_eq_right ne,e,first,Char.ofNat_toNat]
      dsimp only
      rw [List.drop_left,ih n (by omega)]

-- spec: text.str.valid text.bytes
def test (xs : List UInt8) : Bool :=
  decide (encode (guess xs.length xs) = xs)

-- spec: text.str.valid text.bytes
theorem exact_test (xs : List UInt8) : test xs = true ↔ Valid xs := by
  rw [test,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨cs,rfl⟩
    rw [recover cs _ (Nat.le_refl _)]

-- spec: text.str.valid text.bytes
def parse (xs : List UInt8) : Except Unit (List Char) :=
  if test xs then .ok (guess xs.length xs) else .error ()

-- spec: text.str.valid text.bytes
theorem parsed (xs : List UInt8) (cs : List Char) :
    parse xs = .ok cs ↔ encode cs = xs := by
  simp only [parse,guard_success,Except.ok.injEq]
  constructor
  · rintro ⟨h,rfl⟩
    exact of_decide_eq_true h
  · rintro rfl
    exact ⟨(exact_test _).mpr ⟨cs,rfl⟩,recover cs _ (Nat.le_refl _)⟩

-- spec: text.str.valid text.bytes
def stage : Stage (List UInt8) (List Char) Unit :=
  Stage.ofDecision parse (fun xs cs => encode cs = xs) parsed

-- spec: text.str.valid text.bytes
theorem malformed : parse [0x80] = .error () ∧ parse [0xc0,0x80] = .error () ∧
    parse [0xe0,0xa0] = .error () ∧ parse [0xed,0xa0,0x80] = .error () ∧
    parse [0xf4,0x90,0x80,0x80] = .error () := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.ViewDecode
