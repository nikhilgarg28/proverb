import Reference.Validity.TextInterval

/-! The occurrence relation uses equality of byte subsequences. Once
at a boundary, the scalar is forced by any byte match. -/
namespace Reference.Validity.TextRune
open TextPoint ViewDecode TextInterval
open String (utf8EncodeChar)

-- spec: text.decode text.search
def width (c : Char) := (utf8EncodeChar c).length

-- spec: text.decode text.search
def Occurs (xs : List UInt8) (i : Nat) (c : Char) :=
  i + width c ≤ xs.length ∧ ViewRange.part xs ⟨i,i + width c⟩ = utf8EncodeChar c

-- spec: text.decode text.search
theorem at_offset (xs : List UInt8) (i : Nat) (c : Char) :
    Occurs xs i c ↔ ∃ rest, xs.drop i = utf8EncodeChar c ++ rest := by
  simp only [Occurs,ViewRange.part,← List.take_drop]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨(xs.drop i).drop (width c),by rw [← h,List.take_append_drop]⟩
  · rintro ⟨rest,h⟩
    have e := congrArg List.length h
    rw [List.length_drop,List.length_append] at e
    have pos := List.length_pos_iff.mpr (String.utf8EncodeChar_ne_nil (c := c))
    exact ⟨by unfold width; omega,by rw [h,width,List.take_left]⟩

-- spec: text.decode text.search
def current (xs : List UInt8) (i : Nat) : Char :=
  Char.ofNat (candidate (xs.drop i))

-- spec: text.decode text.search
theorem forced {xs : List UInt8} {i : Nat} {c : Char} (h : Occurs xs i c) :
    current xs i = c := by
  obtain ⟨ys,h⟩ := (at_offset ..).mp h
  rw [current,h,first,Char.ofNat_toNat]

-- spec: text.decode text.search text.boundary text.slice
theorem next_point {xs : List UInt8} {i : Nat} {c : Char}
    (b : Boundary xs i) (h : Occurs xs i c) : Boundary xs (i + width c) := by
  obtain ⟨a,t,rfl,rfl⟩ := b
  obtain ⟨ys,e⟩ := (at_offset ..).mp h
  rw [List.drop_left] at e
  obtain ⟨z,hz⟩ := after [c] ys (by
    exact ⟨t,by simpa only [encode,List.flatMap_cons,List.flatMap_nil,List.append_nil] using e⟩)
  refine ⟨a ++ [c],z,?_,?_⟩
  · rw [e,← hz]
    simp only [encode,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc]
  · simp only [encode,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,width]

-- spec: text.decode text.search text.boundary text.slice
theorem here {xs : List UInt8} {i : Nat} (b : Boundary xs i) (lt : i < xs.length) :
    Occurs xs i (current xs i) ∧ Boundary xs (i + width (current xs i)) := by
  obtain ⟨c,cs,h⟩ := starting b lt
  have oc := (at_offset xs i c).mpr ⟨_,h⟩
  rw [forced oc]
  exact ⟨oc,next_point b oc⟩

-- spec: text.decode
structure Output where
  char : Char
  count : Nat

-- spec: text.decode
def read (xs : List UInt8) (i : Nat) : Output :=
  let c := current xs i
  ⟨c,width c⟩

-- spec: text.decode
def Post (xs : List UInt8) (i : Nat) (o : Output) :=
  o.count = width o.char ∧ i + o.count ≤ xs.length ∧ Boundary xs (i + o.count) ∧
  ViewRange.part xs ⟨i,i+o.count⟩ = utf8EncodeChar o.char

-- spec: text.decode
theorem exact_read {xs : List UInt8} {i : Nat} (b : Boundary xs i) (lt : i < xs.length)
    (o : Output) : read xs i = o ↔ Post xs i o := by
  constructor
  · rintro rfl
    obtain ⟨oc,p⟩ := here b lt
    exact ⟨rfl,oc.1,p,oc.2⟩
  · rcases o with ⟨c,n⟩
    simp only [Post]
    rintro ⟨rfl,le,_,s⟩
    have f := forced (show Occurs xs i c from ⟨le,s⟩)
    simp only [read,f]

-- spec: text.decode
structure Input (xs : List UInt8) where
  i : Nat
  atStart : Boundary xs i
  inside : i < xs.length

-- spec: text.decode
def stage (s : ViewText.Text w) : Stage (Input (ViewText.model s)) Output Unit :=
  Stage.ofDecision (E := Unit) (fun q => .ok (read (ViewText.model s) q.i))
    (fun q o => Post (ViewText.model s) q.i o)
    (fun q o => by rw [Except.ok.injEq]; exact exact_read q.atStart q.inside o)

-- spec: text.decode text.slice
theorem returned (s : ViewText.Text w) (q : Input (ViewText.model s)) :
    let o := read (ViewText.model s) q.i
    (stage s).check q = .ok o ∧ o.count < 2^w ∧
      Legal (ViewText.model s) ⟨q.i,q.i+o.count⟩ := by
  intro o
  have p : Post (ViewText.model s) q.i o := (exact_read q.atStart q.inside o).mp rfl
  have h := p.2.1
  have fit : (ViewText.model s).length < 2^w := s.bytes.content.fits
  exact ⟨rfl,by omega,Nat.le_add_right ..,h,q.atStart,p.2.2.1⟩

end Reference.Validity.TextRune
