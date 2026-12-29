import Reference.Validity.TextFind
import Reference.Validity.TextCompare

/-! The line split uses the first equals sign after an arbitrary number
of bytes, and the next written offset uses that sign's byte width. -/
namespace Reference.Validity.TextCases
open TextPoint TextInterval TextFind TextRune

-- spec: text.search text.slice text.boundary
theorem divider (s : ViewText.Text w) (i : Nat) (eq : find (ViewText.model s) '=' = some i) :
    Written (ViewText.model s) ⟨none,some i⟩ ∧
    Written (ViewText.model s) ⟨some (i+1),none⟩ ∧ i + 1 < 2^w := by
  obtain ⟨_,left,right,_⟩ := usable s '=' i eq
  have le : i + 1 ≤ (ViewText.model s).length := ((contract ..).mp eq).1.1
  exact ⟨left,right,Nat.lt_of_le_of_lt le s.bytes.content.fits⟩

-- spec: text.search text.slice text.boundary
theorem asserted (s : ViewText.Text w) (i : Nat)
    (yes : check (ViewText.model s) i = true) :
    Written (ViewText.model s) ⟨some i,none⟩ ∧ Written (ViewText.model s) ⟨none,some i⟩ := by
  have p : Boundary (ViewText.model s) i := (checked s.valid _).mp yes
  simp [Written,p]

-- spec: text.boundary text.slice text.decode text.search
def line : ViewText.Text 32 :=
  ⟨⟨1,8,⟨[0xc3,0xa9,0x3d,0xf0,0x9f,0x98,0x80,0x3d],by decide⟩⟩,
    ⟨['é','=','😀','='],rfl⟩⟩

-- spec: text.boundary text.slice text.decode text.search
theorem multibyte :
    find (ViewText.model line) '=' = some 2 ∧
    find (ViewText.model line) '😀' = some 3 ∧
    find (ViewText.model line) 'e' = none ∧
    TextRune.read (ViewText.model line) 3 = ⟨'😀',4⟩ ∧
    check (ViewText.model line) 8 = true ∧ check (ViewText.model line) 9 = false ∧
    check (ViewText.model line) 4 = false ∧ check (ViewText.model line) 1 = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: text.slice text.boundary
theorem invalid :
    ¬ Written (ViewText.model line) ⟨some 3,some 4⟩ ∧
    ¬ Written (ViewText.model line) ⟨some 7,some 3⟩ := by
  constructor
  · intro h
    have bad : check (ViewText.model line) 4 = true :=
      (checked line.valid _).mpr (h.2.1 4 rfl)
    contradiction
  · exact fun h => (by decide : ¬ 7 ≤ 3) (h.2.2 _ _ rfl rfl)

-- spec: text.slice ops.split text.search
theorem parts :
    ∃ a b, lower line (.range ⟨none,some 2⟩ a) = .ok ⟨1,8,2⟩ ∧
      lower line (.range ⟨some 3,none⟩ b) = .ok ⟨1,11,5⟩ := by
  obtain ⟨a,b,_⟩ := divider line 2 multibyte.1
  exact ⟨a,b,rfl,rfl⟩

-- spec: text.compare text.str
def accented : ViewText.Text 32 :=
  ⟨⟨4,0,⟨[0xc3,0xa9],by decide⟩⟩,⟨['é'],rfl⟩⟩

-- spec: text.compare text.str
def combining : ViewText.Text 32 :=
  ⟨⟨5,0,⟨[0x65,0xcc,0x81],by decide⟩⟩,⟨['e',Char.ofNat 0x301],rfl⟩⟩

-- spec: text.compare text.str
theorem unnormalized (ops : TextCompare.BytesOps E) :
    (TextCompare.compare ops accented combining).equal = false ∧
    (TextCompare.compare ops accented combining).ordering ≠ .eq ∧
    (TextCompare.compare ops accented combining).events = ops.trace [0xc3,0xa9] ∧
    (TextCompare.compare ops combining accented).events = ops.trace [0x65,0xcc,0x81] :=
  TextCompare.distinct ops rfl rfl

end Reference.Validity.TextCases
