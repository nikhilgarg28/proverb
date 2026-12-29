import Reference.Validity.ViewLength
import Reference.Validity.ViewEdit

/-! Slice observations of the decided programs. The shared accessor
is supplied as a premise, independent of formation of the handle.
The packet rejection applies to the accessor mode before any slice
operations. No premise assumes the contents claimed by a subrange. -/
namespace Reference.Validity.ViewCases
open ViewOrigin ViewSnapshot ViewRange

variable {w : Nat} {A : Type}

-- spec: types.slice core.check.len
theorem final_index (env : ViewLength.Parameters w) (xs : Snap w UInt8)
    (nonempty : 0 < xs.items.length) :
    ∃ n, ViewLength.observe env (.slice (.parameter .shared) xs) = .ok n ∧
      n.val - 1 < 2^w ∧ n.val - 1 < xs.items.length :=
  ⟨_,(ViewLength.borrow env xs .shared).1,last xs nonempty⟩

-- spec: types.slice core.check.element
theorem empty (s : Snap w A) (i : Nat) (h : i ≤ s.items.length) :
    ∃ t, range s ⟨i,i⟩ = .ok t ∧ (size t).val = 0 := by
  obtain ⟨t,ok⟩ := (fits s ⟨i,i⟩).mpr ⟨Nat.le_refl _,h⟩
  have l : (size t).val + i = i := (length ok).1
  exact ⟨_,ok,by omega⟩

-- spec: types.slice core.check.element
def selected (s : Snap w Nat) (lo hi fallback : Nat) : Except Unit Nat := do
  let view ← range s ⟨lo,hi⟩
  let first ← range s ⟨lo,lo⟩
  if 0 < (size first).val then .ok fallback
  else .ok (view.items.head?.getD fallback)

-- spec: types.slice core.check.element
def accessor (packet : Nat) : Except Unit Nat := do
  if !borrow .shared .shared then .error () else
  let _ ← run .slice (.hold .shared) (.borrow .shared)
  let values ← record 32 [packet,7]
  let all ← range values ⟨0,2⟩
  let fallback ← selected all 2 2 9
  let pair ← record 32 [fallback,all.items.head?.getD 0]
  let result ← selected pair 1 2 0
  let one ← record 32 [result]
  let s ← range one ⟨0,1⟩
  let t ← range s ⟨(size s).val,(size s).val⟩
  if (size t).val = 0 then .ok (s.items.head?.getD 0) else .error ()

-- spec: types.slice
theorem packet : accessor 42 = .ok 42 ∧ selected (w := 32) ⟨[42,7],by decide⟩ 2 2 9 = .ok 9 := ⟨rfl,rfl⟩

-- spec: types.slice
theorem readonly : borrow .shared .exclusive = false ∧
    run .slice (.hold .shared) (.borrow .exclusive) = .error () ∧
    run .slice (.hold .shared) (.borrow .shared) = .ok .shared := ⟨rfl,rfl,rfl⟩

-- spec: types.slice core.check.element core.check.call.part
def replaceHalf (s : Snap w Nat) : Except Unit Nat := do
  let half ← range s ⟨2,(size s).val⟩
  let t ← next half (half.items.set 1 7)
  let u ← next s (splice s.items ⟨2,(size s).val⟩ t.items)
  let v ← range u ⟨1,4⟩
  if (size v).val = 3 then
    match v.items[2]? with
    | some x => .ok x
    | none => .error ()
  else .error ()

-- spec: types.slice core.check.element core.check.call.part
theorem part_length (s : Snap w A) (a b : Nat) (ordered : a ≤ b)
    (bound : b ≤ (size s).val) :
    (∃ t, range s ⟨a,b⟩ = .ok t ∧ (size t).val + a = b) ∧
    replaceHalf (w := 32) ⟨[1,2,3,4],by decide⟩ = .ok 7 := by
  obtain ⟨t,ok⟩ := (fits s ⟨a,b⟩).mpr ⟨ordered,bound⟩
  exact ⟨⟨_,ok,(length ok).1⟩,rfl⟩

-- spec: types.slice core.check.element
theorem past (s : Snap w A) (bound : 4 ≤ (size s).val) :
    ∃ v, range s ⟨1,4⟩ = .ok v ∧ (size v).val = 3 ∧
      ¬ 3 < (size v).val ∧ v.items[3]? = none := by
  obtain ⟨v,ok⟩ := (fits s ⟨1,4⟩).mpr ⟨by decide,bound⟩
  have d : (size v).val + 1 = 4 := (length ok).1
  have n : (size v).val = 3 := by omega
  exact ⟨_,ok,n,by omega,List.getElem?_eq_none (Nat.le_of_eq n)⟩

-- spec: types.slice core.check.element
def again (s : Snap w Nat) : Except Unit Nat := do
  let v ← range s ⟨0,(size s).val⟩
  let sub ← range v ⟨0,(size v).val⟩
  let someValue := decide (0 < (size sub).val)
  let after ← next v sub.items
  if someValue then .ok (after.items.head?.getD 0) else .ok 0

-- spec: types.slice core.check.element
theorem nested (s : Snap w A) :
    (∃ v t, range s ⟨0,(size s).val⟩ = .ok v ∧
      range v ⟨0,(size v).val⟩ = .ok t ∧ next v t.items = .ok s ∧
      (0 < (size t).val → 0 < (size v).val)) ∧
    again (w := 32) ⟨[5,6],by decide⟩ = .ok 5 ∧
    (range (w := 32) ⟨[5,6],by decide⟩ ⟨1,2⟩ >>= again) = .ok 6 :=
  ⟨⟨s,s,whole s,whole s,(changed ..).mpr ⟨rfl,rfl⟩,id⟩,rfl,rfl⟩

-- spec: types.slice core.ctx.unsized core.check.len
theorem limit :
    (∃ s, record 2 [1,2,3] = .ok s ∧ (size s).val = 3 ∧
      next s [4,5] = .error ()) ∧ record 2 [1,2,3,4] = .error () :=
  ⟨⟨⟨[1,2,3],by decide⟩,rfl,rfl,rfl⟩,rfl⟩

-- spec: text.str text.bytes text.str.valid core.check.len
def accent : ViewText.Text 32 :=
  ⟨⟨8,3,⟨[0xc3,0xa9],by decide⟩⟩,⟨['é'],rfl⟩⟩

-- spec: text.str text.bytes text.str.valid core.check.len
theorem bytes (env : ViewLength.Parameters 32) :
    ViewText.convert accent.bytes = .ok accent ∧
    ViewLength.observe (A := UInt8) env (.text .staticGet accent) = .ok ⟨2,by decide⟩ ∧
    ViewDecode.parse (ViewText.model accent) = .ok ['é'] := ⟨rfl,rfl,rfl⟩

-- spec: text.mut text.str.valid core.ctx.unsized
theorem two_ascii :
    ∃ q, ViewEdit.update accent .exclusive q =
      .ok ⟨⟨8,3,⟨[0x6f,0x6b],by decide⟩⟩,⟨['o','k'],rfl⟩⟩ := by
  let op : ViewEdit.Operation := ⟨fun xs => xs.length = 2,fun _ => [0x6f,0x6b]⟩
  have safe : ViewEdit.Safe op := fun _ _ h => ⟨h.symm,⟨['o','k'],rfl⟩⟩
  exact ⟨.library op safe rfl,rfl⟩

end Reference.Validity.ViewCases
