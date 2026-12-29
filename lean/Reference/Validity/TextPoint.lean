import Reference.Validity.ViewText

/-! Positions are byte offsets. The witness gives the character lists
before and after the position. For a nonempty suffix it identifies a
character start, including offset zero in a nonempty string. -/
namespace Reference.Validity.TextPoint
open ViewDecode

-- spec: text.boundary text.slice text.decode text.search
def Boundary (xs : List UInt8) (i : Nat) : Prop :=
  ∃ a b, xs = encode a ++ encode b ∧ i = (encode a).length

-- spec: text.boundary text.slice text.decode text.search
theorem ends {xs : List UInt8} (v : Valid xs) :
    Boundary xs 0 ∧ Boundary xs xs.length := by
  rcases v with ⟨cs,rfl⟩
  exact ⟨⟨[],cs,rfl,rfl⟩,⟨cs,[],(List.append_nil _).symm,rfl⟩⟩

-- spec: text.boundary text.slice text.decode text.search
theorem bounded {xs : List UInt8} {i : Nat} (h : Boundary xs i) :
    i ≤ xs.length ∧ Valid (xs.take i) ∧ Valid (xs.drop i) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  rw [List.take_left,List.drop_left,List.length_append]
  exact ⟨Nat.le_add_right ..,⟨_,rfl⟩,⟨_,rfl⟩⟩

-- spec: text.boundary text.slice text.decode text.search
theorem starting {xs : List UInt8} {i : Nat} (h : Boundary xs i) (lt : i < xs.length) :
    ∃ c cs, xs.drop i = String.utf8EncodeChar c ++ encode cs := by
  obtain ⟨cs,e⟩ := (bounded h).2.2
  cases cs with
  | nil =>
    have n := congrArg List.length e
    rw [List.length_drop] at n
    change 0 = _ at n
    exact False.elim (Nat.ne_of_gt (Nat.sub_pos_of_lt lt) n.symm)
  | cons c cs => exact ⟨c,cs,e.symm⟩

-- spec: text.boundary text.slice text.decode text.search
theorem after (cs : List Char) (ys : List UInt8) (v : Valid (encode cs ++ ys)) :
    Valid ys := by
  induction cs with
  | nil => exact v
  | cons c cs ih =>
    obtain ⟨bs,b⟩ := v
    change encode bs = (String.utf8EncodeChar c ++ encode cs) ++ ys at b
    rw [List.append_assoc] at b
    cases bs with
    | nil =>
      have e : String.utf8EncodeChar c = [] := (List.append_eq_nil_iff.mp b.symm).1
      exact False.elim (String.utf8EncodeChar_ne_nil e)
    | cons d ds =>
      change String.utf8EncodeChar d ++ encode ds = _ at b
      have f := congrArg candidate b
      rw [first,first] at f
      have same : d = c := Char.ext (UInt32.toNat_inj.mp f)
      subst d
      exact ih ⟨ds,List.append_cancel_left b⟩

-- spec: text.boundary text.slice text.decode text.search
theorem criterion {xs : List UInt8} (v : Valid xs) (i : Nat) :
    Boundary xs i ↔ i ≤ xs.length ∧ Valid (xs.take i) := by
  constructor
  · exact fun h => ⟨(bounded h).1,(bounded h).2.1⟩
  · rintro ⟨bound,cs,h⟩
    have e : encode cs ++ xs.drop i = xs := by rw [h,List.take_append_drop]
    obtain ⟨bs,b⟩ := after cs (xs.drop i) (e.symm ▸ v)
    exact ⟨cs,bs,by rw [b,e],by rw [h,List.length_take_of_le bound]⟩

-- spec: text.boundary
def check (xs : List UInt8) (i : Nat) : Bool :=
  decide (i ≤ xs.length) && test (xs.take i)

-- spec: text.boundary
theorem checked {xs : List UInt8} (v : Valid xs) (i : Nat) :
    check xs i = true ↔ Boundary xs i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,exact_test,criterion v]

-- spec: text.boundary
def query (xs : List UInt8) (i : Nat) : Except Unit Bool := .ok (check xs i)

-- spec: text.boundary
theorem queried {xs : List UInt8} (v : Valid xs) (i : Nat) (b : Bool) :
    query xs i = .ok b ↔ (b = true ↔ Boundary xs i) := by
  rw [query,Except.ok.injEq,← checked v]
  cases b <;> cases check xs i <;> decide

-- spec: text.boundary
def stage (s : ViewText.Text w) : Stage Nat Bool Unit :=
  Stage.ofDecision (query (ViewText.model s))
    (fun i b => b = true ↔ Boundary (ViewText.model s) i) (queried s.valid)

end Reference.Validity.TextPoint
