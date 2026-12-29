import Reference.Validity.ViewText

/-! Operations offered for mutable text must preserve validity on
their entire domain. Application to a single old snapshot is not
enough to establish that a library operation can be offered. -/
namespace Reference.Validity.ViewEdit
open ViewOrigin ViewSnapshot ViewText ViewDecode

variable {w : Nat}

-- spec: text.mut core.ctx.unsized
structure Operation where
  domain : List UInt8 → Prop
  result : List UInt8 → List UInt8

-- spec: text.mut core.ctx.unsized
def Safe (op : Operation) : Prop :=
  ∀ xs, Valid xs → op.domain xs →
    (op.result xs).length = xs.length ∧ Valid (op.result xs)

-- spec: text.mut core.ctx.unsized
inductive Request (s : Text w) where
  | byte (i : Nat) (b : UInt8)
  | unproved (op : Operation)
  | library (op : Operation) (safe : Safe op) (pre : op.domain (model s))

-- spec: text.mut core.ctx.unsized text.str.valid
def applyOp (s : Text w) (op : Operation) (safe : Safe op)
    (pre : op.domain (model s)) : Text w :=
  let h := safe _ s.valid pre
  let ys := op.result (model s)
  let fits : ys.length < 2^w := Nat.lt_of_le_of_lt (Nat.le_of_eq h.1) s.bytes.content.fits
  ⟨⟨s.bytes.region,s.bytes.offset,⟨ys,fits⟩⟩,h.2⟩

-- spec: text.mut core.ctx.unsized
def update (s : Text w) : Access → Request s → Except Unit (Text w)
  | .exclusive,.library op h p => .ok (applyOp s op h p)
  | _,_ => .error ()

-- spec: text.mut core.ctx.unsized
def Written (s : Text w) (a : Access) (req : Request s) (t : Text w) :=
  a = .exclusive ∧ ∃ op h p, req = .library op h p ∧
    t.bytes.region = s.bytes.region ∧ t.bytes.offset = s.bytes.offset ∧
    model t = op.result (model s)

-- spec: text.mut core.ctx.unsized
theorem writes (s : Text w) (a : Access) (req : Request s) (t : Text w) :
    update s a req = .ok t ↔ Written s a req t := by
  constructor
  · cases a <;> cases req <;> intro e <;> cases e
    exact ⟨rfl,_,_,_,rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,op,h,p,rfl,r,o,m⟩
    rcases t with ⟨⟨_,_,⟨_,_⟩⟩,_⟩
    simp only [model,ViewText.read] at r o m
    subst_vars
    rfl

-- spec: text.mut core.ctx.unsized
def stage (s : Text w) (a : Access) : Stage (Request s) (Text w) Unit :=
  Stage.ofDecision (update s a) (Written s a) (writes s a)

-- spec: text.mut core.ctx.unsized
theorem cannot (s : Text w) (i : Nat) (b : UInt8) (op : Operation) (q : Request s) :
    update s .exclusive (.byte i b) = .error () ∧
    update s .exclusive (.unproved op) = .error () ∧
    update s .shared q = .error () := by cases q <;> exact ⟨rfl,rfl,rfl⟩

-- spec: text.mut text.str.valid text.str core.ctx.unsized core.check.len
theorem preserved {s t : Text w} {a : Access} {q : Request s}
    (h : update s a q = .ok t) :
    Version s.bytes.content (model t) t.bytes.content ∧
    Valid (model t) ∧ size t.bytes.content = size s.bytes.content := by
  obtain ⟨_,op,safe,pre,_,_,_,m⟩ := (writes ..).mp h
  have same := congrArg List.length m
  have e := same.trans (safe _ s.valid pre).1
  exact ⟨⟨rfl,e⟩,m.symm ▸ (safe _ s.valid pre).2,Fin.ext e⟩

-- spec: text.mut text.str.valid
theorem bad_edit :
    ¬ Safe ⟨fun _ => True,fun xs => xs.set 0 0xff⟩ := by
  intro h
  have invalid := (exact_test [0xff]).mpr (h [0x41] ⟨['A'],rfl⟩ trivial).2
  contradiction

-- spec: text.mut text.str.valid core.ctx.unsized
theorem possible (s : Text w) :
    ∃ req, update s .exclusive req = .ok s := by
  let op : Operation := ⟨fun _ => True,id⟩
  have safe : Safe op := fun _ v _ => ⟨rfl,v⟩
  exact ⟨.library op safe trivial,rfl⟩

end Reference.Validity.ViewEdit
