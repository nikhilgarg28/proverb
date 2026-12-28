import Reference.Validity.AliasBody

/-! The rest of the lexical block supplies the body of a call. A control event carries resolved scope information. It does not perform a place use. The list following the first crossing is outside the body. -/
namespace Reference.Validity.AliasProgram
open AliasBody BundleExtent BundleExit

variable {V : Type}

-- spec: values.alias values.alias.meaning
inductive Item (V : Type) where
  | instruction (l : Line V)
  | control (e : Event)

-- spec: values.alias values.alias.meaning
def stamp : Item V → Event
  | .control e => e
  | .instruction _ => .other

-- spec: values.alias values.alias.meaning
def code : Item V → Option (Line V)
  | .control _ => none
  | .instruction l => some l

-- spec: values.alias values.alias.meaning
structure Cut (V : Type) where
  lines : List (Line V)
  plan : Plan
  tail : List (Item V)

variable (key block : Nat)

-- spec: values.alias values.alias.meaning
def split (items : List (Item V)) : Cut V :=
  let p := schedule key (.block block) (items.map stamp)
  let n := p.span.live.length
  ⟨(items.take n).filterMap code,p,items.drop (n + (if p.span.boundary.isSome then 1 else 0))⟩

-- spec: values.alias values.alias.meaning
def Exact (items : List (Item V)) (cut : Cut V) :=
  Correct key (.block block) (items.map stamp) cut.plan ∧
  ∃ pre, cut.lines = pre.filterMap code ∧ cut.plan.span.live = pre.map stamp ∧
    match cut.plan.span.boundary with
    | none => items = pre ∧ cut.tail = []
    | some e => items = pre ++ .control e :: cut.tail

-- spec: values.alias values.alias.meaning
theorem separate (pre : List (Item V)) (h : Stays (.block block) (pre.map stamp))
    (e : Event) (x : Crosses (.block block) e) (tail : List (Item V)) :
    split key block (pre ++ .control e :: tail) =
      ⟨pre.filterMap code,⟨⟨pre.map stamp,some e,tail.map stamp⟩,finish key (some e)⟩,tail⟩ := by
  have hs := (Stage.accepts ..).mp (first key _ _ (tail.map stamp) h x)
  rw [split,List.map_append,List.map_cons,stamp,(planned ..).mpr hs]
  simp

-- spec: values.alias values.alias.meaning
theorem pending (pre : List (Item V)) (h : Stays (.block block) (pre.map stamp)) :
    split key block pre = ⟨pre.filterMap code,⟨⟨pre.map stamp,none,[]⟩,.pending⟩,[]⟩ := by
  have hs := (Stage.accepts ..).mp ((before key _ _).mpr h)
  rw [split,(planned ..).mpr hs]
  simp

-- spec: values.alias values.alias.meaning
theorem partitioned (items : List (Item V)) :
    Exact key block items (split key block items) := by
  have hc := (planned key (.block block) (items.map stamp) _).mp rfl
  refine ⟨hc,items.take (split key block items).plan.span.live.length,rfl,?_⟩
  generalize h : schedule key (.block block) (items.map stamp) = p at hc
  unfold split
  simp only [h,List.map_take]
  have e := hc.1.2
  cases eq : p.span.boundary with
  | none =>
    rw [eq] at e
    simp [← e.1,← List.map_take]
  | some last =>
    rw [eq] at e
    obtain ⟨cross,parts⟩ := e
    obtain ⟨ys,zs,h1,h2,h3⟩ := List.map_eq_append_iff.mp parts
    cases zs with
    | nil => simp at h3
    | cons a zs =>
      have head := (List.cons.inj h3).1
      cases a with
      | instruction l => rw [← head] at cross; exact (show False from cross).elim
      | control e =>
        change e = last at head
        subst e
        rw [h1,← h2]
        simp

-- spec: values.alias values.alias.meaning
theorem unique (items : List (Item V)) (cut : Cut V) :
    split key block items = cut ↔ Exact key block items cut := by
  constructor
  · rintro rfl; exact partitioned ..
  · rcases cut with ⟨ls,⟨⟨es,edge,rest⟩,out⟩,tail⟩
    rintro ⟨hp,pre,rfl,rfl,h⟩
    have q := hp.1.1
    cases edge with
    | none =>
      obtain ⟨rfl,rfl⟩ := h
      rw [pending key block items q]
      have e := hp.1.2.2
      have r := hp.2
      cases out <;> simp_all [Ends,Needed]
    | some e =>
      subst items
      have u := hp.1.2.1
      have r := (ended ..).mpr hp.2
      have t := hp.1.2.2
      rw [separate key block _ q e u]
      simp [stamp] at t
      simp [r,t]

-- spec: values.alias values.alias.meaning
def stage (V : Type) : Stage (List (Item V)) (Cut V) Unit where
  valid := Exact key block
  check items := .ok (split key block items)
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,unique]
  errors _ _ := by simp

end Reference.Validity.AliasProgram
