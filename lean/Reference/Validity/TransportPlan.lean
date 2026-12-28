import Reference.Validity.TransportStep

/-! Consecutive checked replacements at resolved positions. The source
program's choice of positions is separate from this judgment. -/
namespace Reference.Validity.TransportPlan
open Reference.Validity.TransportStep
variable {I V : Type} (val : I → V)

-- spec: logic.transport logic.eq.replace
inductive Via : List (Request val) → List I → List I → Prop where
  | done : Via [] xs xs
  | next : Valid val q xs mid → Via qs mid ys → Via (q :: qs) xs ys

-- spec: logic.transport logic.eq.replace
theorem equivalent {qs : List (Request val)} {xs ys : List I} (path : Via val qs xs ys) :
    xs.length = ys.length ∧ xs.map val = ys.map val := by
  induction path with
  | done => exact ⟨rfl,rfl⟩
  | next h _ ih =>
    obtain ⟨len,eq⟩ := sound val _ h
    exact ⟨len.trans ih.1,eq.trans ih.2⟩

-- spec: logic.transport
theorem family {qs : List (Request val)} {xs ys : List I} (path : Via val qs xs ys)
    (F : List V → Type) (x : F (xs.map val)) : ∃ y : F (ys.map val), HEq x y := by
  rw [← (equivalent val path).2]
  exact ⟨x,HEq.rfl⟩

variable [DecidableEq I]

-- spec: logic.transport logic.eq.replace
def run : List (Request val) → List I → Except Unit (List I)
  | [], xs => .ok xs
  | q :: qs, xs =>
    match applyAt val q xs with
    | .ok mid => run qs mid
    | .error _ => .error ()

-- spec: logic.transport logic.eq.replace
theorem executed (qs : List (Request val)) (xs ys : List I) :
    run val qs xs = .ok ys ↔ Via val qs xs ys := by
  induction qs generalizing xs with
  | nil =>
    constructor
    · intro h; obtain rfl := Except.ok.inj h; exact .done
    · intro h; cases h; rfl
  | cons q qs ih =>
    constructor
    · rw [run]
      cases h : applyAt val q xs with
      | error => simp
      | ok mid => exact fun path => .next ((applied ..).mp h) ((ih mid).mp path)
    · intro path
      cases path with
      | next head tail => rw [run,(applied ..).mpr head]; exact (ih _).mpr tail

-- spec: logic.transport
def stage (qs : List (Request val)) : Stage (List I) (List I) Unit :=
  Stage.ofDecision (run val qs) (Via val qs) (executed val qs)

-- spec: logic.transport
theorem unwritten (xs ys : List I) :
    run val [] xs = .ok ys ↔ xs = ys := by simp [run]

-- spec: logic.transport
def requireType (qs : List (Request val)) (xs target : List I) : Except Unit (List I) :=
  match run val qs xs with
  | .error _ => .error ()
  | .ok ys => if ys = target then .ok ys else .error ()

-- spec: logic.transport
theorem required (qs : List (Request val)) (xs target ys : List I) :
    requireType val qs xs target = .ok ys ↔ Via val qs xs ys ∧ ys = target := by
  rw [← executed,requireType]
  cases run val qs xs with
  | error => simp
  | ok actual =>
    change (if actual = target then Except.ok actual else Except.error ()) = .ok ys ↔ _
    split
    · rename_i same
      exact ⟨fun h => ⟨h,(Except.ok.inj h).symm.trans same⟩,fun h => h.1⟩
    · rename_i different
      exact iff_of_false (fun h => nomatch h)
        (fun h => different ((Except.ok.inj h.1).trans h.2))

-- spec: logic.transport
def targetStage (qs : List (Request val)) (target : List I) : Stage (List I) (List I) Unit :=
  Stage.ofDecision (fun xs => requireType val qs xs target) (fun xs ys => Via val qs xs ys ∧ ys = target)
    (fun xs => required val qs xs target)

variable {H R : Type}

/-- The head contains everything outside the immediate logical argument
list, including any nested types. The payload can be linear. -/
-- spec: logic.transport
structure Item (H I R : Type) where
  head : H
  args : List I
  payload : R

-- spec: logic.transport
def move (qs : List (Request val)) :
    Option (Item H I R) → Except Unit (Option (Item H I R) × Item H I R)
  | none => .error ()
  | some src =>
    match run val qs src.args with
    | .error _ => .error ()
    | .ok ys => .ok (none,{src with args := ys})

-- spec: logic.transport
def Moved (qs : List (Request val)) (src : Option (Item H I R))
    (out : Option (Item H I R) × Item H I R) : Prop :=
  ∃ x, src = some x ∧ out.1 = none ∧ out.2.head = x.head ∧
    out.2.payload = x.payload ∧ Via val qs x.args out.2.args

-- spec: logic.transport
theorem moved (qs : List (Request val)) (src : Option (Item H I R))
    (out : Option (Item H I R) × Item H I R) : move val qs src = .ok out ↔ Moved val qs src out := by
  constructor
  · cases src with
    | none => simp [move]
    | some x =>
      rw [move]
      cases h : run val qs x.args with
      | error => simp
      | ok ys =>
        intro ok
        obtain rfl := Except.ok.inj ok
        exact ⟨x,rfl,rfl,rfl,rfl,(executed ..).mp h⟩
  · rcases out with ⟨remaining,h,ys,value⟩
    rintro ⟨x,rfl,left,head,payload,path⟩
    dsimp at left head payload path
    subst remaining h value
    rw [move,(executed ..).mpr path]

-- spec: logic.transport
def moveStage (H R : Type) (qs : List (Request val)) :
    Stage (Option (Item H I R)) (Option (Item H I R) × Item H I R) Unit :=
  Stage.ofDecision (move val qs) (Moved val qs) (moved val qs)

-- spec: logic.transport
theorem consumed (qs other : List (Request val)) (x : Item H I R) (out)
    (ok : move val qs (some x) = .ok out) :
    out.2.head = x.head ∧ out.2.args.map val = x.args.map val ∧
    move val other out.1 = .error () := by
  obtain ⟨y,same,empty,head,_,path⟩ := (moved ..).mp ok
  obtain rfl := Option.some.inj same
  exact ⟨head,(equivalent val path).2.symm,by rw [empty,move]⟩

-- spec: logic.transport
theorem erased (qs : List (Request val)) (x : Item H I R) (out)
    (ok : move val qs (some x) = .ok out) :
    (out.1.map Item.payload,out.2.payload) = (none,x.payload) := by
  obtain ⟨y,same,empty,_,payload,_⟩ := (moved ..).mp ok
  obtain rfl := Option.some.inj same
  rw [empty,payload]
  rfl

end Reference.Validity.TransportPlan
