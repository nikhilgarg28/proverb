import Reference.Validity.GenericBody

/-! Preserve all the applicable slots from ordinary trait resolution.
A missing supply stays in its slot, so a visible body cannot win
an ambiguity. Development and release share the same abstract input. -/
namespace Reference.Validity.GenericAccess
open GenericBody OpeningAccess OpeningRecord BodySite

-- spec: logic.unfold.generic logic.unfold.defaults
structure Call where
  env : Environment
  visible : Bool
  coherent : Bool
  candidates : List Candidate

-- spec: logic.unfold.generic logic.unfold.defaults
def input (q : Call) : BodyLookup.Input :=
  ⟨q.visible,q.coherent,q.candidates.map (resolve q.env)⟩

-- spec: logic.unfold.generic logic.unfold.defaults logic.unfold.lookup
theorem unique (q : Call) (r : Request) :
    (input q).candidates = [some r] ↔
      ∃ c, q.candidates = [c] ∧ Selects q.env c r := by
  simp only [input,← resolved]
  cases q.candidates with
  | nil => simp
  | cons c cs => cases cs <;> simp

-- spec: logic.unfold.generic
inductive Build where
  | development
  | release (actual : Receiver)

-- spec: logic.unfold.generic
def place (p : Place) : Build → Place
  | .development => p
  | .release r => .release p r

-- spec: logic.unfold.generic logic.unfold.defaults
def check (p : Place) (b : Build) (q : Call) :=
  atPath (place p b) ⟨.original,input q⟩

-- spec: logic.unfold.generic logic.unfold.defaults
def Valid (p : Place) (q : Call) (o : Receipt) :=
  q.visible = true ∧ q.coherent = true ∧
    ∃ c a r, q.candidates = [c] ∧ Declared p a ∧ Selects q.env c r ∧ OpeningRecord.Valid a r o

-- spec: logic.unfold.generic logic.unfold.lookup
theorem same (p : Place) (q : Call) (b : Build) :
    check p b q = check p .development q := by
  cases b <;> rfl

-- spec: logic.unfold.generic logic.unfold.defaults logic.unfold.lookup
theorem accepted (p : Place) (q : Call) (b : Build) (o : Receipt) :
    check p b q = .ok o ↔ Valid p q o := by
  rw [same,check,opened]
  constructor
  · rintro ⟨a,decl,r,⟨visible,coherent,slot,_⟩,ok⟩
    obtain ⟨c,one,selected⟩ := (unique q r).mp slot
    exact ⟨visible,coherent,c,a,r,one,decl,selected,ok⟩
  · rintro ⟨visible,coherent,c,a,r,one,decl,selected,ok⟩
    exact ⟨a,decl,r,⟨visible,coherent,(unique q r).mpr ⟨c,one,selected⟩,ok.1⟩,ok⟩

-- spec: logic.unfold.generic logic.unfold.defaults
theorem rejected (p : Place) (q : Call) (b : Build) (e : Unit) :
    check p b q = .error e ↔ ¬ ∃ o, Valid p q o := by
  cases e
  simp only [← accepted _ _ b]
  cases check p b q <;> simp

-- spec: logic.unfold.generic logic.unfold.defaults
def stage (p : Place) (b : Build) : Stage Call Receipt Unit :=
  ⟨Valid p,fun q _ => ¬ ∃ o, Valid p q o,check p b,
    fun q => accepted p q b,fun q => rejected p q b⟩

-- spec: logic.unfold.generic logic.unfold.defaults
theorem opaque_slot (p : Place) (b : Build) (q : Call) (c : Candidate)
    (no : resolve q.env c = none) (present : c ∈ q.candidates) :
    check p b q = .error () := by
  apply (rejected ..).mpr
  rintro ⟨_,_,_,d,_,r,eq,_,selected,_⟩
  rw [eq,List.mem_singleton] at present
  cases present
  rw [(resolved ..).mpr selected] at no
  contradiction

-- spec: logic.unfold.defaults logic.unfold.generic
theorem no_default (p : Place) (b : Build) (q : Call) (c : Candidate)
    (present : c ∈ q.candidates)
    (blocked : c.origin = .evidence ∨ ∃ k, c.origin = .inherited k) :
    check p b q = .error () := by
  apply opaque_slot p b q c _ present
  rcases c with ⟨key,src,body⟩
  dsimp at blocked
  rcases blocked with rfl|⟨k,rfl⟩ <;> rfl

-- spec: logic.unfold.generic logic.unfold.lookup
theorem arguments (p : Place) (q : Call) (b : Build) (o : Receipt)
    (ok : check p b q = .ok o) :
    ∃ c t i, q.candidates = [c] ∧ c.checked = some i ∧ DefaultAccess.Supplies c.origin t ∧
      Established q.env i ∧ o.id = c.key ∧ o.version = i.code.version ∧
      ∀ a, EquationPattern.fill a (EquationPattern.head i.code.arity c.key) =
        o.equation.left → a = i.args := by
  obtain ⟨_,_,c,w,_,one,_,⟨t,i,origin,body,ready,rfl⟩,proof⟩ := (accepted ..).mp ok
  exact ⟨c,t,i,one,body,origin,ready,proof.2.2.1,proof.2.2.2.1,
    captured w (request c.key t i) o proof⟩

-- spec: logic.unfold.defaults logic.unfold.helpers
theorem wrapper (p : Place) (b : Build) (q nested : Call) (o : Receipt)
    (ok : check p b q = .ok o) (f a : EquationPattern.Expr)
    (call : o.equation.right = .app f a) (c : Candidate) (d : Nat)
    (present : c ∈ nested.candidates) (inherited : c.origin = .inherited d) :
    ScopeReduction.reduce (.call f a) = none ∧ check p b nested = .error () :=
  ⟨(one_layer (place p b) ⟨.original,input q⟩ o f a ok call).2,
    no_default p b nested c present (.inr ⟨d,inherited⟩)⟩

-- spec: logic.unfold.defaults logic.unfold.generic
theorem abstract_self (d : DefaultBody.Declaration) (b : Build) (q : Call)
    (members : ∀ c ∈ q.candidates, ∀ h, c.origin ≠ .free h) :
    check (.traitDefault d.home) b q = .error () := by
  apply (rejected ..).mpr
  rintro ⟨_,_,_,c,a,r,one,decl,⟨t,i,src,_,_,rfl⟩,_,perm,_⟩
  cases decl
  have notFree := members c (by rw [one]; exact .head _)
  generalize eq : c.origin = s at src notFree
  cases src with
  | free => exact notFree _ rfl
  | member =>
    rcases perm.2 with h|⟨_,_,h⟩ <;> contradiction

-- spec: logic.unfold.defaults logic.unfold.generic
theorem ambiguity (p : Place) (b : Build) (q : Call) (x y : Candidate) (cs : List Candidate)
    (many : q.candidates = x :: y :: cs) : check p b q = .error () := by
  apply (rejected ..).mpr
  rintro ⟨_,_,_,_,_,_,one,_⟩
  simp [many] at one

end Reference.Validity.GenericAccess
