import Reference.Validity.TextPoint
import Reference.Validity.ViewRange

/-! Elaboration of text ranges consumes evidence for the written
positions. Only address adjustment and length subtraction survive in
the runtime plan. Projection of the byte model is a separate judgment. -/
namespace Reference.Validity.TextInterval
open TextPoint ViewDecode ViewRange

-- spec: text.slice
structure Bounds where
  left : Option Nat
  right : Option Nat

-- spec: text.slice
def endpoints (xs : List UInt8) (r : Bounds) : Span :=
  ⟨r.left.getD 0,r.right.getD xs.length⟩

-- spec: text.slice text.boundary
def Legal (xs : List UInt8) (r : Span) : Prop :=
  r.lo ≤ r.hi ∧ r.hi ≤ xs.length ∧ Boundary xs r.lo ∧ Boundary xs r.hi

-- spec: text.slice text.boundary
def Written (xs : List UInt8) (r : Bounds) : Prop :=
  (∀ a, r.left = some a → Boundary xs a) ∧
  (∀ b, r.right = some b → Boundary xs b) ∧
  (∀ a b, r.left = some a → r.right = some b → a ≤ b)

-- spec: text.slice text.boundary
theorem obligations {xs : List UInt8} (v : Valid xs) (r : Bounds) :
    Written xs r ↔ Legal xs (endpoints xs r) := by
  have e := ends v
  rcases r with ⟨_|a,_|b⟩ <;> simp [Written,Legal,endpoints,e.1,e.2]
  · exact fun h => (bounded h).1
  · exact fun h => (bounded h).1
  · exact ⟨fun ⟨ha,hb,le⟩ => ⟨le,(bounded hb).1,ha,hb⟩,
      fun ⟨le,_,ha,hb⟩ => ⟨ha,hb,le⟩⟩

-- spec: text.slice text.boundary text.str.valid
theorem valid {xs : List UInt8} {r : Span} (h : Legal xs r) :
    Valid (part xs r) := by
  obtain ⟨a,e⟩ := (bounded h.2.2.1).2.1
  apply after a
  have pref : xs.take r.lo = (xs.take r.hi).take r.lo := by
    rw [List.take_take,Nat.min_eq_left h.1]
  rw [e,pref,part,List.take_append_drop]
  exact (bounded h.2.2.2).2.1

-- spec: text.slice ops.split
structure Plan where
  region : Nat
  offset : Nat
  count : Nat

-- spec: text.slice ops.split
def emit (b : ViewText.Bytes w) (r : Span) : Plan :=
  ⟨b.region,b.offset + r.lo,r.hi - r.lo⟩

-- spec: text.slice ops.split
inductive Request (xs : List UInt8) where
  | index (i : Nat)
  | missing (r : Bounds)
  | range (r : Bounds) (h : Written xs r)

-- spec: text.slice ops.split
def lower (s : ViewText.Text w) : Request (ViewText.model s) → Except Unit Plan
  | .index _ | .missing _ => .error ()
  | .range r _ => .ok (emit s.bytes (endpoints (ViewText.model s) r))

-- spec: text.slice ops.split
def Approved (s : ViewText.Text w) (q : Request (ViewText.model s)) (p : Plan) :=
  ∃ r h, q = .range r h ∧
    let t := endpoints (ViewText.model s) r
    Legal (ViewText.model s) t ∧ p.region = s.bytes.region ∧
    p.offset = s.bytes.offset + t.lo ∧ p.count = t.hi - t.lo

-- spec: text.slice ops.split
theorem lowered (s : ViewText.Text w) (q : Request (ViewText.model s)) (p : Plan) :
    lower s q = .ok p ↔ Approved s q p := by
  constructor
  · cases q with
    | index | missing => intro h; cases h
    | range r h =>
      intro e; cases e
      exact ⟨r,h,rfl,(obligations s.valid r).mp h,rfl,rfl,rfl⟩
  · rintro ⟨r,h,rfl,_,addr,off,len⟩
    cases p
    simp only at addr off len
    subst_vars
    rfl

-- spec: text.slice ops.split
def stage (s : ViewText.Text w) : Stage (Request (ViewText.model s)) Plan Unit :=
  Stage.ofDecision (lower s) (Approved s) (lowered s)

-- spec: text.slice ops.split
theorem required (s : ViewText.Text w) (r : Bounds) (i : Nat) :
    lower s (.missing r) = .error () ∧ lower s (.index i) = .error () ∧
    ViewOrigin.run .text (.parameter .shared) .bytes = .ok .shared ∧
    ViewOrigin.run .slice (.hold .shared) .project = .ok .shared :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: text.slice text.str.valid
def view (s : ViewText.Text w) (r : Span) (h : Legal (ViewText.model s) r) :
    ViewText.Text w :=
  let d := distance s.bytes.content r ⟨h.1,h.2.1⟩
  ⟨⟨s.bytes.region,s.bytes.offset+r.lo,
    ⟨part (ViewText.model s) r,Nat.lt_of_le_of_lt d.2.1 d.2.2⟩⟩,valid h⟩

-- spec: text.slice ops.split text.str.valid
theorem result (s : ViewText.Text w) (r : Bounds) (h : Written (ViewText.model s) r) :
    let t := endpoints (ViewText.model s) r
    ∃ u : ViewText.Text w, lower s (.range r h) =
      .ok ⟨u.bytes.region,u.bytes.offset,(ViewText.model u).length⟩ ∧
      ViewText.model u = part (ViewText.model s) t ∧ Valid (ViewText.model u) := by
  intro t
  have ok := (obligations s.valid r).mp h
  let u := view s t ok
  have e : (ViewText.model u).length = t.hi - t.lo :=
    (distance s.bytes.content t ⟨ok.1,ok.2.1⟩).1
  exact ⟨u,by rw [e]; rfl,rfl,u.valid⟩

end Reference.Validity.TextInterval
