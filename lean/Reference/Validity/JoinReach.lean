import Reference.Validity.JoinSeparation

/-! These paths come from written control flow, including implicit
effects. A return or diverging call never jumps to a later merge.
A loop head and exit use different sets of complete paths. -/
namespace Reference.Validity.JoinReach
open JoinTarget JoinCover VersionPath

-- spec: elab.join
inductive Destination where
  | join | back | leave | elsewhere
  deriving DecidableEq

-- spec: elab.join
inductive Point where
  | merge | top | exit

-- spec: elab.join
structure Path where
  dest : Destination
  effects : List Write

-- spec: elab.join
inductive Counts : Point → Destination → Prop where
  | jump : Counts .merge .join
  | repeat : Counts .top .back
  | later : Counts .exit .back
  | out : Counts .exit .leave

-- spec: elab.join
def counts : Point → Destination → Bool
  | .merge,.join | .top,.back | .exit,.back | .exit,.leave => true
  | _,_ => false

-- spec: elab.join
theorem counted (pt : Point) (d : Destination) : counts pt d = true ↔ Counts pt d := by
  constructor
  · cases pt <;> cases d <;> intro h <;> first | constructor | cases h
  · intro h; cases h <;> rfl

-- spec: elab.join
def writes (pt : Point) (paths : List Path) :=
  (paths.filter fun path => counts pt path.dest).flatMap Path.effects

-- spec: elab.join
theorem on_path (pt : Point) (paths : List Path) (w : Write) :
    w ∈ writes pt paths ↔ ∃ p ∈ paths, Counts pt p.dest ∧ w ∈ p.effects := by
  simp only [writes,List.mem_flatMap,List.mem_filter,counted,and_assoc]

-- spec: elab.join
def places (order : List Place) (pt : Point) (paths : List Path) :=
  listing order (writes pt paths)

-- spec: elab.join
def Wrote (pt : Point) (paths : List Path) (p : Place) :=
  ∃ path ∈ paths, Counts pt path.dest ∧ ∃ w ∈ path.effects, Target w p

-- spec: elab.join
theorem evidence (pt : Point) (paths : List Path) (p : Place) :
    p ∈ (writes pt paths).map region ↔ Wrote pt paths p := by
  simp only [List.mem_map,on_path,targeted,Wrote]
  constructor
  · rintro ⟨w,⟨path,m,c,h⟩,ok⟩; exact ⟨path,m,c,w,h,ok⟩
  · rintro ⟨path,m,c,w,h,ok⟩; exact ⟨w,⟨path,m,c,h⟩,ok⟩

-- spec: elab.join
theorem listed (order : List Place) (pt : Point) (paths : List Path) (p : Place) :
    p ∈ places order pt paths ↔ p ∈ order ∧ Wrote pt paths p ∧
      ∀ q, Wrote pt paths q → JoinRegion.Covers q p → q = p := by
  simp only [places,JoinCoupling.roots,Root,evidence]

-- spec: elab.join
theorem schedule (order : List Place) (pt : Point) (all : ∀ p, p ∈ xs ↔ p ∈ ys) :
    places order pt xs = places order pt ys := by
  apply JoinCoupling.scheduled
  simp only [on_path,all,implies_true]

-- spec: elab.join
theorem away (order : List Place) (pt : Point) (es : List Write) (xs : List Path) :
    places order pt (⟨.elsewhere,es⟩ :: xs) = places order pt xs := by
  cases pt <;> rfl

-- spec: elab.join
theorem at_exit (paths : List Path) (p : Place) :
    Wrote .exit paths p ↔ Wrote .top paths p ∨
      ∃ path ∈ paths, path.dest = .leave ∧ ∃ w ∈ path.effects, Target w p := by
  constructor
  · rintro ⟨a,m,h,w⟩
    have c := (counted ..).mpr h
    cases g : a.dest <;> rw [g] at c
    · cases c
    · exact .inl ⟨a,m,g.symm ▸ Counts.repeat,w⟩
    · exact .inr ⟨a,m,g,w⟩
    · cases c
  · rintro (⟨a,m,h,w⟩|⟨a,m,h,w⟩)
    · have g : a.dest = .back := by
        have check := (counted ..).mpr h
        cases eq : a.dest <;> rw [eq] at check <;> first | rfl | cases check
      exact ⟨a,m,g.symm ▸ Counts.later,w⟩
    · exact ⟨a,m,h.symm ▸ Counts.out,w⟩

-- spec: elab.join
theorem exits :
    let ws : List Path := [⟨Destination.elsewhere,[⟨0,true,[]⟩]⟩,
      ⟨.back,[⟨0,true,[.field 0 []]⟩]⟩,⟨.leave,[⟨0,true,[.field 1 []]⟩]⟩]
    let order := [JoinCases.root,JoinCases.x,JoinCases.y]
    places order .top ws = [JoinCases.x] ∧ places order .exit ws = [JoinCases.x,JoinCases.y] ∧
      places order .merge ws = [] := ⟨rfl,rfl,rfl⟩

end Reference.Validity.JoinReach
