import Reference.Validity.SignatureTree

/-! One position of the declaration. Only the expanded type and
position enter the client's view. Keep receipts for local checking
and invalidation, separated from the visible type. -/
namespace Reference.Validity.SignatureEntry
open SignatureCall SignatureTree OpeningRecord OpeningAudience EquationPattern
open PublishedOpening (Fragment Expands expand)
open VisibleOpening (VisibleTo)

-- spec: logic.unfold.signature
structure Field where
  position : Position
  term : Term

-- spec: logic.unfold.signature logic.unfold.dependencies
structure Entry where
  binding : Binding
  records : List Receipt

-- spec: logic.unfold.signature
inductive Fault where
  | opening (location : Nat)
  | exposure (position : Position)

-- spec: logic.unfold.signature logic.unfold.privacy
def one (a : Audience) (f : Frame) (x : Field) : Except Fault Entry :=
  match check f x.term with
  | .error loc => .error (.opening loc)
  | .ok t =>
    match VisibleOpening.inspect f.policy a t with
    | .error _ => .error (.exposure x.position)
    | .ok published => .ok ⟨⟨x.position,published.signature⟩,(expand t).2⟩

-- spec: logic.unfold.signature logic.unfold.privacy
def Valid (a : Audience) (f : Frame) (x : Field) (y : Entry) :=
  ∃ t, Checked f x.term t ∧ y.binding.position = x.position ∧
    Expands t y.binding.type y.records ∧ VisibleTo f.policy a y.binding.type

-- spec: logic.unfold.signature logic.unfold.privacy
def Rejects (a : Audience) (f : Frame) (x : Field) : Fault → Prop
  | .opening loc => Invalid f x.term loc
  | .exposure p => p = x.position ∧ ∃ t, Checked f x.term t ∧ ¬ VisibleTo f.policy a (expand t).1

-- spec: logic.unfold.signature logic.unfold.privacy
theorem accepted (a : Audience) (f : Frame) (x : Field) (y : Entry) :
    one a f x = .ok y ↔ Valid a f x y := by
  constructor
  · rw [one]
    cases h : check f x.term with
    | error => intro eq; contradiction
    | ok t =>
      dsimp only
      cases r : VisibleOpening.inspect f.policy a t with
      | error => intro eq; contradiction
      | ok published =>
        intro eq
        cases Except.ok.inj eq
        obtain ⟨os,exp,_,safe⟩ := (VisibleOpening.exposed ..).mp r
        refine ⟨t,(checked ..).mp h,rfl,?_,safe⟩
        dsimp only
        rw [(PublishedOpening.expanded ..).mpr exp]
        exact exp
  · rcases y with ⟨⟨p,e⟩,os⟩
    rintro ⟨t,checkT,eq,exp,safe⟩
    change p = x.position at eq
    subst p
    have exposed : VisibleOpening.inspect f.policy a t = .ok ⟨e,e⟩ :=
      (VisibleOpening.exposed ..).mpr ⟨os,exp,rfl,safe⟩
    simp only [one,(checked ..).mpr checkT,exposed,(PublishedOpening.expanded ..).mpr exp]

-- spec: logic.unfold.signature logic.unfold.privacy
theorem rejected (a : Audience) (f : Frame) (x : Field) (e : Fault) :
    one a f x = .error e ↔ Rejects a f x e := by
  rw [one]
  cases h : check f x.term with
  | error loc => cases e <;> simp [Rejects,← checked,← denied,h,eq_comm]
  | ok t =>
    dsimp only
    have eq := VisibleOpening.denied f.policy a t
    cases r : VisibleOpening.inspect f.policy a t with
    | error err =>
      cases err
      have bad := eq.mp r
      cases e <;> simp [Rejects,← checked,← denied,h,bad,eq_comm]
    | ok published =>
      have good : VisibleTo f.policy a (expand t).1 := by
        obtain ⟨_,ex,_,yes⟩ := (VisibleOpening.exposed ..).mp r
        rw [(PublishedOpening.expanded ..).mpr ex]
        exact yes
      cases e <;> simp [Rejects,← checked,← denied,h,good,eq_comm]

-- spec: logic.unfold.signature logic.unfold.privacy
def stage (a : Audience) (f : Frame) : Stage Field Entry Fault :=
  ⟨Valid a f,Rejects a f,one a f,accepted a f,rejected a f⟩

-- spec: logic.unfold.signature logic.unfold.dependencies
theorem recorded (a : Audience) (f : Frame) (x : Field) (y : Entry) (ok : Valid a f x y) :
    y.records.map Receipt.id = (sites x.term).map Site.id := by
  obtain ⟨t,checkedT,_,ex,_⟩ := ok
  have h := once _ _ _ checkedT
  rw [(PublishedOpening.expanded ..).mpr ex] at h
  exact h

-- spec: logic.unfold.signature logic.unfold.open
theorem imported (a : Audience) (f : Frame) (x : Field) (y : Entry)
    (ok : Valid a f x y) (client : Frame) :
    check client (.plain y.binding.type) = .ok (.plain y.binding.type) ∧
      sites (.plain y.binding.type) = [] ∧ VisibleTo f.policy a y.binding.type := by
  obtain ⟨_,_,_,_,safe⟩ := ok
  exact ⟨rfl,rfl,safe⟩

end Reference.Validity.SignatureEntry
