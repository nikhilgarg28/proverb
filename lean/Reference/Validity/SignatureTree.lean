import Reference.Validity.SignatureCall

/-! Ordinary terms are already resolved, with all written openings
retained as nodes. Elaborate children before their parent. Never visit
inserted syntax again. The equation of a nested opening may disappear
from the expanded term but its checking dependency must remain. -/
namespace Reference.Validity.SignatureTree
open SignatureCall EquationPattern PublishedOpening OpeningRecord

-- spec: logic.unfold.signature logic.unfold.application
inductive Term where
  | plain (e : Expr)
  | app (f x : Term)
  | opening (s : Site) (call : Term)

-- spec: logic.unfold.signature logic.unfold.application
inductive Checked (f : Frame) : Term → Fragment → Prop where
  | plain : Checked f (.plain e) (.plain e)
  | app : Checked f x a → Checked f y b → Checked f (.app x y) (.app a b)
  | opening : Checked f t a → Expands a e os → SignatureCall.Valid f s e o →
      Checked f (.opening s t) (.opened o os)

-- spec: logic.unfold.signature logic.unfold.application
inductive Invalid (f : Frame) : Term → Nat → Prop where
  | fn : Invalid f x k → Invalid f (.app x y) k
  | arg : Checked f x a → Invalid f y k → Invalid f (.app x y) k
  | nested : Invalid f t k → Invalid f (.opening s t) k
  | site : Checked f t a → Expands a e os → (¬ ∃ o, SignatureCall.Valid f s e o) →
      Invalid f (.opening s t) s.location

-- spec: logic.unfold.signature logic.unfold.application
def check (f : Frame) : Term → Except Nat Fragment
  | .plain e => .ok (.plain e)
  | .app x y =>
    match check f x with
    | .error k => .error k
    | .ok a => (check f y).map (.app a)
  | .opening s t =>
    match check f t with
    | .error k => .error k
    | .ok a =>
      let (e,os) := expand a
      match openAt f s e with
      | none => .error s.location
      | some o => .ok (.opened o os)

-- spec: logic.unfold.signature logic.unfold.application
theorem checked (f : Frame) (t : Term) (out : Fragment) :
    check f t = .ok out ↔ Checked f t out := by
  constructor
  · induction t generalizing out with
    | plain =>
      intro h; cases Except.ok.inj h; exact .plain
    | app x y l r =>
      rw [check]
      cases h : check f x with
      | error => intro eq; contradiction
      | ok a =>
        cases k : check f y with
        | error => intro eq; contradiction
        | ok b =>
          intro eq; cases Except.ok.inj eq
          exact .app (l _ h) (r _ k)
    | opening s t ih =>
      rw [check]
      cases h : check f t with
      | error => intro eq; contradiction
      | ok a =>
        dsimp only
        cases ex : expand a with
        | mk e os =>
          dsimp only
          cases op : openAt f s e with
          | none => intro eq; contradiction
          | some o =>
            intro eq; cases Except.ok.inj eq
            exact .opening (ih _ h) ((expanded ..).mp ex) ((opened ..).mp op)
  · intro h
    induction h with
    | plain => rfl
    | app _ _ l r => rw [check,l,r]; rfl
    | opening _ ex yes ih =>
      simp only [check,ih,(expanded ..).mpr ex,(opened ..).mpr yes]

-- spec: logic.unfold.signature logic.unfold.application
theorem denied (f : Frame) (t : Term) (k : Nat) :
    check f t = .error k ↔ Invalid f t k := by
  constructor
  · induction t with
    | plain => intro h; contradiction
    | app x y l r =>
      rw [check]
      cases h : check f x with
      | error => exact fun eq => .fn (l (h.trans eq))
      | ok a =>
        cases g : check f y with
        | error =>
          intro eq; cases Except.error.inj eq
          exact .arg ((checked ..).mp h) (r g)
        | ok => intro eq; contradiction
    | opening s t ih =>
      rw [check]
      cases h : check f t with
      | error => exact fun eq => .nested (ih (h.trans eq))
      | ok a =>
        dsimp only
        cases ex : expand a with
        | mk e os =>
          dsimp only
          cases op : openAt f s e with
          | none =>
            intro eq; cases Except.error.inj eq
            refine .site ((checked ..).mp h) ((expanded ..).mp ex) ?_
            rintro ⟨o,yes⟩
            rw [(opened ..).mpr yes] at op; contradiction
          | some => intro eq; contradiction
  · intro h
    induction h with
    | fn _ ih | nested _ ih => rw [check,ih]
    | arg ok _ ih => rw [check,(checked ..).mpr ok,ih]; rfl
    | @site t a e os s ok ex no =>
      have none : openAt f s e = Option.none := by
        cases h : openAt f s e with
        | none => rfl
        | some o => exact False.elim (no ⟨o,(opened ..).mp h⟩)
      simp only [check,(checked ..).mpr ok,(expanded ..).mpr ex,none]

-- spec: logic.unfold.signature logic.unfold.application
def stage (f : Frame) : Stage Term Fragment Nat :=
  ⟨Checked f,Invalid f,check f,checked f,denied f⟩

-- spec: logic.unfold.signature logic.unfold.dependencies
def sites : Term → List Site
  | .plain _ => []
  | .app x y => sites x ++ sites y
  | .opening s t => sites t ++ [s]

-- spec: logic.unfold.signature logic.unfold.application logic.unfold.dependencies
theorem once (f : Frame) (t : Term) (a : Fragment) (ok : Checked f t a) :
    (expand a).2.map Receipt.id = (sites t).map Site.id := by
  induction ok with
  | plain => rfl
  | app _ _ l r => simp only [sites,expand,List.map_append,l,r]
  | opening _ ex yes ih =>
    rw [(expanded ..).mpr ex] at ih
    have id := (SignatureCall.application _ _ _ _ ((opened ..).mpr yes)).2
    simp only [sites,expand,List.map_append,List.map_cons,List.map_nil,id]
    exact congrArg (· ++ [_]) ih

end Reference.Validity.SignatureTree
