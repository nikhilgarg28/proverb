import Reference.Validity.SignatureEntry

/-! The signature spine is in binding order from ordinary declaration
formation. Result binders are available to postconditions. A proof of
a postcondition is never an assumption for another postcondition. -/
namespace Reference.Validity.SignatureFields
open SignatureEntry SignatureCall OpeningAudience

-- spec: logic.unfold.signature
def introduced (b : Binding) : List Binding :=
  match b.position with
  | .parameter _ | .proofParameter _ | .need _ | .output _ => [b]
  | .logicalResult | .gives => []

-- spec: logic.unfold.signature
def next (f : Frame) (b : Binding) : Frame :=
  {f with earlier := f.earlier ++ introduced b}

-- spec: logic.unfold.signature
inductive Scoped (a : Audience) : Frame → List Field → List Entry → Prop where
  | nil : Scoped a f [] []
  | cons : SignatureEntry.Valid a f x y → Scoped a (next f y.binding) xs ys →
      Scoped a f (x :: xs) (y :: ys)

-- spec: logic.unfold.signature
inductive Failed (a : Audience) : Frame → List Field → Fault → Prop where
  | here : Rejects a f x e → Failed a f (x :: xs) e
  | later : SignatureEntry.Valid a f x y → Failed a (next f y.binding) xs e →
      Failed a f (x :: xs) e

-- spec: logic.unfold.signature
def scan (a : Audience) (f : Frame) : List Field → Except Fault (List Entry)
  | [] => .ok []
  | x :: xs =>
    match one a f x with
    | .error e => .error e
    | .ok y => (scan a (next f y.binding) xs).map (y :: ·)

-- spec: logic.unfold.signature
theorem accepted (a : Audience) (f : Frame) (xs : List Field) (ys : List Entry) :
    scan a f xs = .ok ys ↔ Scoped a f xs ys := by
  constructor
  · induction xs generalizing f ys with
    | nil => intro eq; cases Except.ok.inj eq; exact .nil
    | cons x xs ih =>
      rw [scan]
      cases h : one a f x with
      | error => intro eq; contradiction
      | ok y =>
        dsimp only
        cases g : scan a (next f y.binding) xs with
        | error => intro eq; contradiction
        | ok zs =>
          intro eq; cases Except.ok.inj eq
          exact .cons ((SignatureEntry.accepted ..).mp h) (ih _ _ g)
  · intro h
    induction h with
    | nil => rfl
    | cons ok _ ih => rw [scan,(SignatureEntry.accepted ..).mpr ok]; dsimp only; rw [ih]; rfl

-- spec: logic.unfold.signature
theorem rejected (a : Audience) (f : Frame) (xs : List Field) (e : Fault) :
    scan a f xs = .error e ↔ Failed a f xs e := by
  constructor
  · induction xs generalizing f with
    | nil => intro eq; contradiction
    | cons x xs ih =>
      rw [scan]
      cases h : one a f x with
      | error => intro eq; cases Except.error.inj eq; exact .here ((SignatureEntry.rejected ..).mp h)
      | ok y =>
        dsimp only
        cases g : scan a (next f y.binding) xs with
        | error =>
          intro eq; cases Except.error.inj eq
          exact .later ((SignatureEntry.accepted ..).mp h) (ih _ g)
        | ok => intro eq; contradiction
  · intro h
    induction h with
    | here fail => rw [scan,(SignatureEntry.rejected ..).mpr fail]
    | later ok _ ih => rw [scan,(SignatureEntry.accepted ..).mpr ok]; dsimp only; rw [ih]; rfl

-- spec: logic.unfold.signature
def stage (a : Audience) (f : Frame) : Stage (List Field) (List Entry) Fault :=
  ⟨Scoped a f,Failed a f,scan a f,accepted a f,rejected a f⟩

-- spec: logic.unfold.signature
theorem cut (a : Audience) (f : Frame) (xs : List Field) (x : Field) (zs : List Field)
    (out : List Entry) (ok : Scoped a f (xs ++ x :: zs) out) :
    ∃ pre y post, out = pre ++ y :: post ∧ pre.length = xs.length ∧ Scoped a f xs pre ∧
      SignatureEntry.Valid a {f with earlier := f.earlier ++ pre.flatMap (fun e => introduced e.binding)} x y := by
  induction xs generalizing f out with
  | nil =>
    cases ok with
    | cons head => exact ⟨[],_,_,rfl,rfl,.nil,by simpa using head⟩
  | cons u us ih =>
    cases ok with
    | @cons _ _ v _ _ head tail =>
      obtain ⟨pre,y,post,rfl,len,prior,valid⟩ := ih _ _ tail
      exact ⟨v :: pre,y,post,rfl,by simp [len],.cons head prior,
        by simpa [next,List.append_assoc] using valid⟩

-- spec: logic.unfold.signature logic.unfold.dependencies
theorem ids (a : Audience) (f : Frame) (xs : List Field) (ys : List Entry)
    (ok : Scoped a f xs ys) :
    ys.flatMap (fun y => y.records.map OpeningRecord.Receipt.id) =
      xs.flatMap (fun x => (SignatureTree.sites x.term).map Site.id) := by
  induction ok with
  | nil => rfl
  | cons head _ ih => simp only [List.flatMap_cons,recorded _ _ _ _ head,ih]

-- spec: logic.unfold.signature
theorem introduced_iff (b : Binding) :
    introduced b = if b.position = .gives ∨ b.position = .logicalResult then [] else [b] := by
  rcases b with ⟨p,t⟩
  cases p <;> simp [introduced]

end Reference.Validity.SignatureFields
