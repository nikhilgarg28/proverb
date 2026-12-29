import Reference.Validity.KeptProofInit

/-! An action concerns one resolved binding. Its saved versions are an
immutable record of its last proof, separate from the current store.
Resolution supplies writes to other places (including shadowing names)
and the ordinary proof sources of assignments. -/
namespace Reference.Validity.KeptProofWalk
open KeptProofSupply VersionRead VersionPath JoinFactFresh

-- spec: logic.kept logic.version
structure Frame where
  now : Versions
  saved : Versions

-- spec: logic.kept
inductive Action where
  | write (w : Place)
  | refresh (e : Evidence)
  | useCurrent

variable (p : Fact)

-- spec: logic.kept
inductive Step : Frame → Action → Frame → Prop where
  | write : Written w s.now v → Step s (.write w) ⟨v,s.saved⟩
  | refresh : Valid p s.now e (read s.now p) → Step s (.refresh e) ⟨s.now,s.now⟩
  | use : read s.saved p = read s.now p → Step s .useCurrent s

-- spec: logic.kept
def act (s : Frame) : Action → Except Error Frame
  | .write w => .ok ⟨write w s.now,s.saved⟩
  | .refresh e => do
    let _ ← assign p s.now e
    return ⟨s.now,s.now⟩
  | .useCurrent =>
    if read s.saved p = read s.now p then .ok s else .error .typeMismatch

-- spec: logic.kept
theorem acted (s : Frame) (a : Action) (t : Frame) :
    act p s a = .ok t ↔ Step p s a t := by
  constructor
  · cases a with
    | write =>
      rw [act,Except.ok.injEq]
      rintro rfl; exact .write ((written ..).mp rfl)
    | refresh e =>
      simp only [act,bind_ok,assigned,pure,Except.pure,Except.ok.injEq]
      rintro ⟨_,⟨h,sup,rfl⟩,rfl⟩
      exact .refresh ⟨h,sup,rfl⟩
    | useCurrent =>
      rw [act,guard_success,Except.ok.injEq]
      rintro ⟨h,rfl⟩; exact .use h
  · intro h
    cases h with
    | write ok => rw [act,(written ..).mpr ok]
    | refresh ok => rw [act,(assigned ..).mpr ok]; rfl
    | use ok => rw [act,ite_eq_left ok]

-- spec: logic.kept
def stage (s : Frame) := Stage.ofDecision (act p s) (Step p s) (acted p s)

-- spec: logic.kept
inductive Trace : Frame → List Action → Frame → Prop where
  | nil : Trace s [] s
  | cons : Step p s a u → Trace u xs t → Trace s (a :: xs) t

-- spec: logic.kept
def walk (s : Frame) : List Action → Except Error Frame
  | [] => .ok s
  | a :: xs => act p s a >>= fun u => walk u xs

-- spec: logic.kept
theorem walked (s : Frame) (xs : List Action) (t : Frame) :
    walk p s xs = .ok t ↔ Trace p s xs t := by
  induction xs generalizing s with
  | nil =>
    rw [walk,Except.ok.injEq]
    exact ⟨by rintro rfl; exact .nil,by intro h; cases h; rfl⟩
  | cons a xs ih =>
    simp only [walk,bind_ok,acted,ih]
    exact ⟨fun ⟨_,h,r⟩ => .cons h r,by intro h; cases h; exact ⟨_,by assumption,by assumption⟩⟩

-- spec: logic.kept
def path (s : Frame) := Stage.ofDecision (walk p s) (Trace p s) (walked p s)

-- spec: logic.kept
theorem split (s : Frame) (xs ys : List Action) :
    walk p s (xs ++ ys) = (walk p s xs >>= fun u => walk p u ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,walk,walk]
    cases act p s a with
    | error => rfl
    | ok u => exact ih u

end Reference.Validity.KeptProofWalk
