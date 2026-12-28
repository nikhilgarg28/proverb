import Reference.Validity.Traversal

/-! The visibility boundary at a site inside a runtime closure. Names
are resolved identities. Ordinary type, place and proof judgments give
each capture its source reads and the identity introduced in the body.
A derived fact can use many premises at definition time. Those premises
are not thereby brought into the body. A typed capture can likewise
require several component places. -/
namespace Reference.Validity.CaptureScope

-- spec: fn.capture.all
inductive Local where
  | runtime (i : Nat)
  | logical (i : Nat)
  | permission (i : Nat)
  | fact (i : Nat)
  deriving DecidableEq

-- spec: fn.capture.all
inductive Global where
  | item (i : Nat)
  | generic (i : Nat)
  | key (i : Nat)
  deriving DecidableEq

-- spec: fn.capture.all
structure World where
  locals : List Local
  globals : List Global

-- spec: fn.capture.all
inductive Import where
  | direct (source : Local)
  | typed (providers : List Local) (id : Nat)
  | proof (premises : List Local) (id : Nat)

-- spec: fn.capture.all
def reads : Import → List Local
  | .direct a => [a]
  | .typed ps _ | .proof ps _ => ps

-- spec: fn.capture.all
def exportAs : Import → Local
  | .direct a => a
  | .typed _ n => .permission n
  | .proof _ n => .fact n

-- spec: fn.capture.all
inductive Contributes : Import → List Local → Local → Prop where
  | direct : Contributes (.direct a) [a] a
  | typed : Contributes (.typed ps i) ps (.permission i)
  | proof : Contributes (.proof ps i) ps (.fact i)

-- spec: fn.capture.all
theorem contributes (c : Import) (ps : List Local) (a : Local) :
    reads c = ps ∧ exportAs c = a ↔ Contributes c ps a := by
  constructor
  · rintro ⟨rfl,rfl⟩; cases c <;> constructor
  · intro h; cases h <;> exact ⟨rfl,rfl⟩

-- spec: fn.capture.all fn.closure.needs.method
structure Layer where
  captures : Option (List Import)
  parameters : List Local
  method : List Local
  needs : List Nat
  introduced : World

-- spec: fn.capture.all
def source (l : Layer) := l.captures.getD []

-- spec: fn.capture.all
def contains (xs : List Local) (a : Local) := xs.any (fun b => decide (a = b))

-- spec: fn.capture.all
theorem present (xs : List Local) (a : Local) : contains xs a = true ↔ a ∈ xs := by
  simp only [contains,List.any_eq_true,decide_eq_true_eq]
  exact ⟨by rintro ⟨b,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩

-- spec: fn.capture.all fn.closure.needs.method
def body (s : World) (l : Layer) : World :=
  ⟨(source l).map exportAs ++ l.parameters ++ l.method ++
    l.needs.map Local.permission ++ l.introduced.locals,
    s.globals ++ l.introduced.globals⟩

-- spec: fn.capture.all
inductive Origin (l : Layer) : Local → Prop where
  | entry : a ∈ source l → Origin l (exportAs a)
  | parameter : a ∈ l.parameters → Origin l a
  | method : a ∈ l.method → Origin l a
  | contract : i ∈ l.needs → Origin l (.permission i)
  | introduced : a ∈ l.introduced.locals → Origin l a

-- spec: fn.capture.all fn.closure.needs.method
theorem only (s : World) (l : Layer) (a : Local) :
    a ∈ (body s l).locals ↔ Origin l a := by
  simp only [body,List.mem_append,List.mem_map]
  constructor
  · rintro ((((⟨_,m,rfl⟩|p)|h)|⟨_,e,rfl⟩)|n)
    · exact .entry m
    · exact .parameter p
    · exact .method h
    · exact .contract e
    · exact .introduced n
  · intro e; cases e with
    | entry m => exact .inl (.inl (.inl (.inl ⟨_,m,rfl⟩)))
    | parameter p => exact .inl (.inl (.inl (.inr p)))
    | method m => exact .inl (.inl (.inr m))
    | contract h => exact .inl (.inr ⟨_,h,rfl⟩)
    | introduced n => exact .inr n

-- spec: fn.capture.all
theorem unlisted (s : World) (l : Layer) (g : Global) :
    g ∈ (body s l).globals ↔ g ∈ s.globals ∨ g ∈ l.introduced.globals :=
  List.mem_append

-- spec: fn.capture.all
def Allowed (s : World) (l : Layer) :=
  ∀ c ∈ source l, ∀ a ∈ reads c, a ∈ s.locals

-- spec: fn.capture.all
def enter (l : Layer) (s : World) : Except Unit World :=
  if (source l).all (fun c => (reads c).all (contains s.locals))
  then .ok (body s l) else .error ()

-- spec: fn.capture.all
def Enters (l : Layer) (s t : World) := Allowed s l ∧ t = body s l

-- spec: fn.capture.all
theorem entered (l : Layer) (s t : World) : enter l s = .ok t ↔ Enters l s t := by
  unfold enter Enters Allowed; split
  · next yes =>
    simp only [List.all_eq_true,present] at yes
    rw [Except.ok.injEq]; exact ⟨fun e => ⟨yes,e.symm⟩,fun p => p.2.symm⟩
  · next no =>
    simp only [List.all_eq_true,present] at no
    exact iff_of_false (by intro e; cases e) (fun p => no p.1)

-- spec: fn.capture.all
def stage (l : Layer) := Stage.ofDecision (enter l) (Enters l) (entered l)

-- spec: fn.capture.all
theorem empty (s : World) (l : Layer) :
    enter {l with captures := none} s = enter {l with captures := some []} s := rfl

-- spec: fn.capture.all
theorem insensitive (l : Layer) (a b : World) (globals : a.globals = b.globals)
    (agree : ∀ c ∈ source l, ∀ p ∈ reads c, p ∈ a.locals ↔ p ∈ b.locals) :
    enter l a = enter l b := by
  have same : Allowed a l ↔ Allowed b l :=
    ⟨fun h c m p r => (agree c m p r).mp (h c m p r),
     fun h c m p r => (agree c m p r).mpr (h c m p r)⟩
  have eq : body a l = body b l := by simp only [body,globals]
  have iff : ∀ t, enter l a = .ok t ↔ enter l b = .ok t := by
    intro t; rw [entered,entered,Enters,Enters,same,eq]
  cases x : enter l a with
  | ok t => exact ((iff t).mp x).symm
  | error e =>
    cases y : enter l b with
    | error => rfl
    | ok t => have bad := (iff t).mpr y; rw [x] at bad; cases bad

end Reference.Validity.CaptureScope
