import Reference.Validity.Traversal

/-! The unsized place is the referent. A value containing a library
reference or a Static handle has its own sized type. Its accessor
gives the client a held place of the indicated mode. Static::get
provides only shared access. -/
namespace Reference.Validity.ViewOrigin

-- spec: types.slice text.str core.ctx.unsized
inductive Kind where
  | slice | text
  deriving DecidableEq

-- spec: types.slice text.str core.ctx.unsized
inductive Access where
  | shared | exclusive
  deriving DecidableEq

-- spec: types.slice text.str core.ctx.unsized
inductive Source where
  | parameter (mode : Access)
  | hold (mode : Access)
  | interval (mode : Access)
  | staticGet
  | variable | field | argument
  deriving DecidableEq

-- spec: types.slice text.str core.ctx.unsized
inductive Place : Kind → Source → Access → Prop where
  | param : Place k (.parameter m) m
  | hold : Place k (.hold m) m
  | interval : Place .slice (.interval m) m
  | staticGet : Place k .staticGet .shared

-- spec: types.slice text.str core.ctx.unsized
def form : Kind → Source → Except Unit Access
  | _,.parameter m | _,.hold m | .slice,.interval m => .ok m
  | _,.staticGet => .ok .shared
  | _,_ => .error ()

-- spec: types.slice text.str core.ctx.unsized
theorem formed (k : Kind) (s : Source) (a : Access) :
    form k s = .ok a ↔ Place k s a := by
  constructor
  · cases k <;> cases s <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: types.slice text.str core.ctx.unsized
def stage (k : Kind) : Stage Source Access Unit :=
  Stage.ofDecision (form k) (Place k) (formed k)

-- spec: types.slice text.str core.ctx.unsized
inductive Use where
  | borrow (mode : Access)
  | len | project | bytes
  | allocate | move | copy | assign | field | byValue
  deriving DecidableEq

-- spec: types.slice text.str core.ctx.unsized
inductive Permitted : Kind → Access → Use → Prop where
  | read : Permitted k a (.borrow .shared)
  | exclusive : Permitted k .exclusive (.borrow .exclusive)
  | size : Permitted k a .len
  | part : Permitted .slice a .project
  | library : Permitted .text a .bytes

-- spec: types.slice text.str core.ctx.unsized
def borrow : Access → Access → Bool
  | _,.shared | .exclusive,.exclusive => true
  | _,_ => false

-- spec: types.slice text.str core.ctx.unsized
def permits : Kind → Access → Use → Bool
  | _,a,.borrow b => borrow a b
  | _,_,.len | .slice,_,.project | .text,_,.bytes => true
  | _,_,_ => false

-- spec: types.slice text.str core.ctx.unsized
theorem permitted (k : Kind) (a : Access) (u : Use) :
    permits k a u = true ↔ Permitted k a u := by
  constructor
  · cases u with
    | borrow m => cases k <;> cases a <;> cases m <;> intro h <;> cases h <;> constructor
    | _ => cases k <;> cases a <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: types.slice text.str core.ctx.unsized
def run (k : Kind) (s : Source) (u : Use) : Except Unit Access := do
  let a ← form k s
  if permits k a u then .ok a else .error ()

-- spec: types.slice text.str core.ctx.unsized
theorem used (k : Kind) (s : Source) (u : Use) (a : Access) :
    run k s u = .ok a ↔ Place k s a ∧ Permitted k a u := by
  simp only [run,bind_ok,guard_success,formed,permitted,Except.ok.injEq]
  exact ⟨fun ⟨_,p,y,rfl⟩ => ⟨p,y⟩,fun ⟨p,y⟩ => ⟨_,p,y,rfl⟩⟩

-- spec: types.slice text.str core.ctx.unsized
def useStage (k : Kind) (s : Source) : Stage Use Access Unit :=
  Stage.ofDecision (run k s) (fun u a => Place k s a ∧ Permitted k a u) (used k s)

-- spec: types.slice text.str core.ctx.unsized
theorem no_value (k : Kind) (s : Source) :
    run k s .allocate = .error () ∧ run k s .move = .error () ∧
    run k s .copy = .error () ∧ run k s .assign = .error () ∧
    run k s .field = .error () ∧ run k s .byValue = .error () := by
  cases k <;> cases s <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: text.str core.ctx.unsized
theorem library (s : Source) (a : Access) (p : Place .text s a) :
    run .text s .project = .error () ∧ run .text s .bytes = .ok a := by
  cases p <;> exact ⟨rfl,rfl⟩

-- spec: types.slice text.str core.ctx.unsized
theorem shared :
    run .slice .staticGet (.borrow .shared) = .ok .shared ∧
    run .slice .staticGet (.borrow .exclusive) = .error () ∧
    run .text .staticGet .len = .ok .shared ∧
    run .text .staticGet (.borrow .exclusive) = .error () := ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.ViewOrigin
