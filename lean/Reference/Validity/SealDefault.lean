import Reference.Validity.SealSite

/-! The default audience is the declaring module and its descendants.
Compare an item, a field and a method at the same use site. This is
one access check in a path. Each enclosing item is checked separately. -/
namespace Reference.Validity.SealDefault
open OpeningAccess OpeningAudience

-- spec: mod.vis.default
inductive Member where
  | item | field | method

-- spec: mod.vis.default
structure Location where
  home : Home
  file : Nat
  inlineModule : Bool

-- spec: mod.vis.default
structure Request where
  declaration : Location
  caller : Location
  kind : Member
  identity : Nat
  modifier : Option Visibility

-- spec: mod.vis.default
def audience (r : Request) := r.modifier.getD (.within r.declaration.home)

-- spec: mod.vis.default
def Valid (r : Request) (out : Nat) :=
  (match r.modifier with
  | none => Descendant r.declaration.home r.caller.home
  | some v => Visible r.caller.home v) ∧ out = r.identity

-- spec: mod.vis.default
def check (r : Request) : Except Unit Nat :=
  if (audience r).permits r.caller.home then .ok r.identity else .error ()

-- spec: mod.vis.default
theorem checked (r : Request) (out : Nat) : check r = .ok out ↔ Valid r out := by
  rw [check,guard_success,granted,Except.ok.injEq,eq_comm (a := r.identity)]
  rcases r with ⟨_,_,_,_,_|v⟩ <;> exact Iff.rfl

-- spec: mod.vis.default
def stage := Stage.ofDecision check Valid checked

-- spec: mod.vis.default
theorem defaulted (d c : Location) (m : Member) (id : Nat) :
    stage.check ⟨d,c,m,id,none⟩ = .ok id ↔ Descendant d.home c.home := by
  rw [Stage.accepts]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

-- spec: mod.vis.default
theorem physical (r : Request) (x y : Nat) (a b : Bool) (m : Member) :
    check ⟨⟨r.declaration.home,x,a⟩,⟨r.caller.home,y,b⟩,m,r.identity,r.modifier⟩ = check r := rfl

-- spec: mod.vis.default
theorem outside (d c : Location) (m : Member) (id : Nat)
    (denied : ¬ Descendant d.home c.home) :
    stage.check ⟨d,c,m,id,none⟩ = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,h⟩ => denied h.1

-- spec: mod.vis.default
theorem ancestor (d c : Location) (m : Member) (id : Nat)
    (short : c.home.path.length < d.home.path.length) :
    stage.check ⟨d,c,m,id,none⟩ = .error () := by
  apply outside
  rintro ⟨_,xs,h⟩
  have size := congrArg List.length h
  rw [List.length_append] at size
  exact Nat.not_lt_of_ge (size ▸ Nat.le_add_right _ _) short

-- spec: mod.vis.default
theorem siblings (d c : Location) (m : Member) (id : Nat)
    (same : d.home.path.length = c.home.path.length)
    (different : d.home.path ≠ c.home.path) :
    stage.check ⟨d,c,m,id,none⟩ = .error () := by
  apply outside
  intro h
  have p : d.home.path <+: c.home.path := h.2
  rw [List.prefix_iff_eq_take,same,List.take_length] at p
  exact different p

-- spec: mod.vis.default mod.vis.fields
theorem same_module (h : Home) (d c : Nat) (kind : Member) (id : Nat) :
    stage.check ⟨⟨h,d,true⟩,⟨h,c,false⟩,kind,id,none⟩ = .ok id :=
  (defaulted ..).mpr ⟨rfl,[],List.append_nil _⟩

-- spec: mod.vis.default mod.vis.fields
theorem child :
    stage.check ⟨⟨⟨0,[1]⟩,3,true⟩,⟨⟨0,[1,2]⟩,3,true⟩,.field,6,none⟩ = .ok 6 := rfl

-- spec: mod.vis.default mod.vis.fields
theorem sibling :
    stage.check ⟨⟨⟨0,[1]⟩,3,true⟩,⟨⟨0,[2]⟩,3,true⟩,.field,6,none⟩ = .error () := rfl

-- spec: mod.vis.default
theorem foreign :
    stage.check ⟨⟨⟨0,[1]⟩,3,true⟩,⟨⟨1,[1,2]⟩,3,true⟩,.method,6,none⟩ = .error () := rfl

end Reference.Validity.SealDefault
