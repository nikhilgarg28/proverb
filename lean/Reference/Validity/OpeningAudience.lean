import Reference.Validity.OpeningAccess

/-! Visibility of a resolved declaration and its container.
A list of regions can express unions from any number of public paths.
The effective audience is supplied by module resolution. Checking the
expanded term must account for every site in those regions. -/
namespace Reference.Validity.OpeningAudience
open OpeningAccess

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
inductive Visibility where
  | everywhere
  | within (owner : Home)

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
def Visible (s : Home) : Visibility → Prop
  | .everywhere => True
  | .within h => Descendant h s

-- spec: logic.unfold.privacy mod.vis.fields
def Visibility.permits (s : Home) : Visibility → Bool
  | .everywhere => true
  | .within h => OpeningAccess.within h s

-- spec: logic.unfold.privacy mod.vis.fields
theorem granted (s : Home) (v : Visibility) :
    v.permits s = true ↔ Visible s v := by
  cases v with
  | everywhere => exact iff_of_true rfl trivial
  | within h => exact ancestry h s

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
def Visibility.covers : Visibility → Visibility → Bool
  | .everywhere,_ => true
  | .within _,.everywhere => false
  | .within x,.within y => OpeningAccess.within x y

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
def Visibility.intersect (a b : Visibility) : Option Visibility :=
  if a.covers b then some b else if b.covers a then some a else none

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
theorem covers (a b : Visibility) :
    a.covers b = true ↔ ∀ site, Visible site b → Visible site a := by
  cases a with
  | everywhere => simp [Visibility.covers,Visible]
  | within x =>
    cases b with
    | everywhere =>
      simp only [Visibility.covers,Bool.false_eq_true,false_iff]
      intro all
      exact (Nat.ne_of_lt (Nat.lt_succ_self x.unitId)) (all ⟨x.unitId+1,[]⟩ trivial).1
    | within y =>
      change Visibility.permits y (.within x) = true ↔ _
      rw [granted]
      constructor
      · intro h site mem
        exact descend x y site h mem
      · intro all
        exact all y ⟨rfl,List.prefix_refl _⟩

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
theorem comparable (a b : Visibility) (site : Home)
    (x : Visible site a) (y : Visible site b) : a.covers b = true ∨ b.covers a = true := by
  cases a with
  | everywhere => exact .inl rfl
  | within u =>
    cases b with
    | everywhere => exact .inr rfl
    | within v =>
      have eq := x.1.trans y.1.symm
      rcases List.prefix_or_prefix_of_prefix x.2 y.2 with uv|vu
      · exact .inl ((ancestry u v).mpr ⟨eq,uv⟩)
      · exact .inr ((ancestry v u).mpr ⟨eq.symm,vu⟩)

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
theorem intersection (a b : Visibility) (site : Home) :
    (∃ v, a.intersect b = some v ∧ Visible site v) ↔
      Visible site a ∧ Visible site b := by
  rw [Visibility.intersect]
  split
  · next h =>
    simp only [Option.some.injEq,exists_eq_left']
    exact ⟨fun v => ⟨(covers ..).mp h site v,v⟩,And.right⟩
  · next h =>
    split
    · next k =>
      simp only [Option.some.injEq,exists_eq_left']
      exact ⟨fun v => ⟨v,(covers ..).mp k site v⟩,And.left⟩
    · next k =>
      simp only [reduceCtorEq,false_and,exists_false,false_iff]
      exact fun ⟨x,y⟩ => (comparable a b site x y).elim h k

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
structure Gate where
  container : Visibility
  member : Visibility

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
def Admits (g : Gate) (s : Home) := Visible s g.container ∧ Visible s g.member

-- spec: logic.unfold.privacy mod.vis.fields
def access (g : Gate) (site : Home) :=
  g.container.permits site && g.member.permits site

-- spec: logic.unfold.privacy mod.vis.fields
theorem accessible (g : Gate) (site : Home) :
    access g site = true ↔ Admits g site := by simp [access,Admits,granted]

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
abbrev Audience := List Visibility

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
def includes (a : Audience) (s : Home) := ∃ v ∈ a, Visible s v

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
def effective (g : Gate) : Audience := (g.container.intersect g.member).toList

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
theorem effective_iff (g : Gate) (s : Home) :
    includes (effective g) s ↔ Admits g s := by
  simp only [includes,effective,Option.mem_toList,intersection,Admits]

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
def exposes (a : Audience) (g : Gate) :=
  a.all (fun v => g.container.covers v && g.member.covers v)

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
theorem throughout (a : Audience) (g : Gate) :
    exposes a g = true ↔ ∀ s, includes a s → Admits g s := by
  simp only [exposes,List.all_eq_true,Bool.and_eq_true,covers]
  constructor
  · rintro h s ⟨v,mem,x⟩
    exact ⟨(h v mem).1 s x,(h v mem).2 s x⟩
  · intro h v mem
    exact ⟨fun s x => (h s ⟨v,mem,x⟩).1,fun s x => (h s ⟨v,mem,x⟩).2⟩

end Reference.Validity.OpeningAudience
