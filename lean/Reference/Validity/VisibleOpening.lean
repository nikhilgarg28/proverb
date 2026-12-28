import Reference.Validity.OpeningAudience
import Reference.Validity.OpeningIdentity
import Reference.Validity.PublishedOpening

/-! All occurrences in the expanded signature are checked.
The policy supplies the visibility of each resolved identity,
including its container. An unrestricted atom, such as a local
parameter or literal, has two everywhere permissions. -/
namespace Reference.Validity.VisibleOpening
open OpeningAudience OpeningIdentity EquationPattern PublishedOpening

-- spec: logic.unfold.privacy mod.vis.signature
abbrev Policy := Atom → Gate

-- spec: logic.unfold.privacy mod.vis.signature
def safe (policy : Policy) (a : Audience) : Expr → Bool
  | .leaf k => exposes a (policy k)
  | .app f x => safe policy a f && safe policy a x

-- spec: logic.unfold.privacy mod.vis.signature
def VisibleTo (policy : Policy) (a : Audience) (e : Expr) :=
  ∀ k, Mentions k e → ∀ s, includes a s → Admits (policy k) s

-- spec: logic.unfold.privacy mod.vis.signature
theorem visible (policy : Policy) (a : Audience) (e : Expr) :
    safe policy a e = true ↔ VisibleTo policy a e := by
  induction e with
  | leaf k =>
    rw [safe,throughout]
    constructor
    · intro h j m
      cases m
      exact h
    · exact fun h => h k .leaf
  | app f x l r =>
    rw [safe,Bool.and_eq_true,l,r]
    constructor
    · intro h k m
      exact ((both ..).mp m).elim (h.1 k) (h.2 k)
    · exact fun h => ⟨fun k m => h k (.fn m),fun k m => h k (.arg m)⟩

-- spec: logic.unfold.privacy logic.unfold.signature mod.vis.signature
def inspect (policy : Policy) (a : Audience) (s : Fragment) : Except Unit Interface :=
  let out := (publish s).1
  if safe policy a out.signature then .ok out else .error ()

-- spec: logic.unfold.privacy logic.unfold.signature mod.vis.signature
def Permitted (policy : Policy) (a : Audience) (s : Fragment) (out : Interface) :=
  ∃ os, Expands s out.signature os ∧ out.fingerprint = out.signature ∧
    VisibleTo policy a out.signature

-- spec: logic.unfold.privacy logic.unfold.signature mod.vis.signature
theorem exposed (policy : Policy) (a : Audience) (s : Fragment) (out : Interface) :
    inspect policy a s = .ok out ↔ Permitted policy a s out := by
  constructor
  · unfold inspect
    dsimp only
    split
    · next h =>
      intro eq
      cases Except.ok.inj eq
      exact ⟨(expand s).2,(expanded ..).mp rfl,rfl,(visible ..).mp h⟩
    · intro eq; contradiction
  · rcases out with ⟨e,k⟩
    rintro ⟨os,exp,eq,all⟩
    change k = e at eq
    subst k
    change VisibleTo policy a e at all
    simp [inspect,publish,(expanded ..).mpr exp,(visible ..).mpr all]

-- spec: logic.unfold.privacy logic.unfold.signature mod.vis.signature
theorem denied (policy : Policy) (a : Audience) (s : Fragment) :
    inspect policy a s = .error () ↔ ¬ VisibleTo policy a (expand s).1 := by
  change (if safe policy a (expand s).1 then Except.ok (publish s).1 else .error ()) = _ ↔ _
  rw [← visible]
  cases safe policy a (expand s).1 <;> simp

-- spec: logic.unfold.privacy logic.unfold.signature mod.vis.signature
def stage (policy : Policy) (a : Audience) : Stage Fragment Interface Unit :=
  ⟨Permitted policy a,fun s _ => ¬ VisibleTo policy a (expand s).1,
    inspect policy a,exposed policy a,fun s _ => denied policy a s⟩

-- spec: logic.unfold.privacy logic.unfold.signature mod.vis.signature
theorem private_name (policy : Policy) (a : Audience) (s : Fragment)
    (k : Atom) (mentioned : Mentions k (expand s).1) (site : OpeningAccess.Home)
    (audience : includes a site) (hidden : ¬ Admits (policy k) site) :
    inspect policy a s = .error () :=
  (denied ..).mpr (fun ok => hidden (ok k mentioned site audience))

-- spec: logic.unfold.privacy logic.unfold.signature
theorem same_interface (policy : Policy) (a : Audience) (s t : Fragment)
    (eq : (expand s).1 = (expand t).1) :
    inspect policy a s = inspect policy a t := by
  change (if safe policy a (expand s).1 then Except.ok (Interface.mk (expand s).1 (expand s).1)
    else .error ()) = _
  rw [eq]
  rfl

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
theorem field_type (policy : Policy) (field : Gate) (e : Expr) :
    safe policy (effective field) e = true ↔
      ∀ k, Mentions k e → ∀ site, Admits field site → Admits (policy k) site := by
  simp only [visible,VisibleTo,effective_iff]

end Reference.Validity.VisibleOpening
