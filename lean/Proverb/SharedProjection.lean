import Proverb.Dyn
import Proverb.LifetimeResource

/-! Concrete storage model for the lifetime library's Project rule.
A selector starts at the referent. Pattern and bounds evidence justify steps
through variants and arrays. Names, indices and bounds are captured values. -/
namespace Proverb.SharedProjection

inductive Path where
  | here
  | field (base : Path) (name : String)
  | payload (base : Path) (tag : String) (index : Nat)
  | elem (base : Path) (index : Nat)
  | range (base : Path) (lo hi : Nat)

def Path.address (root : StorageAddress) : Path → StorageAddress
  | .here => root
  | .field base name => .field (base.address root) name
  | .payload base tag i => .payload (base.address root) tag i
  | .elem base i => .elem (base.address root) i
  | .range base lo hi => .range (base.address root) lo hi

theorem Path.origin (root : StorageAddress) (path : Path) :
    (path.address root).origin = root.origin := by
  induction path <;> simp_all [Path.address, StorageAddress.origin]

/-- The witness concerns the selected value of this particular parent.
In particular, knowing the field's type cannot select an inactive variant. -/
inductive Selects (parent : Val) : Path → Val → Prop where
  | here : Selects parent .here parent
  | field : Selects parent base (.struct fields) → fields.lookup name = some v →
      Selects parent (.field base name) v
  | payload : Selects parent base (.enum tag fields) → fields[i]? = some v →
      Selects parent (.payload base tag i) v
  | elem : Selects parent base (.arr values) → values[i]? = some v →
      Selects parent (.elem base i) v
  | range : Selects parent base (.arr values) → lo ≤ hi → hi ≤ values.length →
      Selects parent (.range base lo hi) (.arr ((values.drop lo).take (hi - lo)))

/-- When the original referent agrees with its capture, the interpreter
reads the selected capture at the actual projected address. -/
theorem Selects.read {st : MState} {root : StorageAddress}
    (original : readAddress st root = .ok parent) (selection : Selects parent path v) :
    readAddress st (path.address root) = .ok v := by
  induction selection with
  | here => exact original
  | field _ found ih => simp [Path.address, readAddress, ih, Val.fieldValue, found, Bind.bind, Except.bind, pure, Except.pure]
  | payload _ found ih => simp [Path.address, readAddress, ih, found, Bind.bind, Except.bind, pure, Except.pure]
  | elem _ found ih => simp [Path.address, readAddress, ih, found, Bind.bind, Except.bind, pure, Except.pure]
  | range _ ordered bounded ih => simp [Path.address, readAddress, ih, ordered, bounded, Bind.bind, Except.bind, pure, Except.pure]

/-- The key indexes the library judgment. The concrete capture is a ghost
witness, which allows a projection to take the selected value's own model. -/
structure View (key : Nat) where
  address : StorageAddress
  captured : Val
  initialized : captured.isEmpty = false

def View.project (view : View key) (path : Path) {selected : Val}
    (_ : Selects view.captured path selected) (ready : selected.isEmpty = false) : View key :=
  ⟨path.address view.address, selected, ready⟩

/-- The original read rule supplies capture agreement and requires a live
contribution at this key. The ledger records the contribution. Caller possession is checked separately. -/
def View.Readable (view : View key) (world : Resource.World LifetimeResource.Piece)
    (st : MState) : Prop :=
  (∃ rest, (world.ledger key).Perm (.live :: rest)) ∧
    readAddress st view.address = .ok view.captured

theorem View.project_readable {st : MState} (view : View key)
    (original : view.Readable world st) (selection : Selects view.captured path value)
    (ready : value.isEmpty = false) : (view.project path selection ready).Readable world st :=
  ⟨original.1, selection.read original.2⟩

theorem View.read_cell {st : MState} (view : View key) (available : view.Readable world st) :
    readCell st view.address = .ok view.captured := by
  simp [readCell, available.2, view.initialized, Bind.bind, Except.bind, pure, Except.pure]

theorem View.death_blocks_read {past : LifetimeResource.History world}
    (view : View key) (dead : LifetimeResource.Death key past) :
    ¬ view.Readable world st := by
  rintro ⟨⟨rest, live⟩, _⟩
  exact dead.properties.2.2 (live.mem_iff.mpr (by simp))

end Proverb.SharedProjection
