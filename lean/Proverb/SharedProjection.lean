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

/-- Number of projections above a storage root. Peel only the excess when
the input view is itself a field, payload, element or range. -/
private def depth : StorageAddress → Nat
  | .root .. => 0
  | .field p _ | .payload p _ _ | .mutablePayload p _ _ | .elem p _ | .range p _ _
  | .content p _ => depth p + 1

private def suffix? (base : StorageAddress) : Nat → StorageAddress → Option Path
  | 0, p => if p = base then some .here else none
  | _ + 1, .root .. => none
  | n + 1, .field p f => return .field (← suffix? base n p) f
  | _ + 1, .mutablePayload .. => none
  | _ + 1, .content .. => none
  | n + 1, .payload p tag i => return .payload (← suffix? base n p) tag i
  | n + 1, .elem p i => return .elem (← suffix? base n p) i
  | n + 1, .range p lo hi => return .range (← suffix? base n p) lo hi

private theorem address_depth_le (base : StorageAddress) (p : Path) :
    depth base ≤ depth (p.address base) := by
  induction p <;> simp_all [Path.address, depth] <;> omega

/-- Recover the path selected on this execution from the returned address. -/
def Path.fromAddress? (base returned : StorageAddress) : Option Path :=
  suffix? base (depth returned - depth base) returned

theorem Path.fromAddress_address (base : StorageAddress) (p : Path) :
    fromAddress? base (p.address base) = some p := by
  unfold fromAddress?
  induction p with
  | here => simp [Path.address, suffix?]
  | field p _ ih | payload p _ _ ih | elem p _ ih | range p _ _ ih =>
    have h := address_depth_le base p
    simp [Path.address, depth, Nat.succ_sub h, suffix?, ih]

/-- On a successful interpreter lookup, an element really extends the
complete address of the parameter. In particular this also holds when
the parameter is a slice of another slice. -/
theorem returnedElementPath {st : MState} {r : Root} {index : Ix}
    (root : rootAddress st st.cur r = .ok base) (captured : ixNat st st.cur index = .ok i)
    (evaluated : argPlace st (.elem r index) = .ok returned) :
    Path.fromAddress? base returned = some (.elem .here i) := by
  suffices same : returned = (Path.elem .here i).address base by
    rw [same, Path.fromAddress_address]
  cases base <;> simp_all [argPlace, addressOf, Path.address, Bind.bind, Except.bind, pure, Except.pure, stuck]
  split at evaluated <;> simp_all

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

/-- Replay a selector's steps against the original capture. The result carries
the constructor and extent evidence required by Project. -/
def Path.select? (parent : Val) : (p : Path) → Option {v // Selects parent p v}
  | .here => some ⟨parent, .here⟩
  | .field base name => do
    let ⟨.struct fields, prior⟩ ← base.select? parent | none
    match h : fields.lookup name with
    | some v => return ⟨v, .field prior h⟩
    | none => none
  | .payload base tag i => do
    let ⟨.enum active fields, prior⟩ ← base.select? parent | none
    if htag : active = tag then
      match h : fields[i]? with
      | some v => return ⟨v, .payload (htag ▸ prior) h⟩
      | none => none
    else none
  | .elem base i => do
    let ⟨.arr values, prior⟩ ← base.select? parent | none
    match h : values[i]? with
    | some v => return ⟨v, .elem prior h⟩
    | none => none
  | .range base lo hi => do
    let ⟨.arr values, prior⟩ ← base.select? parent | none
    if h : lo ≤ hi ∧ hi ≤ values.length then
      return ⟨_, .range prior h.1 h.2⟩
    else none

theorem Selects.replay (selection : Selects parent p v) :
    p.select? parent = some ⟨v, selection⟩ := by
  induction selection with
  | here => rfl
  | field _ found ih | payload _ found ih | elem _ found ih =>
    simp [Path.select?, ih]
    split <;> grind
  | range _ ordered bounded ih => simp [Path.select?, ih, ordered, bounded]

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

/-- Reference execution for a returned selector address. Start from the
particular input view, including any projections already present on it. -/
def View.projectAt? (view : View key) (path : Path) (returned : StorageAddress) :
    Option (View key) :=
  if returned = path.address view.address then do
    let ⟨selected, selection⟩ ← path.select? view.captured
    if ready : selected.isEmpty = false then
      return view.project path selection ready
    else none
  else none

theorem View.projectAt_readable {view result : View key}
    (original : view.Readable world st)
    (checked : view.projectAt? path returned = some result) :
    result.address = returned ∧ result.Readable world st := by
  by_cases address : returned = path.address view.address
  · cases selected : path.select? view.captured with
    | none => simp [View.projectAt?, address, selected] at checked
    | some selectedValue =>
      obtain ⟨v, evidence⟩ := selectedValue
      by_cases ready : v.isEmpty = false
      · simp [View.projectAt?, address, selected, ready] at checked
        subst result
        exact ⟨address.symm, view.project_readable original evidence ready⟩
      · simp [View.projectAt?, address, selected, ready] at checked
  · simp [View.projectAt?, address] at checked

/-- A selector can branch. Its actual result determines which path to
validate against the original capture, without supplying a second path. -/
def View.projectReturned? (view : View key) (returned : StorageAddress) : Option (View key) := do
  let path ← Path.fromAddress? view.address returned
  view.projectAt? path returned

theorem View.projectReturned_selected (view : View key) (selection : Selects view.captured path v)
    (ready : v.isEmpty = false) :
    view.projectReturned? (path.address view.address) = some (view.project path selection ready) := by
  simp [View.projectReturned?, Path.fromAddress_address, View.projectAt?, selection.replay, ready]

theorem View.projectReturned_readable {view result : View key} (original : view.Readable world st)
    (checked : view.projectReturned? returned = some result) :
    result.address = returned ∧ result.Readable world st := by
  cases found : Path.fromAddress? view.address returned with
  | none => simp [View.projectReturned?, found] at checked
  | some path => exact View.projectAt_readable original (by simpa [View.projectReturned?, found] using checked)

end Proverb.SharedProjection
