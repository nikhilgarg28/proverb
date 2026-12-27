import Reference.Validity.ConstHead
import Reference.Validity.CountEval

/-! Written array lengths and const slots, starting at the source tree and
the resolver's declaration tokens. The scope supplies the identities shared
by all components of an implementation head. -/
namespace Reference.Validity.CountSource
open Reference.Types

deriving instance ReflBEq, LawfulBEq for GKind

-- spec: types.arg.const
def Wrapper (f : SFile) (n child : Nat) : Prop :=
  (f.kind n = "Block" ∨ f.kind n = "ExprStmt" ∨ f.kind n = "ParenExpr") ∧
  f.has n "Semi" = false ∧ (f.nodes n).toList = [child] ∧ n < child ∧ child < f.elems.size

/-- A normal form has no further single-expression wrapper to remove.
Malformed source positions cannot witness a descent. -/
-- spec: types.arg.const
inductive Unwrap (f : SFile) : Nat → Nat → Prop where
  | stop : (∀ k, ¬ Wrapper f n k) → Unwrap f n n
  | step : Wrapper f n k → Unwrap f k last → Unwrap f n last

-- spec: types.arg.const
theorem wrapper (f : SFile) (n k : Nat) :
    (wrappedExpr f n = some k ∧ n < k ∧ k < f.elems.size) ↔ Wrapper f n k := by
  unfold wrappedExpr Wrapper
  by_cases tag : f.kind n = "Block" ∨ f.kind n = "ExprStmt" ∨ f.kind n = "ParenExpr"
  · cases semi : f.has n "Semi"
    · cases rows : (f.nodes n).toList with
      | nil => simp [tag, guard]
      | cons x xs => cases xs <;> simp [tag, guard]
    · simp [guard, Alternative.failure]
  · simp [tag, guard, Alternative.failure]

-- spec: types.arg.const
theorem unwrap (f : SFile) (n last : Nat) : soleExpr f n = last ↔ Unwrap f n last := by
  rw [soleExpr.eq_def]
  cases child : wrappedExpr f n with
  | none =>
    have endHere (k : Nat) : ¬ Wrapper f n k := fun w => by
      have both := (wrapper f n k).mpr w
      simp [child] at both
    simp only
    constructor
    · rintro rfl; exact .stop endHere
    · intro h; cases h with
      | stop => rfl
      | step w _ => exact (endHere _ w).elim
  | some k =>
    by_cases inside : n < k ∧ k < f.elems.size
    · have step := (wrapper f n k).mp ⟨child, inside⟩
      simp only [inside.1, inside.2, and_self, ite_true, unwrap f k last]
      constructor
      · exact .step step
      · intro h; cases h with
        | stop absent => exact (absent k step).elim
        | step w tail =>
          have same := child.symm.trans ((wrapper f _ _).mpr w).1
          cases same
          exact tail
    · have endHere (j : Nat) : ¬ Wrapper f n j := by
        intro w
        obtain ⟨eq, bounds⟩ := (wrapper f n j).mpr w
        cases eq.symm.trans child
        exact inside bounds
      simp only [inside, ↓reduceIte]
      constructor
      · rintro rfl; exact .stop endHere
      · intro h; cases h with
        | stop => rfl
        | step w _ => exact (endHere _ w).elim
termination_by f.elems.size - n
decreasing_by omega

/-- Exactly one path segment resolves to a generic declaration token.
Its spelling alone does not determine its identity. -/
-- spec: types.arg.const
def Names (tf : TFile) (n decl : Nat) : Prop :=
  ∃ root, Unwrap tf.src n root ∧ (tf.src.kind root = "PathType" ∨ tf.src.kind root = "PathExpr") ∧
    ∃ tok, (segments tf.src root).1.toList = [tok] ∧ tf.names[tok]? = some (.loc decl "generic")

-- spec: types.arg.const
theorem name (tf : TFile) (n decl : Nat) : countName tf n = some decl ↔ Names tf n decl := by
  unfold countName Names
  simp only [← unwrap, exists_eq_left']
  generalize soleExpr tf.src n = root
  by_cases path : tf.src.kind root = "PathType" ∨ tf.src.kind root = "PathExpr"
  · cases segs : (segments tf.src root).1.toList with
    | nil => simp [path, guard]
    | cons t ts =>
      cases ts with
      | cons t' ts => simp [path, guard]
      | nil =>
        cases resolved : tf.names[t]? with
        | none => simp [path, resolved, guard]
        | some target =>
          cases target <;> simp [path, resolved, guard]
          split <;> simp_all
  · simp [path, guard, Alternative.failure]

-- spec: types.arg.const
def Matches (g : Generic) (decl : Nat) : Prop :=
  g.decl = decl ∧ (g.kind = .const ∨ g.kind = .other)

/-- A scope index names its first matching declaration. The earlier-index
condition also states the checker's behavior on duplicate table entries. -/
-- spec: types.arg.const
def Selected (w : World) (sc : TyScope) (n i : Nat) : Prop :=
  ∃ decl, Names w.files[sc.file]! n decl ∧ ∃ h : i < sc.generics.size,
    Matches sc.generics[i] decl ∧ ∀ j (hj : j < i), ¬ Matches (sc.generics[j]'(Nat.lt_trans hj h)) decl

-- spec: types.arg.const
theorem selected (w : World) (sc : TyScope) (n i : Nat) :
    countParameter w sc n = some i ↔ Selected w sc n i := by
  unfold countParameter Selected
  simp only [← name]
  cases key : countName w.files[sc.file]! n with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left']
    change sc.generics.findIdx? _ = some i ↔ _
    rw [Array.findIdx?_eq_some_iff_getElem]
    simp [Matches]

-- spec: types.arg.const gen.impl.const
theorem parameter (w : World) (sc : TyScope) (n i : Nat) :
    readCount w sc n = .ok (.param i) ↔ Selected w sc n i ∧ sc.generics[i]!.kind = .const := by
  rw [← selected]
  unfold readCount
  cases param : countParameter w sc n with
  | none => cases countValue w sc.file n <;> simp
  | some j =>
    by_cases same : j = i
    · subst j; by_cases right : sc.generics[i]!.kind = .const <;> simp [right]
    · by_cases right : sc.generics[j]!.kind = .const <;> simp [right, same]

-- spec: types.arg.const gen.impl.const
theorem number (w : World) (sc : TyScope) (n v : Nat) :
    readCount w sc n = .ok (.number v) ↔
    (∀ i, ¬ Selected w sc n i) ∧ countValue w sc.file n = .ok v := by
  simp only [← selected]
  unfold readCount
  cases param : countParameter w sc n with
  | none => cases countValue w sc.file n <;> simp
  | some j => by_cases right : sc.generics[j]!.kind = .const <;> simp [right]

-- spec: types.arg.const gen.impl.const
theorem formed (w : World) (sc : TyScope) (n : Nat) (t : Ty) (ok : readCount w sc n = .ok t) :
    ∃ a, t = ConstHead.typeOf a := by
  unfold readCount at ok
  cases p : countParameter w sc n with
  | none =>
    cases v : countValue w sc.file n <;> simp [p, v] at ok
    exact ⟨.literal _, ok.symm⟩
  | some i =>
    by_cases right : sc.generics[i]!.kind = .const <;> simp [p, right] at ok
    exact ⟨.parameter _, ok.symm⟩

/-- An unsigned integer token, with no suffix or an explicit usize
suffix, produces its decoded natural number subject to the target width. -/
-- spec: const.eval types.arg.const
theorem numeral (w : World) (fi n root tok v : Nat) (busy : List String)
    (form : Unwrap w.files[fi]!.src n root) (lit : w.files[fi]!.src.kind root = "Lit")
    (token : w.files[fi]!.src.child root "Int" = some tok)
    (suffixOk : (suffix (w.files[fi]!.src.text tok)).any (· != "usize") = false)
    (positive : w.files[fi]!.src.has root "Minus" = false)
    (digits : intValue (w.files[fi]!.src.text tok) = some v) :
    CountEval.Evaluation w fi n busy (if v < 2^w.pointerBits then .ok v else .error (some "P0207")) := by
  apply CountEval.Evaluation.numeral
  simp [countInput, (unwrap _ _ _).mpr form, lit, token, suffixOk, positive, digits]
  rfl

/-- The ordered children and intervening token text of a binary source
expression determine the two subexpressions and the operator. -/
-- spec: const.eval types.arg.const
theorem binary (w : World) (fi n root a b : Nat) (busy : List String)
    (form : Unwrap w.files[fi]!.src n root) (tag : w.files[fi]!.src.kind root = "BinExpr")
    (parts : (w.files[fi]!.src.nodes root).toList = [a, b]) :
    countInput w fi n busy = .ok (.binary
      (String.join (((w.files[fi]!.src.children root).toList.filter w.files[fi]!.src.isToken).map
        w.files[fi]!.src.text)) a b) := by
  simp [countInput, (unwrap _ _ _).mpr form, tag, parts]
  rfl

/-- A bare const parameter is a valid argument on its own. Reading it
as an operand of a computation instead gives P0294. -/
-- spec: types.arg.const
theorem generic_operand (w : World) (fi n d : Nat) (busy : List String)
    (named : Names w.files[fi]! n d) (decl : (w.files[fi]!.src.constParam d).isSome = true) :
    CountEval.Evaluation w fi n busy (.error (some "P0294")) := by
  obtain ⟨root, wrapped, path, tok, segments', resolves⟩ := named
  have last : (segments w.files[fi]!.src root).1.back? = some tok := by
    rw [← Array.getLast?_toList, segments']
    rfl
  apply CountEval.Evaluation.invalid
  rcases path with tag | tag <;> simp [countInput, (unwrap _ _ _).mpr wrapped, tag, last, resolves, decl] <;> rfl

/-- The lookup of a named usize constant enters its own file, at the
initializer following the declaration's equals sign. Only fresh keys
can start another evaluation. -/
-- spec: const.eval types.arg.const
theorem named_value (w : World) (fi n root tok gi decl ty init : Nat) (key : String)
    (busy : List String) (r : Count Nat) (form : Unwrap w.files[fi]!.src n root)
    (tag : w.files[fi]!.src.kind root = "PathExpr" ∨ w.files[fi]!.src.kind root = "PathType")
    (last : (segments w.files[fi]!.src root).1.back? = some tok) (resolved : w.files[fi]!.names[tok]? = some (.item key))
    (fresh : key ∉ busy) (item : w.kinds[key]? = some "ConstItem") (site : w.locate key = some (gi,decl))
    (typeSite : (w.files[gi]!.src.nodes decl).find? (fun c => isType (w.files[gi]!.src.kind c)) = some ty)
    (usize : (segments w.files[gi]!.src ty).1.back?.bind (w.files[gi]!.names[·]?) = some (.builtin "prim" "usize"))
    (body : ((w.files[gi]!.src.children decl).toList.dropWhile (w.files[gi]!.src.kind · != "Eq")).find?
      (fun c => !w.files[gi]!.src.isToken c) = some init)
    (value : CountEval.Evaluation w gi init (key :: busy) r) :
    CountEval.Evaluation w fi n busy (r.mapError fun _ => none) := by
  refine .reference (key := key) (file := gi) (node := init) ?_ value
  rcases tag with tag | tag <;> simp [countInput, (unwrap _ _ _).mpr form, tag, last, resolved,
    fresh, item, site, typeSite, usize, body] <;> rfl

/-- A numerical const argument is justified by the source evaluator's
finite derivation and cannot denote a parameter in the enclosing scope. -/
-- spec: types.arg.const gen.impl.const const.eval
theorem evaluated (w : World) (sc : TyScope) (n v : Nat) :
    readCount w sc n = .ok (.number v) ↔
      (∀ i, ¬ Selected w sc n i) ∧ CountEval.Evaluation w sc.file n [] (.ok v) := by
  rw [number, CountEval.checked]

/-- The public type reader connects the two written children of an array
to the element type and to the length at this exact source position. -/
-- spec: types.arg.const gen.impl.const
theorem array_type (w : World) (sc : TyScope) (n e c : Nat) (busy : List String)
    (tag : w.files[sc.file]!.src.kind n = "ArrayType")
    (elem : (w.files[sc.file]!.src.nodes n)[0]? = some e)
    (len : (w.files[sc.file]!.src.nodes n)[1]? = some c)
    (inside : n < e ∧ e < w.files[sc.file]!.src.elems.size) :
    readTy w sc n busy = .array (readTy w sc e busy) (constArg w sc c) := by
  unfold readTy
  rw [readArrayRoots.eq_def w sc _ n]
  simp [tag, elem, len, inside]

/-- A source length resolving to an enclosing const parameter passes
exactly when its identity is fresh after checking the element type. -/
-- spec: types.arg.const gen.impl.const
theorem array_parameter (w : World) (sc : TyScope) (n e c i : Nat) (seen : List Nat)
    (tag : w.files[sc.file]!.src.kind n = "ArrayType")
    (elem : (w.files[sc.file]!.src.nodes n)[0]? = some e)
    (len : (w.files[sc.file]!.src.nodes n)[1]? = some c)
    (inside : n < e ∧ e < w.files[sc.file]!.src.elems.size)
    (binding : Selected w sc c i) (kind : sc.generics[i]!.kind = .const) :
    (scanConsts seen (constArguments w (readTy w sc n))).2 = true ↔
      ∃ prior, scanConsts seen (constArguments w (readTy w sc e)) = (prior,true) ∧ i ∉ prior := by
  rw [array_type w sc n e c [] tag elem len inside, ConstHead.array, ConstHead.append]
  simp only [constArg, (parameter w sc c i).mpr ⟨binding,kind⟩]
  cases scanConsts seen (constArguments w (readTy w sc e)) with
  | mk prior ok => cases ok <;> by_cases previously : i ∈ prior <;> simp [scanConsts, previously]

/-- At a source array the checker emits the literal obtained by a finite
derivation, regardless of the shape of its element. -/
-- spec: types.arg.const gen.impl.const const.eval
theorem array_literal (w : World) (sc : TyScope) (n e c v : Nat) (busy : List String)
    (tag : w.files[sc.file]!.src.kind n = "ArrayType")
    (elem : (w.files[sc.file]!.src.nodes n)[0]? = some e)
    (len : (w.files[sc.file]!.src.nodes n)[1]? = some c)
    (inside : n < e ∧ e < w.files[sc.file]!.src.elems.size)
    (closed : ∀ i, ¬ Selected w sc c i) (value : CountEval.Evaluation w sc.file c [] (.ok v)) :
    Ty.number v ∈ constArguments w (readTy w sc n busy) := by
  rw [array_type w sc n e c busy tag elem len inside, ConstHead.array]
  simp [constArg, (evaluated w sc c v).mpr ⟨closed, value⟩]

-- spec: gen.impl.const
theorem literal_fails (seen : List Nat) (ts : List Ty) (fixed : Ty.number v ∈ ts) :
    (scanConsts seen ts).2 = false := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem fixed
  rw [ConstHead.append]
  cases scanConsts seen pre with
  | mk next ok => cases ok <;> simp [scanConsts]

/-- The source position is reported even if an earlier component or an
earlier use at the same position also fails. -/
-- spec: gen.impl.const
theorem literal_report (seen : List Nat) (gs : List (Nat × List Ty))
    (site : (pos, ts) ∈ gs) (fixed : Ty.number v ∈ ts) : pos ∈ constGroupErrors seen gs := by
  induction gs generalizing seen with
  | nil => simp at site
  | cons g gs ih =>
    obtain ⟨p, args⟩ := g
    simp only [constGroupErrors]
    cases check : scanConsts seen args with
    | mk next ok =>
      rcases List.mem_cons.mp site with eq | later
      · cases eq
        have fail := literal_fails seen _ fixed
        simp_all
      · have tail := ih next later
        cases ok <;> simp [tail]

/-- An independently evaluated closed array length at any written receiver
or trait-argument root reaches the declaration's actual diagnostic. -/
-- spec: types.arg.const gen.impl.const const.eval
theorem rejected (w : World) (fi impl pos n e c v : Nat) (sites : List (GKind × Nat))
    (top : (fi, impl) ∈ topLevelSites w) (decl : w.files[fi]!.src.kind impl = "ImplItem")
    (normal : w.completions.contains (fi, impl) = false)
    (head : (pos, sites) ∈ writtenConstSites w fi impl) (root : (GKind.type, n) ∈ sites)
    (tag : w.files[fi]!.src.kind n = "ArrayType") (elem : (w.files[fi]!.src.nodes n)[0]? = some e)
    (len : (w.files[fi]!.src.nodes n)[1]? = some c) (inside : n < e ∧ e < w.files[fi]!.src.elems.size)
    (closed : ∀ i, ¬ Selected w {file := fi, generics := genericsOf w fi impl, selfTy := none} c i)
    (value : CountEval.Evaluation w fi c [] (.ok v)) : (fi, pos) ∈ (constHeadErrors w).toList := by
  let sc : TyScope := {file := fi, generics := genericsOf w fi impl, selfTy := none}
  have fixed := array_literal w sc n e c v [] tag elem len inside closed value
  apply (ConstHead.reported w fi pos).mpr
  refine ⟨impl, top, decl, normal, ?_⟩
  apply literal_report [] _ (ts := (sites.map (resolveHeadSite w sc)).flatMap (headFieldValues w)) (v := v)
  · unfold writtenConstGroups writtenConstRoots
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨(pos, sites), head, rfl⟩, rfl⟩
  · exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨(.type,n), root, rfl⟩, fixed⟩

/-- The actual diagnostics table retains the precise count position and
distinguishes an unsupported length from a rejection with a source code. -/
-- spec: gen.impl.const types.arg.const const.eval
theorem problems (w : World) (fi impl count : Nat) (code : Option String) :
    (count,code) ∈ headCountProblems w fi impl ↔ (count ∈ headCountSites w fi impl ∧
      readCount w {file := fi, generics := genericsOf w fi impl, selfTy := none} count = .error code) ∨
      (code = none ∧ (.other, count) ∈ (writtenConstSites w fi impl).flatMap Prod.snd) := by
  unfold headCountProblems
  rw [List.mem_append]
  apply or_congr
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨site, member, keeps⟩
      split at keeps <;> cases keeps
      exact ⟨member, by assumption⟩
    · rintro ⟨member, err⟩
      exact ⟨count, member, by simp [err]⟩

  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨k, n⟩, member, keep⟩
      cases k <;> cases keep
      exact ⟨rfl, member⟩
    · rintro ⟨rfl, member⟩
      exact ⟨(.other,count), member, rfl⟩

/-- A written array length yielding a source error reaches the type
stage even when its containing impl introduces no methods. -/
-- spec: gen.impl.const types.arg.const const.eval
theorem invalid_length (w : World) (fi impl root n c : Nat) (code : String)
    (site : (.type, root) ∈ (writtenConstSites w fi impl).flatMap Prod.snd)
    (inside : root ≤ n ∧ n < w.files[fi]!.src.elems[root]!.next)
    (tag : w.files[fi]!.src.kind n = "ArrayType") (len : (w.files[fi]!.src.nodes n)[1]? = some c)
    (closed : ∀ i, ¬ Selected w {file := fi, generics := genericsOf w fi impl, selfTy := none} c i)
    (err : CountEval.Evaluation w fi c [] (.error (some code))) :
    (c, some code) ∈ headCountProblems w fi impl := by
  apply (problems w fi impl c (some code)).mpr
  left
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨(.type,root), site, List.mem_flatMap.mpr ⟨n-root, List.mem_range.mpr (by omega), ?_⟩⟩
    have same : root + (n - root) = n := by omega
    simp [same, writtenCounts, tag, len]
  · let sc : TyScope := {file := fi, generics := genericsOf w fi impl, selfTy := none}
    have absent : countParameter w sc c = none := by
      cases at_ : countParameter w sc c with
      | none => rfl
      | some i => exact (closed i ((selected w sc c i).mp at_)).elim
    change readCount w sc c = _
    have diagnostic := (CountEval.diagnostic w fi c [] code).mpr err
    simp [readCount, absent, sc, diagnostic] at *

/-- A direct const slot comes from the same numbered parameter of the
resolved trait and written argument. Ordinary and logical slots cannot
be mistaken for it. -/
-- spec: gen.impl.const types.arg.const
theorem trait_slot (w : World) (fi head node : Nat) (key : String)
    (resolved : (segments w.files[fi]!.src head).1.back?.bind (w.files[fi]!.names[·]?) = some (.item key)) :
    (.const,node) ∈ traitHeadSlots w fi head ↔ ∃ (i : Nat) (g : Generic),
      (argNodes w.files[fi]!.src (segments w.files[fi]!.src head).2)[i]? = some node ∧
      (traitGenerics w key)[i]? = some g ∧ g.kind = .const := by
  unfold traitHeadSlots
  simp only [resolved, List.mem_filterMap, Prod.exists, List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList]
  constructor
  · rintro ⟨x, i, written, keep⟩
    cases decl : (traitGenerics w key)[i]? with
    | none => simp [decl] at keep
    | some g =>
      cases kind : g.kind <;> simp [decl,kind] at keep
      subst x
      exact ⟨i,g,written,decl,kind⟩
  · rintro ⟨i,g,written,decl,kind⟩
    exact ⟨node,i,written,by simp [decl,kind]⟩

/-- A closed numeral directly supplied to a const parameter of a trait
is rejected at the trait head, independently of the receiver. -/
-- spec: gen.impl.const types.arg.const const.eval
theorem rejected_trait_argument (w : World) (fi impl pos c v : Nat) (sites : List (GKind × Nat))
    (top : (fi, impl) ∈ topLevelSites w) (decl : w.files[fi]!.src.kind impl = "ImplItem")
    (normal : w.completions.contains (fi, impl) = false)
    (head : (pos,sites) ∈ writtenConstSites w fi impl) (slot : (.const,c) ∈ sites)
    (closed : ∀ i, ¬ Selected w {file := fi, generics := genericsOf w fi impl, selfTy := none} c i)
    (value : CountEval.Evaluation w fi c [] (.ok v)) : (fi,pos) ∈ (constHeadErrors w).toList := by
  let sc : TyScope := {file := fi, generics := genericsOf w fi impl, selfTy := none}
  have count := (evaluated w sc c v).mpr ⟨closed,value⟩
  apply (ConstHead.reported w fi pos).mpr
  refine ⟨impl, top, decl, normal, ?_⟩
  apply literal_report [] _ (ts := (sites.map (resolveHeadSite w sc)).flatMap (headFieldValues w)) (v := v)
  · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨(pos,sites), head, rfl⟩, rfl⟩
  · apply List.mem_flatMap.mpr
    exact ⟨_, List.mem_map.mpr ⟨(.const,c),slot,rfl⟩, by simp [resolveHeadSite, headFieldValues, constArg, count]⟩

end Reference.Validity.CountSource
