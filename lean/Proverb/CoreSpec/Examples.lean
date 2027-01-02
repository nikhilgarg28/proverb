import Proverb.CoreSpec.Lemmas

/-!
# Chapter 13 core, as specified: examples

Small programs checked against the relations of `CoreSpec.Rules`, with a
toy logic. Each accepted program has a derivation; each planted mistake has
a proof that no derivation exists. The toy logic is not the kernel: it only
makes the rules concrete enough to run.
-/
namespace Proverb.CoreSpec.Examples
open Proverb.CoreSpec

/-- The toy logic's types: a proposition, or the type of a description. -/
inductive LTy where
  | prop (name : String)
  | snap
  deriving DecidableEq, Repr

/-- Terms are names, and a part of a value is named after the value. A
variable has the type `L` gives it, and the proposition `"true"` has every
proof. Types are equal only when they are the same. -/
def toy : Logic String LTy where
  var := id
  hasType L t A := L.lookup t = some A ∨ A = .prop "true"
  snap _ := .snap
  subst _ A := A
  substTm _ t := t
  mentionsFinal _ := false
  occurs x
    | .prop n => n == x
    | .snap => false
  occursTm x t := t == x
  typeVarContext _ _ := []
  conv _ _ A B := A = B
  convTy _ _ T U := T = U
  const
    | .int n _ _ _ => toString n
    | .bool b => toString b
    | .char c => toString c
    | .unit => "()"
    | .str s => s.quote
  fnAddr g := "fn " ++ g
  part
    | t, .field f => t ++ "." ++ f
    | t, .elem i => t ++ "[" ++ i ++ "]"
    | t, .fixed .. => t
    | t, .range lo hi => t ++ "[" ++ lo ++ ".." ++ hi ++ "]"
    | t, .payload v => t ++ "@" ++ v
    | t, .any => t ++ "@any"
  withPart _ t j g := t ++ "{" ++ g (match j with
    | .field f => t ++ "." ++ f
    | .elem i => t ++ "[" ++ i ++ "]"
    | _ => t) ++ "}"
  len _ t := "len " ++ t
  count _ t := "len " ++ t
  lenOf
    | .lit n => toString n
    | .param n => n
  elem _ t i _ := t ++ "[" ++ i ++ "]"
  widthEq i n := .prop (i ++ " = " ++ reprStr n)
  fixed _ t _ _ := t
  range _ t lo hi _ := t ++ "[" ++ lo ++ ".." ++ hi ++ "]"
  indexFits _ t := t ++ " fits"
  struct _ fs := "{" ++ ", ".intercalate (fs.map fun f => f.1 ++ " = " ++ f.2) ++ "}"
  variant _ v ts := v ++ "(" ++ ", ".intercalate ts ++ ")"
  tuple _ ts := "(" ++ ", ".intercalate ts ++ ")"
  array _ ts := "[" ++ ", ".intercalate ts ++ "]"
  repeated _ t n := "[" ++ t ++ "; " ++ (match n with | .lit n => toString n | .param n => n) ++ "]"
  constParam n := n
  isVariant _ t v := .prop (t ++ " is " ++ v)
  variantEq _ t v _ := .prop (t ++ " is " ++ v)
  falseProp := .prop "false"
  indexModel _ i := i
  primValue _ _ _ _ _ := none
  defined A _ := A
  inBounds i n := .prop (i ++ " < " ++ n)
  rangeIn lo hi n := .prop (lo ++ " <= " ++ hi ++ " <= " ++ n)
  ne i j := .prop (i ++ " != " ++ j)
  outside i lo hi := .prop (i ++ " outside " ++ lo ++ ".." ++ hi)
  rangesApart lo1 hi1 lo2 hi2 := .prop (lo1 ++ ".." ++ hi1 ++ " apart " ++ lo2 ++ ".." ++ hi2)

abbrev Ty := CTy String LTy

/-- `struct Tok { .. }`: neither `Copy` nor plain, so it is moved and never
dropped implicitly, as a `!Discard` permission is (RFC 0080). -/
def tok : Ty := .named "Tok" [] [] []
/-- `struct Cell { v: bool, own: Tok }`. -/
def cell : Ty := .named "Cell" [] [] []
/-- `struct Pair { a: Cell, c: Cell }`. -/
def pair : Ty := .named "Pair" [] [] []
def usize : Ty := .int 64 false false
def flags : Ty := .array .bool (.lit 2)

/-- `consume(k: Tok) -> bool` takes a token by value. -/
def consumeSig : FnSig String LTy := { params := [("k", .val, tok)], ret := .owned .bool }

/-- `peek(k: &Tok) -> bool` borrows it. -/
def peekSig : FnSig String LTy := { params := [("k", .shr, tok)], ret := .owned .bool }

/-- `sink(c: Cell) -> bool` takes a cell by value. -/
def sinkSig : FnSig String LTy := { params := [("c", .val, cell)], ret := .owned .bool }

/-- `both(x: &mut bool, y: &mut bool) -> bool`. -/
def bothSig : FnSig String LTy :=
  { params := [("x", .mut, .bool), ("y", .mut, .bool)], ret := .owned .bool }

def decls : Decls String LTy where
  sig
    | .fn "consume", _ => some consumeSig
    | .fn "peek", _ => some peekSig
    | .fn "sink", _ => some sinkSig
    | .fn "both", _ => some bothSig
    | _, _ => none
  levelsOk _ _ _ := True
  memberBounds _ _ := True
  erasable _ := False
  implements _ _ := False
  proves _ _ _ _ := False
  copy
    | .bool | .int _ _ _ => True
    | _ => False
  plain
    | .bool | .int _ _ _ => True
    | _ => False
  droppable _ := False
  fields
    | .named "Cell" [] [] _ => some [("v", .bool), ("own", tok)]
    | .named "Pair" [] [] _ => some [("a", cell), ("c", cell)]
    | _ => none
  dependedOn _ _ := False
  destructible _ _ := True
  variants
    | .bool => some [("true", []), ("false", [])]
    | _ => none
  union _ := none
  statics _ := none
  exitOf _ _ := none
  usize := 64
  complete _ := True

/-! ## A linear value is used once (`core.check.move`, `core.check.return`) -/

/-- `fn main(k: Tok) -> bool`. -/
def mainSig : FnSig String LTy := { params := [("k", .val, tok)], ret := .owned .bool }

def callConsume (binds : List String := []) : RVal String LTy :=
  .call { callee := .fn "consume" } [.val (.move (.loc "k"))] [] binds []

/-- `var x: bool; x := consume(move k); return (copy x)`: the token is used
once. -/
def useOnce : Stmt String LTy :=
  .var "x" .bool (.assign (.loc "x") callConsume (.ret (.copy (.loc "x")) []))

/-- Planted mistake: the token is moved twice. -/
def useTwice : Stmt String LTy :=
  .var "x" .bool (.assign (.loc "x") callConsume
    (.var "y" .bool (.assign (.loc "y") callConsume (.ret (.copy (.loc "x")) []))))

/-- Planted mistake: the token is only borrowed, so it is left whole at the
return. -/
def leak : Stmt String LTy :=
  .var "x" .bool (.assign (.loc "x")
    (.call { callee := .fn "peek" } [.shr (.loc "k")] [] [] []) (.ret (.copy (.loc "x")) []))

/-- Closes a side condition of a rule that the toy logic and the example
declarations decide. -/
macro "side" : tactic => `(tactic| first
  | rfl
  | (simp [State.fresh, State.names, State.lookup, State.addLocal, State.addLogic, State.held,
      State.exclusive, State.canWrite, State.canRead, State.owned,
      State.removeLocal, State.setContent, State.forget,
      DropSelf, toy, decls, Logic.substTy, Logic.siblings, CTy.subst, CTy.substAll, Decls.unsized, CTy.unsized,
      CTy.isLogical, RPlace.push, RPlace.prefixOf, Decls.fieldsOf, List.lookup, cell, pair, tok,
      flags, usize, Content.sharedOpenOn, Content.hasAnyOpen]; done)
  | decide)

example : FnChecks toy decls mainSig useOnce := by
  unfold FnChecks useOnce mainSig callConsume bodyStart pointersOf
  refine ⟨⟨rfl, fun h => nomatch h⟩, rfl, by simp [PointersNamed, pointersOf],
    (by simp), ?_⟩
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte]
  apply Checks.var <;> try side
  apply Checks.assign
  · exact PlaceOk.loc rfl
  · side
  · side
  · apply RValOk.call
    · apply Passes.intro
      · rfl
      · exact ⟨True.intro, rfl, fun _ _ h => h, rfl, True.intro, rfl, IndicesOk.nil, by simp [consumeSig]⟩
      · exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil,
          fun _ h => absurd h List.not_mem_nil⟩
      · exact fun _ _ h => absurd h List.not_mem_nil
      · intro h; simp_all
      · simp [Arg.instructionOnly]
      · apply ArgsOk.val
        · apply OperandOk.move
          · exact PlaceOk.loc rfl
          · side
          · rfl
          · exact fun h => h
          · rfl
          · side
          · exact ⟨_, "k", _, _, rfl, rfl, rfl, ⟨"k", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
        · exact OperandUses.move (PlaceOk.loc rfl)
        · rfl
        · exact ArgsOk.nil
      · exact LArgsOk.nil
      · intro e he; simp at he
      · intro e he; simp_all [FormsOk, consumeSig, sinkSig, bothSig]
      · exact ApartAll.cons ApartFrom.nil ApartAll.nil
    · rfl
    · rfl
    · rfl
    · exact WritesAll.nil
    · exact GivesOk.nil
    · show State.fresh _ "r"
      side
    · exact GivesOk.nil
  · side
  · exact ⟨_, "x", _, _, rfl, rfl, rfl, ⟨"x", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact fun _ ha => by simp at ha
  · apply OperandOk.copy
    · exact PlaceOk.loc rfl
    · trivial
    · rfl
    · exact fun h => h
    · side
  · side
  · exact ListedWhole.nil
  · intro e he
    simp [State.setContent, State.forget, State.addLocal, State.addLogic] at he
    rcases he with rfl | rfl <;> intro _ _
    · exact Discardable.moved
    · exact Discardable.plain trivial
  · side
  · side
  · rfl
  · exact JumpArgsOk.nil
  · intro e he; simp at he

/-- The second `consume` finds `k` moved-out: the first took it. -/
example : ¬ FnChecks toy decls mainSig useTwice := by
  intro h
  unfold FnChecks useTwice mainSig callConsume bodyStart pointersOf at h
  replace h := h.2.2.2.2
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte] at h
  cases h with | var _ _ _ h =>
  cases h with | assign hpx _ _ hr _ hw h =>
  obtain ⟨rfl, _, _⟩ := hpx.loc_inv
  cases hr with
  | exitCall _ hx => simp [decls] at hx
  | call hp _ _ _ hws hg0 _ hg =>
  cases hp with | intro hf _ _ _ _ _ ha hl _ _ _ =>
  simp [decls] at hf; subst hf
  cases ha with | val ho _ _ ha =>
  cases ha
  cases hl
  cases ho with | move hp0 _ _ _ _ _ hw0 =>
  obtain ⟨rfl, _, hl0⟩ := hp0.loc_inv
  simp [State.lookup, State.addLocal] at hl0
  obtain ⟨_, _, _, hr0, hl1, hrep0, rfl⟩ := hw0.here rfl (by simp [RPlace.push, otherSide, leftSide, rightSide])
  cases hr0
  simp [State.lookup, State.addLocal] at hl1; subst hl1
  cases hrep0
  cases hws
  cases hg0
  cases hg
  obtain ⟨_, _, _, hrx, _, _, rfl⟩ := hw.here rfl (by simp [RPlace.push, otherSide, leftSide, rightSide])
  cases hrx
  cases h with | var _ _ _ h =>
  cases h with | assign _ _ _ hr _ _ _ =>
  cases hr with
  | exitCall _ hx => simp [decls] at hx
  | call hp _ _ _ _ _ _ _ =>
  cases hp with | intro hf _ _ _ _ _ ha _ _ _ _ =>
  simp [decls] at hf; subst hf
  cases ha with | val ho _ _ _ =>
  cases ho with | move hp0 _ _ _ _ _ _ =>
  obtain ⟨_, _, hl0⟩ := hp0.loc_inv
  simp [State.lookup, State.setContent, State.forget, State.addLocal, State.addLogic] at hl0

/-- `peek` only borrows `k`, so it is still whole at the return, and a
`Tok` is not plain. -/
example : ¬ FnChecks toy decls mainSig leak := by
  intro h
  unfold FnChecks leak mainSig bodyStart pointersOf at h
  replace h := h.2.2.2.2
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte] at h
  cases h with | var _ _ _ h =>
  cases h with | assign hpx _ _ hr _ hw h =>
  obtain ⟨rfl, _, _⟩ := hpx.loc_inv
  cases hr with
  | exitCall _ hx => simp [decls] at hx
  | call hp _ _ _ hws hg0 _ hg =>
  cases hp with | intro hf _ _ _ _ _ ha hl _ _ _ =>
  simp [decls] at hf; subst hf
  cases ha with | shr _ _ _ ha =>
  cases ha
  cases hl
  cases hws
  cases hg0
  cases hg
  obtain ⟨_, _, _, hrx, _, _, rfl⟩ := hw.here rfl (by simp [RPlace.push, otherSide, leftSide, rightSide])
  cases hrx
  cases h with | ret _ _ _ _ ho _ _ hd _ _ _ _ _ =>
  cases ho with | copy _ _ _ _ _ =>
  have := hd ("k", { ty := tok, content := .whole "k" })
    (by simp [State.setContent, State.forget, State.addLocal, State.addLogic, toy]) rfl rfl
  cases this with
  | plain hplain => exact hplain

/-! ## Opening and closing a struct (`core.check.unpack`, `core.check.move`,
`core.check.assign`, `core.check.pack`) -/

/-- `fn f(b: Cell) -> Cell`. -/
def cellSig : FnSig String LTy := { params := [("b", .val, cell)], ret := .owned cell }

def own : Place String LTy := .field (.loc "b") "own"

/-- `unpack b; var k: Tok; k := move b.own; b.own := move k; pack b;
return (move b)`: the token is back in its field at the `pack`. -/
def roundTrip : Stmt String LTy :=
  .unpack (.loc "b") (.var "k" tok (.assign (.loc "k") (.use (.move own))
    (.assign own (.use (.move (.loc "k"))) (.pack (.loc "b") [] (.ret (.move (.loc "b")) [])))))

/-- Planted mistake: the token is not put back, so a field is moved-out at
the `pack`. -/
def packWithoutPut : Stmt String LTy :=
  .unpack (.loc "b") (.var "k" tok (.assign (.loc "k") (.use (.move own))
    (.pack (.loc "b") [] (.ret (.move (.loc "b")) []))))

example : FnChecks toy decls cellSig roundTrip := by
  unfold FnChecks roundTrip cellSig own bodyStart pointersOf
  refine ⟨⟨rfl, fun h => nomatch h⟩, rfl, by simp [PointersNamed, pointersOf],
    (by simp), ?_⟩
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte]
  apply Checks.unpack
  · exact PlaceOk.loc rfl
  · rfl
  · exact fun h => h
  · exact fun h => h
  · side
  · exact ⟨_, "b", _, _, rfl, rfl, rfl, ⟨"b", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  apply Checks.var <;> try side
  apply Checks.assign
  · exact PlaceOk.loc rfl
  · side
  · side
  · apply RValOk.use
    apply OperandOk.move
    · exact PlaceOk.openField (PlaceOk.loc rfl) rfl
    · side
    · rfl
    · exact fun h => h
    · rfl
    · side
    · exact ⟨_, "b", _, _, rfl, rfl, rfl, ⟨"b", _, _, rfl, rfl, Replace.opened rfl Replace.here, rfl⟩, .nil⟩
  · side
  · exact ⟨_, "k", _, _, rfl, rfl, rfl, ⟨"k", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  apply Checks.assign
  · exact PlaceOk.openField (PlaceOk.loc rfl) rfl
  · side
  · side
  · apply RValOk.use
    apply OperandOk.move
    · exact PlaceOk.loc rfl
    · side
    · rfl
    · exact fun h => h
    · rfl
    · side
    · exact ⟨_, "k", _, _, rfl, rfl, rfl, ⟨"k", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  · side
  · exact ⟨_, "b", _, _, rfl, rfl, rfl, ⟨"b", _, _, rfl, rfl, Replace.opened rfl Replace.here, rfl⟩, .nil⟩
  apply Checks.pack (ts := ["b.v", "b.own"])
  · exact PlaceOk.loc rfl
  · rfl
  · exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  · rfl
  · exact .cons (by simp; rfl) (.cons (by simp; rfl) .nil)
  · intro c hc U hU
    simp at hc
    rcases hc with rfl | rfl <;> simp [tok, List.lookup] at hU <;> subst hU <;> side
  · side
  · exact ⟨_, "b", _, _, rfl, rfl, rfl, ⟨"b", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact fun _ ha => by simp at ha
  · apply OperandOk.move
    · exact PlaceOk.loc rfl
    · side
    · rfl
    · exact fun h => h
    · rfl
    · side
    · exact ⟨_, "b", _, _, rfl, rfl, rfl, ⟨"b", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  · side
  · exact ListedWhole.nil
  · intro e he
    simp [State.setContent, State.forget, State.addLocal, State.addLogic] at he
    rcases he with rfl | rfl <;> intro _ _ <;> exact Discardable.moved
  · side
  · side
  · rfl
  · exact JumpArgsOk.nil
  · intro e he; simp at he

/-- `pack` finds the field `own` moved-out. -/
example : ¬ FnChecks toy decls cellSig packWithoutPut := by
  intro h
  unfold FnChecks packWithoutPut cellSig own bodyStart pointersOf at h
  replace h := h.2.2.2.2
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte] at h
  cases h with
  | unpackNew hp _ _ _ _ _ =>
    obtain ⟨_, _, hl⟩ := hp.loc_inv
    simp [State.lookup] at hl
  | unpack hp hf _ _ _ hw h =>
  obtain ⟨rfl, _, hl⟩ := hp.loc_inv
  simp [State.lookup] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  simp [decls, Decls.fieldsOf, cell] at hf; subst hf
  obtain ⟨_, _, _, hr, hl, hrep, rfl⟩ := hw.here rfl (by simp [RPlace.push, otherSide, leftSide, rightSide])
  cases hr
  simp [State.lookup] at hl; subst hl
  cases hrep
  cases h with | var _ _ _ h =>
  cases h with | assign hpk _ _ hu _ hw h =>
  obtain ⟨rfl, _, _⟩ := hpk.loc_inv
  cases hu with | use ho =>
  cases ho with | move hp _ _ _ _ _ hw0 =>
  obtain ⟨_, _, _, hp0, rfl, hcase⟩ := hp.field_inv
  obtain ⟨rfl, _, hl⟩ := hp0.loc_inv
  simp [State.lookup, State.setContent, State.forget, State.addLocal] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  obtain ⟨_, _, _, hr, hl, hrep, rfl⟩ := hw0.here rfl (by simp [RPlace.push, otherSide, leftSide, rightSide])
  cases hr
  simp [State.lookup, State.setContent, State.forget, State.addLocal] at hl; subst hl
  cases hrep with | opened hf hrep =>
  cases hrep
  obtain ⟨_, _, _, hr, hl, hrep, rfl⟩ := hw.here rfl (by simp [RPlace.push, otherSide, leftSide, rightSide])
  cases hr
  simp [State.lookup, State.setContent, State.forget, State.addLocal, List.lookup] at hl; subst hl
  cases hrep
  cases h with
  | pack hp _ _ _ hall _ _ _ _ =>
    obtain ⟨rfl, _, hl⟩ := hp.loc_inv
    simp [State.lookup, State.setContent, State.forget, State.addLocal, RPlace.push,
      RPlace.prefixOf] at hl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
    cases hall with | cons _ hall =>
    cases hall with | cons hown _ =>
    simp at hown
  | packAny hp =>
    obtain ⟨rfl, _, hl⟩ := hp.loc_inv
    simp [State.lookup, State.setContent, State.forget, State.addLocal, RPlace.push,
      RPlace.prefixOf] at hl

/-! ## A field of a whole struct is not moved (`core.check.move`,
`core.check.destruct`, `core.check.end`) -/

/-- `fn first(p: Pair) -> Cell`. -/
def pairSig : FnSig String LTy := { params := [("p", .val, pair)], ret := .owned cell }

/-- `destruct p; var t: bool; t := sink(move p.c); end t; return (move p.a)`:
the struct is taken apart, and each field goes somewhere. -/
def takeApart : Stmt String LTy :=
  .destruct (.loc "p") (.var "t" .bool (.assign (.loc "t")
    (.call { callee := .fn "sink" } [.val (.move (.field (.loc "p") "c"))] [] [] [])
    (.endE "t" (.ret (.move (.field (.loc "p") "a")) []))))

/-- Planted mistake: a field is moved out of a struct that is still whole. -/
def moveField : Stmt String LTy := .ret (.move (.field (.loc "p") "a")) []

example : FnChecks toy decls pairSig takeApart := by
  unfold FnChecks takeApart pairSig bodyStart pointersOf
  refine ⟨⟨rfl, fun h => nomatch h⟩, rfl, by simp [PointersNamed, pointersOf],
    (by simp), ?_⟩
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte]
  apply Checks.destruct
  · exact PlaceOk.loc rfl
  · rfl
  · trivial
  · exact ⟨"p", _, rfl, rfl, rfl⟩
  · side
  · exact ⟨_, "p", _, _, rfl, rfl, rfl, ⟨"p", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  apply Checks.var <;> try side
  apply Checks.assign
  · exact PlaceOk.loc rfl
  · side
  · side
  · apply RValOk.call
    · apply Passes.intro
      · rfl
      · exact ⟨True.intro, rfl, fun _ _ h => h, rfl, True.intro, rfl, IndicesOk.nil, by simp [sinkSig]⟩
      · exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil,
          fun _ h => absurd h List.not_mem_nil⟩
      · exact fun _ _ h => absurd h List.not_mem_nil
      · intro h; simp_all
      · simp [Arg.instructionOnly]
      · apply ArgsOk.val
        · apply OperandOk.move
          · exact PlaceOk.openField (PlaceOk.loc rfl) rfl
          · side
          · rfl
          · exact fun h => h
          · rfl
          · side
          · exact ⟨_, "p", _, _, rfl, rfl, rfl, ⟨"p", _, _, rfl, rfl, Replace.opened rfl Replace.here, rfl⟩, .nil⟩
        · exact OperandUses.move (PlaceOk.openField (PlaceOk.loc rfl) rfl)
        · rfl
        · exact ArgsOk.nil
      · exact LArgsOk.nil
      · intro e he; simp at he
      · intro e he; simp_all [FormsOk, consumeSig, sinkSig, bothSig]
      · exact ApartAll.cons ApartFrom.nil ApartAll.nil
    · rfl
    · rfl
    · rfl
    · exact WritesAll.nil
    · exact GivesOk.nil
    · show State.fresh _ "r"
      side
    · exact GivesOk.nil
  · side
  · exact ⟨_, "t", _, _, rfl, rfl, rfl, ⟨"t", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  apply Checks.endE
  · rfl
  · rfl
  · exact Discardable.plain trivial
  · side
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact fun _ ha => by simp at ha
  · apply OperandOk.move
    · exact PlaceOk.openField (PlaceOk.loc rfl) rfl
    · side
    · rfl
    · exact fun h => h
    · rfl
    · side
    · exact ⟨_, "p", _, _, rfl, rfl, rfl, ⟨"p", _, _, rfl, rfl, Replace.opened rfl Replace.here, rfl⟩, .nil⟩
  · side
  · exact ListedWhole.nil
  · intro e he
    simp [State.setContent, State.forget, State.removeLocal, State.addLocal, State.addLogic,
      RPlace.push, RPlace.prefixOf] at he
    subst he
    intro _ _
    refine Discardable.opened rfl ?_
    intro e he
    simp at he
    rcases he with rfl | rfl <;> exact Discardable.moved
  · side
  · side
  · rfl
  · exact JumpArgsOk.nil
  · intro e he; simp at he

/-- Inside a whole value only a whole part is replaced, so `p.a` cannot
become moved-out. -/
example : ¬ FnChecks toy decls pairSig moveField := by
  intro h
  unfold FnChecks moveField pairSig bodyStart pointersOf at h
  replace h := h.2.2.2.2
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte] at h
  cases h with | ret _ _ _ _ ho _ _ _ _ _ _ _ _ =>
  cases ho with | move hp _ _ _ _ _ hw =>
  obtain ⟨_, _, _, hp0, rfl, _⟩ := hp.field_inv
  obtain ⟨rfl, _, hl⟩ := hp0.loc_inv
  simp [State.lookup] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  obtain ⟨_, _, _, hr, hl, hrep, _⟩ := hw.here rfl (by simp [RPlace.push, otherSide, leftSide, rightSide])
  cases hr
  simp [State.lookup] at hl; subst hl
  cases hrep

/-! ## Two parts of one array (`core.check.element`, `core.check.apart`,
`core.check.call.part`) -/

/-- `fn pick(a: &mut [bool; 2], i: usize, j: usize;
pi: @(i < 2), pj: @(j < 2), pn: @(i !== j)) -> bool`. -/
def pickSig : FnSig String LTy :=
  { params := [("a", .mut, flags), ("i", .val, usize), ("j", .val, usize)]
    needs := [{ name := "pi", ty := .prop "i < 2" }, { name := "pj", ty := .prop "j < 2" },
              { name := "pn", ty := .prop "i != j" }]
    ret := .owned .bool }

def at_ (i pr : String) : Place String LTy := .elem (.loc "a") (.copy (.loc i)) pr

/-- `var r: bool; r := both(&mut a[copy i; pi], &mut a[copy j; pj]) apart (us);
return (copy r)`. -/
def callBoth (us : List String) : Stmt String LTy :=
  .var "r" .bool (.assign (.loc "r")
    (.call { callee := .fn "both" } [.mut (at_ "i" "pi"), .mut (at_ "j" "pj")] [] [] us)
    (.ret (.copy (.loc "r")) []))

/-- An element passed by `&mut` covers no array: it gets the fresh content
itself. -/
theorem ArgsOk.mutElem {Tm LT} [DecidableEq Tm] {K : Logic Tm LT} {D : Decls Tm LT}
    {S S2 p i h rp x T P t v as ps σ σ2 ws used held}
    (hp : PlaceOk K D S (.elem p i h) rp T (.whole t)) (hw : S.canWrite K rp)
    (hT : K.convTy S.logic [] T (K.substTy σ P)) (hv : S.fresh v)
    (rest : ArgsOk K D (S.addLogic [(v, K.snap T)]) as ps
      ((σ.bind x t).bind (finalName x) (K.var v)) S2 σ2 ws used held) :
    ArgsOk K D S (.mut (.elem p i h) :: as) ((x, .mut, P) :: ps) σ S2 σ2 ((rp, K.var v) :: ws)
      (.plain (rp, .mut) :: used) ((rp, .mut) :: held) :=
  .mut hp hw hT (.part fun _ _ _ h => nomatch h) hv rest

/-- With the proof that the indices differ, both elements are passed by
`&mut`, and afterwards `a` is its old content with the two parts replaced. -/
example : FnChecks toy decls pickSig (callBoth ["pn"]) := by
  unfold FnChecks callBoth pickSig at_ bodyStart pointersOf
  refine ⟨⟨rfl, fun h => nomatch h⟩, rfl, by simp [PointersNamed, pointersOf],
    (by simp), ?_⟩
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte]
  apply Checks.var <;> try side
  apply Checks.assign
  · exact PlaceOk.loc rfl
  · side
  · side
  · apply RValOk.call
    · apply Passes.intro
      · rfl
      · exact ⟨True.intro, rfl, fun _ _ h => h, rfl, True.intro, rfl, IndicesOk.nil, by simp [bothSig]⟩
      · exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil,
          fun _ h => absurd h List.not_mem_nil⟩
      · exact fun _ _ h => absurd h List.not_mem_nil
      · intro h; simp_all
      · simp [Arg.instructionOnly]
      · apply ArgsOk.mutElem (v := "x'")
        · apply PlaceOk.elem (PlaceOk.loc rfl) rfl
          · apply OperandOk.copy (PlaceOk.loc rfl) trivial rfl (fun h => h)
            side
          · exact Or.inl (by decide)
        · side
        · rfl
        · side
        apply ArgsOk.mutElem (v := "y'")
        · apply PlaceOk.elem (PlaceOk.loc rfl) rfl
          · apply OperandOk.copy (PlaceOk.loc rfl) trivial rfl (fun h => h)
            side
          · exact Or.inl (by decide)
        · side
        · rfl
        · side
        exact ArgsOk.nil
      · exact LArgsOk.nil
      · intro e he; simp at he
      · intro e he; simp_all [FormsOk, consumeSig, sinkSig, bothSig]
      · exact ApartAll.cons
          (ApartFrom.proved (P := .prop "i != j") (by simp [Use.plain])
            (PlaceSep.paths rfl (PathSep.elems (by decide))) (Or.inl (by decide)) ApartFrom.nil)
          (ApartAll.cons ApartFrom.nil ApartAll.nil)
    · rfl
    · rfl
    · rfl
    · refine WritesAll.cons ⟨_, "a", _, _, rfl, rfl, rfl, ⟨"a", _, _, rfl, rfl, Replace.part (Through.elem (t := "a") rfl .nil), rfl⟩, .nil⟩
        (WritesAll.cons ⟨_, "a", _, _, rfl, rfl, rfl, ⟨"a", _, _, rfl, rfl, Replace.part (Through.elem (t := "a") rfl .nil), rfl⟩, .nil⟩
          WritesAll.nil)
    · exact GivesOk.nil
    · show State.fresh _ "r'"
      side
    · exact GivesOk.nil
  · side
  · exact ⟨_, "r", _, _, rfl, rfl, rfl, ⟨"r", _, _, rfl, rfl, Replace.here, rfl⟩, .nil⟩
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact fun _ ha => by simp at ha
  · apply OperandOk.copy (PlaceOk.loc rfl) trivial rfl (fun h => h)
    side
  · side
  · exact ListedWhole.cons (PlaceOk.loc rfl) trivial ListedWhole.nil
  · intro e he
    simp [State.setContent, State.forget, State.addLocal, State.addLogic, RPlace.push,
      RPlace.prefixOf] at he
    rcases he with rfl | rfl | rfl | rfl <;> intro h
    · cases h
    all_goals exact fun _ => Discardable.plain trivial
  · side
  · side
  · rfl
  · exact JumpArgsOk.nil
  · intro e he; simp at he

/-- Without it, the two elements overlap and neither is passed by `&`. -/
example : ¬ FnChecks toy decls pickSig (callBoth []) := by
  intro h
  unfold FnChecks callBoth pickSig at_ bodyStart pointersOf at h
  replace h := h.2.2.2.2
  simp only [FnSig.called, Bool.false_eq_true, ↓reduceIte] at h
  cases h with | var _ _ _ h =>
  cases h with | assign _ _ _ hr _ _ _ =>
  cases hr with
  | exitCall _ hx => simp [decls] at hx
  | call hp _ _ _ _ _ _ _ =>
  cases hp with | intro hf _ _ _ _ _ ha hl _ _ hap =>
  simp [decls] at hf; subst hf
  cases ha with | «mut» hp1 _ _ _ _ ha =>
  cases ha with | «mut» hp2 _ _ _ _ ha =>
  cases ha
  cases hl
  obtain ⟨_, _, _, _, _, _, _, hq1, _, ho1, _, rfl, _⟩ := hp1.elem_inv
  obtain ⟨_, _, _, _, _, _, _, hq2, _, ho2, _, rfl, _⟩ := hp2.elem_inv
  obtain ⟨rfl, _, _⟩ := hq1.loc_inv
  obtain ⟨rfl, _, _⟩ := hq2.loc_inv
  obtain ⟨_, _, hi, _, _⟩ := ho1.copy_inv
  obtain ⟨_, _, hj, _, _⟩ := ho2.copy_inv
  obtain ⟨_, _, hi⟩ := hi.loc_inv
  obtain ⟨_, _, hj⟩ := hj.loc_inv
  simp [State.lookup, State.addLocal, State.addLogic, List.lookup] at hi hj
  obtain ⟨_, _, rfl⟩ := hi
  obtain ⟨_, _, rfl⟩ := hj
  cases hap with | cons hfrom _ =>
  cases hfrom with
  | shared h1 _ => cases h1
  | merged hw _ => cases hw
  | disjoint hsep _ =>
    cases hsep with
    | roots hne => exact hne rfl
    | paths _ hpath =>
      simp [RPlace.push] at hpath
      rcases hpath.elems_inv with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
      · cases h

/-! RFC 0240. Isolate the cross-edge premise from per-edge typing.
The parent starts whole, so the original component is a projection. -/
namespace Retention
private def base : State String LTy :=
  { locals := [("p", { ty := pair, content := .whole "p" })] }

private def parts (t : String) (T : Ty := cell) : Content String LTy :=
  .opened [("a",cell,.moved), ("c",T,.whole t)] false

private def edge (label t : String) : String × State String LTy :=
  (label, { locals := [("p", { ty := pair, content := parts t })] })

private theorem oneLeaf (j : String) (es : Transfers String LTy) (t : String) (T : Ty) :
    Retains toy decls base j es [("p", parts t T)] ↔
      (cell = T → (∀ e ∈ es, e.1 = j →
        (fieldAt toy decls e.2 "p" ["c"]).map Prod.snd = some (.whole "p.c")) → t = "p.c") := by
  have leaves : ((parts t T).wholePaths .bool []).zip ((parts t T).wholeLeaves .bool) =
      [((["c"],T),(t,T))] := by simp [parts, Content.wholePaths, Content.wholeLeaves, List.zip]
  simp only [Retains, List.forall_mem_cons, leaves]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, by simp⟩, by simp⟩⟩

example : ¬ Retains toy decls base "j" [edge "j" "p.c", edge "j" "p.c"] [("p", parts "fresh")] := by
  rw [oneLeaf]
  intro h
  have := h rfl (by simp only [List.forall_mem_cons]; exact ⟨fun _ => rfl, fun _ => rfl, by simp⟩)
  contradiction

example : ¬ Retains toy decls base "l.exit" [edge "l.exit" "p.c", edge "l" "new"]
    [("p", parts "fresh")] := by
  rw [oneLeaf]
  intro h
  have := h rfl (by
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => rfl, fun bad => False.elim ((by decide : "l" ≠ "l.exit") bad), by simp⟩)
  contradiction

example (other : String) : Retains toy decls base "j" [edge "j" "new", edge "j" other] [("p", parts "fresh")] := by
  rw [oneLeaf]
  intro _ h
  have bad := h _ (.head _) rfl
  have : "new" = "p.c" := Content.whole.inj (Option.some.inj bad)
  contradiction

example : Retains toy decls base "j" [edge "j" "p.c", edge "j" "new"] [("p", parts "fresh")] := by
  rw [oneLeaf]
  intro _ h
  have bad := h _ (.tail _ (.head _)) rfl
  have : "new" = "p.c" := Content.whole.inj (Option.some.inj bad)
  contradiction

example : Retains toy decls base "j" [edge "j" "p.c"] [("p", parts "fresh" .bool)] := by
  rw [oneLeaf]
  intro bad
  cases bad

end Retention

end Proverb.CoreSpec.Examples
