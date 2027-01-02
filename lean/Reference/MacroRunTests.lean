import Reference.MacroRun

/-! Mirrors the expression programs in compiler/crates/eval/tests/forms.rs.
The tree representation counts every logical copy even when the compiler
stores one application and several edges to it. -/
namespace Reference.MacroRun.Tests
open Proverb.CoreSpec Proverb.CoreSpec.Erase Proverb.CoreSpec.TreeRun

private def readArg (i : Nat) : IArg := .value (.read ⟨.local i, []⟩)
private def pair (i : Nat) : IStmt :=
  .assign ⟨.local 1, []⟩ (.call "quote" [readArg i, readArg i])
private def ret : IStmt := .ret (.read ⟨.local 1, []⟩)
private def twice : IFunction := {
  name := "twice", cAbi := false, params := [(0, .value)], result := .unit
  locals := [("x", .unit), ("t", .unit)]
  body := some (.block [pair 0, ret]) }
private def quad : IFunction := { twice with name := "quad", body := some (.block [
  .assign ⟨.local 1, []⟩ (.call "twice" [readArg 0]), pair 1, ret]) }
private def make : IFunction := { twice with
  name := "quote",
  params := [(0, .value), (1, .value)], body := none }
private def p : IProgram := {
  statics := [], structs := [], enums := [], functions := [quad, twice, make, make] }
private def q : Quote := ⟨2, 17, 2⟩

private def inner : Val → Bool
  | .made 18 #[.made 0 #[], .made 0 #[]] => true
  | _ => false

#guard match expand p "quad" [q] [.code] { steps := 23, bytes := 4 * 64, depth := 2 } with
  | .ok (.returned (.made 18 #[a, b]), used) =>
    inner a && inner b && used.steps == 23 && used.bytes == 4 * 64 && used.depth == 2
  | _ => false
#guard match expand p "twice" [q] [.code] with
  | .ok (.returned v, used) => inner v && used.steps == 7 && used.depth == 1
  | _ => false

private def over (b : Budget) (bound : Bound) : Bool :=
  match expand p "quad" [q] [.code] b with
  | .ok (.over which, _) => which == bound
  | _ => false
#guard over { steps := 22 } .steps
#guard over { depth := 1 } .depth

private def rejected (qs : List Quote) : Bool :=
  match expand p "quad" qs [.code] with
  | .error _ => true
  | _ => false

#guard rejected []
#guard rejected [q,q]
#guard rejected [{q with holes := 1}]
#guard rejected [⟨1, 17, 1⟩]
#guard rejected [{q with function := 3}]

-- A requirement is observed even if its result is discarded. An
-- untaken call contributes nothing and a failed run publishes no log.
private def discardQuote (execute : Bool) : IProgram :=
  let branch := IStmt.ite (.bool execute) (pair 0) (.block [])
  { p with functions := [{ twice with body := some (.block [
      branch, .ret (.read ⟨.local 0, []⟩)]) }, make] }

private def observe (execute : Bool) (budget : Budget := {}) :=
  expandObserved [1] (discardQuote execute) "twice" [{ q with function := 1 }] [.code] budget

#guard match observe true with
  | .ok ((.returned (.made 0 #[]), _), #[v]) => inner v
  | _ => false
#guard match observe false with
  | .ok ((.returned (.made 0 #[]), _), #[]) => true
  | _ => false
#guard match observe true { steps := 3 } with
  | .ok ((.over .steps, _), #[]) => true
  | _ => false
#guard match expandObserved [2] p "quad" [q] [.code] { steps := 23, bytes := 4 * 64, depth := 2 } with
  | .ok ((.returned _, u), #[v,_]) => inner v && u.steps == 23 && u.depth == 2
  | _ => false

-- A bad call in an untaken branch only invalidates roots that reach it.
private def bad : IProgram := { p with functions := [
  { quad with body := some (.ite (.bool true) (.ret (.read ⟨.local 0, []⟩))
    (.assign ⟨.local 1, []⟩ (.call "other" [readArg 0, readArg 0]))) },
  twice, make, {make with name := "other"}] }
#guard match expand bad "quad" [q] [.code] with
  | .error "no supplied implementation of other" => true
  | _ => false
#guard match expand bad "twice" [q] [.code] with
  | .ok (.returned v, _) => inner v
  | _ => false

private def literal (ty : IType) (arg : Input) (budget : Budget := {}) :=
  let f := { twice with
    name := "literal", result := .u32, locals := [("x", ty), ("t", .u32)],
    body := some (.block [.assign ⟨.local 1, []⟩ (.call "make" [readArg 0]), ret]) }
  let program := { p with functions := [f, {f with name := "make", body := none}] }
  expand program "literal" [⟨1, 17, 1⟩] [arg] budget

#guard match literal .bool (.flag false) { bytes := 2 * 64 } with
  | .ok (.returned (.made 18 #[.bool false]), u) =>
    u.steps == 4 && u.bytes == 2 * 64 && u.depth == 1
  | _ => false
#guard match literal .u32 (.u32 (2^32 - 1)) with
  | .ok (.returned (.made 18 #[.int n]), _) => n == 2^32 - 1
  | _ => false
#guard match literal .bool (.flag true) { bytes := 2 * 64 - 1 } with
  | .ok (.over .bytes, _) => true
  | _ => false
#guard match literal .u32 (.u32 (2^32)) with
  | .error _ => true
  | _ => false
#guard match literal .bool .code with
  | .error _ => true
  | _ => false

-- A single ordinary loop folds the fields from right to left. Neither
-- the evaluator nor the registered operations know about the fold.
private def foldFields : IProgram :=
  let f : IFunction := {
    name := "main", cAbi := false, params := [(0,.value), (1,.value)], result := .unit
    locals := [("acc", .unit), ("cursor", .unit), ("next", .enum "Option"),
               ("field", .unit), ("index", .u32)]
    body := some (.block [
      .assign ⟨.local 1, []⟩ (.call "rev" [readArg 1]),
      .loop 0 (.block [
        .assign ⟨.local 2, []⟩ (.call "get" [readArg 1, .value (.u32 0)]),
        .case (.read ⟨.local 2, []⟩) [
          (0, [3], .block [
            .assign ⟨.local 0, []⟩ (.call "pair" [readArg 0, readArg 3]),
            .assign ⟨.local 1, []⟩ (.call "tail" [readArg 1])]),
          (1, [], .ret (.read ⟨.local 0, []⟩))]])]) }
  let op := fun name (ps : List Nat) result =>
    { f with name, params := ps.map (·, .value), result, body := none }
  { p with
    enums := [("Option", [("Some", [.unit]), ("None", [])])]
    functions := [f, op "rev" [1] .unit, op "get" [1,4] (.enum "Option"),
                  op "pair" [0,3] .unit, op "tail" [1] .unit] }

private def foldRun (n steps : Nat) (get : ArrayOp := .get 0 1) :=
  expand foldFields "main" [⟨3,9,2⟩] [.code, .fields n] { steps, bytes := 6 * 64, depth := 1 }
    [(1,.rev), (2,get), (4,.tail)]

private def result (tag first : Nat) : Nat → Val → Bool
  | 0, .made 0 #[] => true
  | k+1, .made t #[acc, .made i #[]] =>
    t == tag && i == first && result tag (first+1) k acc
  | _, _ => false

private def foldCorrect (n : Nat) : Bool :=
  let steps := 6 + 11*n + 2*n*n
  match foldRun n steps, foldRun n (steps - 1) with
  | .ok (.returned v, u), .ok (.over .steps, _) =>
    u.steps == steps && u.bytes == 6 * 64 && u.depth == 1 && result (n+2+9) 2 n v
  | _, _ => false

#guard [0,1,2,4,8].all foldCorrect
#guard match foldRun 1 100 (.get 1 0) with
  | .error _ => true
  | _ => false

-- The first and third inputs are retained. Reading the reversed result
-- must recover the third original handle, not a renumbered input.
private def sparse (steps : Nat) (add : ArrayOp := .append) :=
  let f : IFunction := {
    name := "select", cAbi := false, params := [(0,.value),(1,.value),(2,.value),(3,.value)]
    result := .unit
    locals := [("a", .unit), ("b", .unit), ("c", .unit), ("source", .unit),
               ("out", .unit), ("item", .enum "Option"), ("i", .u32)]
    body := some (.block [
      .assign ⟨.local 4, []⟩ (.call "blank" [readArg 3]),
      .assign ⟨.local 4, []⟩ (.call "add" [readArg 4,readArg 0]),
      .assign ⟨.local 4, []⟩ (.call "add" [readArg 4,readArg 2]),
      .assign ⟨.local 4, []⟩ (.call "rev" [readArg 4]),
      .assign ⟨.local 5, []⟩ (.call "get" [readArg 4, .value (.u32 0)]),
      .case (.read ⟨.local 5, []⟩) [
        (0, [4], .ret (.read ⟨.local 4, []⟩)), (1, [], ret)]]) }
  let op := fun name (ps : List Nat) result =>
    { f with name, params := ps.map (·, .value), result, body := none }
  let program := { foldFields with functions := [f, op "blank" [3] .unit, op "add" [4,0] .unit,
    op "rev" [4] .unit, op "get" [4,6] (.enum "Option")] }
  expand program "select" [] [.code,.code,.code,.rest 3] { steps }
    [(1,.blank),(2,add),(3,.rev),(4,.get 0 1)]

#guard match sparse 100 with
  | .ok (.returned (.made 2 #[]), _) => true
  | _ => false
#guard match sparse 4 with
  | .ok (.over .steps, _) => true
  | _ => false
#guard match sparse 100 .rev with
  | .error "invalid compile-time array operation" => true
  | _ => false

-- A trailing pack occupies the range starting at the final parameter,
-- unlike a declaration view whose fields follow every parameter.
private def variadic (n : Nat) (op : ArrayOp := .len) :=
  let f : IFunction := {
    name := "main", cAbi := false, params := [(0,.value), (1,.value)], result := .unit
    locals := [("fixed", .unit), ("rest", .unit), ("n", .u32), ("result", .unit)]
    body := some (.block [
      .assign ⟨.local 2, []⟩ (.call "len" [readArg 1]),
      .assign ⟨.local 3, []⟩ (.call "build" [readArg 0, readArg 2]),
      .ret (.read ⟨.local 3, []⟩)]) }
  let program := { p with functions := [f,
    { f with name := "len", params := [(1,.value)], result := .u32, body := none },
    { f with name := "build", params := [(0,.value), (2,.value)], body := none }] }
  expand program "main" [⟨2,7,2⟩] [.code, .rest n] {} [(1,op)]

#guard [0,1,7,100].all fun n =>
  match variadic n with
  | .ok (.returned (.made t #[.made 0 #[], .int i]), u) =>
    t == n+1+7 && i == Int.ofNat n && u.steps == 7+n && u.bytes == 4 * 64 && u.depth == 1
  | _ => false
#guard match variadic (2^32-1) with
  | .error "invalid input range" => true
  | _ => false
#guard match variadic 0 .isEmpty with
  | .error "invalid compile-time array operation" => true
  | _ => false

-- Two creations from one spelling, but only one creation for both
-- references to the first binder. The spelling is not spliceable code.
private def names : IProgram :=
  let stub := fun (name : String) (n : Nat) => { make with
    name, params := (List.range n).map (·, .value)
    locals := List.replicate 4 ("", .unit) }
  let bind := fun i => IStmt.assign ⟨.local i, []⟩ (.call "new" [readArg 0])
  let entry := { stub "main" 0 with body := some (.block [
    .assign ⟨.local 0, []⟩ (.call "text" []), bind 1, bind 2,
    .assign ⟨.local 3, []⟩ (.call "triple" [readArg 1, readArg 2, readArg 1]),
    .ret (.read ⟨.local 3, []⟩)]) }
  { p with functions := [entry, stub "text" 0, stub "new" 1, stub "triple" 3] }

private def fresh (steps : Nat) :=
  expand names "main" [⟨3, 0, 3⟩] [] { steps, bytes := 4 * 64, depth := 1 }
    [] [(1, .literal "x"), (2, .variableOf)]

#guard match fresh 12 with
  | .ok (.returned (.made 0 #[.binder a "x", .binder b "x", .binder c "x"]), u) =>
    a != b && a == c && u.steps == 12 && u.bytes == 4 * 64 && u.depth == 1
  | _ => false
#guard match fresh 11 with
  | .ok (.over .steps, _) => true
  | _ => false

-- Header slots preserve source order. Written parameters receive a
-- fresh identity alongside explicit variable operands. A repeated
-- spelling in the body still resolves by declaration.
private def headerSlots (decls keys : List Nat) : Option (List (Nat × Nat)) := do
  guard (decls.length == keys.length && decls.eraseDups == decls && keys.eraseDups == keys)
  return decls.zip keys

#guard match fresh 12 with
  | .ok (.returned (.made _ #[.binder a _, .binder b _, .binder c _]), _) =>
    headerSlots [4, 9] [a, b] == some [(4,a), (9,b)] &&
    headerSlots [4, 9] [a, c] == none && headerSlots [4, 9] [a] == none
  | _ => false

private def withOptions (values : List (Option Val)) :=
  let f : IFunction := {
    name := "main", cAbi := false, params := [(0,.value), (1,.value), (2,.value)], result := .unit
    locals := [("subject", .unit), ("opts", .struct "Flags"), ("type", .unit)]
    body := some (.ite (.read ⟨.local 1, [.field 0]⟩)
      (.ret (.read ⟨.local 2, []⟩)) (.block [.assign ⟨.local 2, []⟩ (.call "quote" [readArg 2, readArg 2]), .ret (.read ⟨.local 2, []⟩)])) }
  let program := { p with
    functions := [f,make]
    structs := [("Flags", [("enabled", .bool), ("size", .enum "Maybe")])]
    enums := [("Maybe", [("None", []), ("Some", [.u32])])] }
  expand program "main" [⟨1,0,2⟩] [.fields 3, .options values, .code]

#guard match withOptions [some (.bool true), none] with
  | .ok (.returned (.made 2 #[]), _) => true
  | _ => false
#guard match withOptions [some (.bool false), some (.int 10)] with
  | .ok (.returned (.made 6 _), _) => true
  | _ => false
#guard match withOptions [none, none] with | .error _ => true | _ => false
#guard match withOptions [some (.bool true), some (.made 1 #[])] with | .error _ => true | _ => false

#guard fieldOrigin 3 2 4 == some 1
#guard fieldOrigin 3 2 2 == none
#guard fieldOrigin 3 2 5 == none
#guard attributeRow [(7,true), (7,false)] == none
#guard attributeRow [(7,true), (8,true)] == some [(7,true), (8,true)]
#guard hasAttribute 3 #[[], [7,8]] 4 7 == some true
#guard hasAttribute 3 #[[], [7,8]] 4 9 == some false
#guard hasAttribute 3 #[[], [7,8]] 3 7 == some false
#guard hasAttribute 3 #[[], [7,8]] 5 7 == none

#guard getAttribute 2 #[[], [(3, false), (4, true)]] 3 3 == some (some false)
#guard getAttribute 2 #[[], [(3, false)]] 3 4 == some none
#guard getAttribute 2 #[[], [(3, false)]] 1 3 == none

private def attributeProgram := { p with
  structs := [("Weight", [("value", .enum "Maybe"), ("enabled", .bool)])]
  enums := [("Maybe", [("None", []), ("Some", [.u32])])] }
private def weight := attributeRecord attributeProgram (.struct "Weight")
#guard match weight none with | some none => true | _ => false
#guard match weight (some [none, some (.bool true)]) with
  | some (some (.struct #[.enum 0 #[], .bool true])) => true
  | _ => false
#guard match weight (some [some (.int 40), some (.bool true)]) with
  | some (some (.struct #[.enum 1 #[.int 40], .bool true])) => true
  | _ => false
#guard (weight (some [some (.bool true), some (.bool true)])).isNone

private def styles := { p with
  structs := [("Opts", [("required", .enum "Style"), ("opt", .enum "Maybe")])]
  enums := [("Style", [("Camel", []), ("Snake", [])]),
            ("Maybe", [("Some", [.enum "Style"]), ("None", [])])] }
private def styleInput := attributeRecord styles (.struct "Opts")
#guard match styleInput (some [some (.label "Snake"), none]) with
  | some (some (.struct #[.enum 1 #[], .enum 1 #[]])) => true
  | _ => false
#guard match styleInput (some [some (.label "Camel"), some (.label "Snake")]) with
  | some (some (.struct #[.enum 0 #[], .enum 0 #[.enum 1 #[]]])) => true
  | _ => false
#guard (styleInput (some [none, none])).isNone
#guard (styleInput (some [some (.label "Unknown"), none])).isNone
#guard (styleInput (some [some (.int 0), none])).isNone

private def pairInput := attributeRecord { p with
  structs := [("Pair", [("values", .array .u32 2)])] } (.struct "Pair")
#guard match pairInput (some [repeatInput 2 2 (.int 3)]) with
  | some (some (.struct #[.array #[.int 3, .int 3]])) => true
  | _ => false
#guard (repeatInput 1000000000 2 (.int 3)).isNone
#guard (pairInput (some [some (.array #[.int 1])])).isNone
#guard (pairInput (some [some (.array #[.int 1, .bool true])])).isNone

private def nestedProgram := { p with
  structs := [("Outer", [("inner", .struct "Inner")]),
              ("Inner", [("n", .u32), ("enabled", .bool)])] }
private def nestedInput := attributeRecord nestedProgram (.struct "Outer")
#guard match nestedInput (some [some (.struct #[.int 4, .bool true])]) with
  | some (some (.struct #[.struct #[.int 4, .bool true]])) => true
  | _ => false
#guard (nestedInput (some [some (.struct #[.bool true, .int 4])])).isNone
#guard (nestedInput (some [some (.struct #[.int 4])])).isNone

#guard attributeSteps [(7,3), (9,1)] 7 false == 2
#guard attributeSteps [(7,3), (9,1)] 7 true == 7
#guard attributeSteps [(7,3), (9,1)] 8 true == 3

#guard subjectOrigin 1 3 0 (.pack 3 0 false) == some 1
#guard subjectOrigin 1 3 2 (.pack 4 1 false) == none
#guard subjectOrigin 1 3 2 (.pack 3 2 true) == none

-- A helper may return an error as ordinary data to a total entry.
private def handled (tag : Nat) :=
  let helper : IFunction := { twice with
    name := "helper", result := .enum "Result"
    locals := [("arg", .unit), ("result", .enum "Result")]
    body := some (.block [.assign ⟨.local 1, []⟩ (.enum "Result" tag [.read ⟨.local 0, []⟩]), ret]) }
  let entry : IFunction := { twice with
    name := "handle"
    locals := [("arg", .unit), ("result", .enum "Result"), ("payload", .unit), ("fallback", .unit)]
    body := some (.block [
      .assign ⟨.local 1, []⟩ (.call "helper" [readArg 0]),
      .case (.read ⟨.local 1, []⟩) [
        (0, [2], .ret (.read ⟨.local 2, []⟩)),
        (1, [2], .block [.assign ⟨.local 3, []⟩ (.call "quote" [readArg 2, readArg 2]),
                         .ret (.read ⟨.local 3, []⟩)])]]) }
  expand { p with
                  functions := [entry, helper, make]
                  enums := [("Result", [("Ok", [.unit]), ("Err", [.unit])])] } "handle" [q] [.code]

#guard match handled 0 with | .ok (.returned (.made 0 #[]), _) => true | _ => false
#guard match handled 1 with | .ok (.returned v, _) => inner v | _ => false

#guard match entryResult 1 0 (.enum 1 #[.made 2 #[]]) with
  | .ok (.ok (.made 2 _)) => true
  | _ => false
#guard match entryResult 0 1 (.enum 1 #[.label "refused"]) with
  | .ok (.error (.label "refused")) => true
  | _ => false
#guard (entryResult 0 1 (.enum 0 #[.int 3])).toOption.isNone

private def borrowedFlag (enabled : Bool) (array : Bool := false) :=
  let path : List Proj := if array then [.field 0, .element (.literal 1)] else [.field 0]
  let slot := if array then IType.array .bool 2 else .bool
  let input : Val := if array then .array #[.bool (!enabled), .bool enabled] else .bool enabled
  let helper : IFunction := {
    name := "enabled", cAbi := false, params := [(0,.shared)], result := .bool
    locals := [("flags", .struct "Flags")]
    body := some (.ret (.read ⟨.local 0, path⟩)) }
  let entry : IFunction := {
    name := "choose", cAbi := false, params := [(0,.value), (1,.value), (2,.value)], result := .unit
    locals := [("flags", .struct "Flags"), ("a", .unit), ("b", .unit), ("test", .bool)]
    body := some (.block [
      .assign ⟨.local 3, []⟩ (.call "enabled" [.shared ⟨.local 0, []⟩]),
      .ite (.read ⟨.local 3, []⟩) (.ret (.read ⟨.local 1, []⟩)) (.ret (.read ⟨.local 2, []⟩))]) }
  let program := { p with functions := [entry, helper], structs := [("Flags", [("enabled", slot)])] }
  expand program "choose" [] [.options [some input], .code, .code]

#guard match borrowedFlag true, borrowedFlag false with
  | .ok (.returned (.made 1 _), _), .ok (.returned (.made 2 _), _) => true
  | _, _ => false

-- Extracting the indexed read into a shared helper preserves the chosen code.
#guard match borrowedFlag true true, borrowedFlag false true with
  | .ok (.returned (.made 1 _), _), .ok (.returned (.made 2 _), _) => true
  | _, _ => false

-- A false left operand must not hide the right operand's dependency.
#guard observesAny #[[], [2], [3]] [0, 1] [3]
#guard !observesAny #[[], [2], [3]] [0] [3]
#guard observesAny #[] [4] [4]
#guard admitsInput #[[1], [2]] [0] [3] []
#guard !admitsInput #[[1], [2]] [0] [3] [2]
#guard !admitsInput #[[1], [2]] [0] [2] [3]
#guard admitsInput #[[1], [2]] [0] [3] [4]
#guard observesAny #[[1], [0, 2]] [0] [2]
#guard !observesAny #[[1], [0], [3]] [0] [3]

private def flags := bindOptions (α := Bool) [("prefix", false), ("upper", true)]
#guard (flags [("upper", true), ("prefix", false)]).toOption == some [some false, some true]
#guard (flags [("prefix", false)]).toOption == some [some false, none]
#guard (flags [("upper", true)]).toOption.isNone
#guard (flags [("prefix", true), ("prefix", false)]).toOption.isNone
#guard (flags [("prefix", true), ("other", false)]).toOption.isNone

end Reference.MacroRun.Tests
