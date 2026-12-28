import Reference.Place

/-! Typed fragments for the fixed-expression placement oracle. The fixtures
write out types and paths except in the final test of the table decoder.
They exercise the identities of binders, origins and uses independently
of any type inference or ownership checker. -/

namespace Reference.MacroPlaceTests
open Lean Reference.Place

private abbrev Fields := List (String × Json)
private def recd (s : String) (fs : Fields) : Json :=
  Json.mkObj [("s", s), ("f", Json.mkObj fs)]
private def tag (e c : String) (value : Json) : Json :=
  Json.mkObj [("e", e), ("c", c), ("v", value)]
private def named (e c : String) (fs : Fields) : Json :=
  Json.mkObj [("e", e), ("c", c), ("f", Json.mkObj fs)]
private def refId (n : String) (v : Json) : Json :=
  Json.mkObj [("n", n), ("v", v)]
private def node (i : Nat) := refId "NodeId" i
private def path (p : String) := refId "PathId" p
private def ty := Json.mkObj [("e", "Ty"), ("c", "bool")]
private def expr (i : Nat) (k : Json) (t := ty) : Json :=
  recd "Expr" [("kind", k), ("ty", t), ("node", node i), ("role", "runtime")]
private def decl (i : Nat) :=
  recd "LocalDecl" [("node", node i), ("ty", ty), ("name", "x"), ("mutable", false)]
private def readAt (i l : Nat) (mode := "copy") :=
  expr i (named "ExprKind" "use" [
    ("place", expr i (tag "ExprKind" "local" (localRef l))),
    ("mode", Json.mkObj [("e", "UseMode"), ("c", mode)])])
private def block (i : Nat) (tail : Json) (stmts : Array Json := #[]) :=
  recd "Block" [("node", node i), ("ty", ty), ("stmts", .arr stmts), ("tail", tail)]
private def binding (i l : Nat) (init : Json) :=
  let kind := named "PatKind" "bind" [("local", localRef l)]
  let pat := recd "Pat" [("node", node i), ("ty", ty), ("kind", kind)]
  let stmt := named "Stmt" "let" [("pat", pat), ("init", init)]
  expr i (tag "ExprKind" "block" (block i (readAt i l) #[stmt]))
private def call (i : Nat) (p : String) (args : Array Json) (more : Fields := []) :=
  let callee := recd "Callee" (("item", path p) :: more)
  expr i (named "ExprKind" "call" [("callee", callee), ("args", .arr args)])
private def tree (p : String) (body : Json) (extra : Fields := []) :=
  let x := recd "Param" [("local", localRef 0)]
  let f := recd "FnDecl" ([("params", .arr #[x]), ("locals", .arr #[decl 2, decl 3]),
    ("body", block 1 body)] ++ extra)
  recd "TypedDecl" [("path", path p), ("kind", tag "DeclKind" "fn" f)]
private def usingBody (body : Json) : Env := ⟨[("dep::m", tree "dep::m" body)]⟩
private def hole := readAt 2 0
private def invoke (a : Json) := call 42 "dep::m" #[a]
private def caller : St := { locals := #[decl 9, decl 10] }

private def check (name : String) (env : Env) (src expected : Json)
    (locals := caller.locals) : IO Unit := do
  match (walk env src).run caller with
  | .error err => throw <| IO.userError s!"{name}: {err}"
  | .ok (out, s) =>
    unless out == expected && s.locals == locals && s.opened.isEmpty do
      throw <| IO.userError s!"{name}: got {out}, {Json.arr s.locals}; expected {expected}, {Json.arr locals}"

private def refuse (name : String) (env : Env) (src : Json) (reason : String)
    (s := caller) : IO Unit := do
  match (walk env src).run s with
  | .error err => unless err == reason do throw <| IO.userError s!"{name}: {err}"
  | .ok _ => throw <| IO.userError s!"{name}: expected a refusal"

#eval show IO Unit from do
  let arg := readAt 11 0 "move"
  let twice := usingBody (call 3 "dep::combine" #[hole, hole])
  -- The two moves must remain visible to the caller's ownership checker.
  check "repeated moves" twice (invoke arg) (call 42 "dep::combine" #[arg, arg])
  check "unused argument" (usingBody (call 2 "dep::empty" #[]))
    (invoke arg) (call 42 "dep::empty" #[])
  check "caller helper" (usingBody (call 2 "dep::helper" #[hole]))
    (invoke (call 17 "app::helper" #[])) (call 42 "dep::helper" #[call 17 "app::helper" #[]])
  check "template binder" (usingBody (binding 3 1 hole))
    (invoke arg) (binding 42 2 arg) (caller.locals.push (decl 42))
  check "argument binder" twice (invoke (binding 10 1 arg))
    (call 42 "dep::combine" #[binding 10 1 arg, binding 10 2 arg]) (caller.locals.push (decl 10))
  check "nested calls" (usingBody hole) (invoke (invoke arg)) arg
  for control in ["return", "try", "break", "continue"] do
    let jump := expr 17 (tag "ExprKind" control arg)
    check control (usingBody hole) (invoke jump) jump
  let loopBody := expr 2 (named "ExprKind" "loop" [("body", block 2 hole)])
  refuse "uncaptured exit" (usingBody loopBody) (invoke (expr 17 (tag "ExprKind" "break" arg)))
    "a caller exit under a template loop"
  refuse "cycle" (usingBody (invoke hole)) (invoke arg)
    "a macro whose template uses the macro itself"
  refuse "budget" twice (invoke arg) "comparison budget exhausted" { caller with fuel := some 4 }
  refuse "call evidence" (usingBody hole) (call 42 "dep::m" #[arg] [("agree", .arr #[arg])])
    "a call with agree"
  let withDeps := withFields (tree "dep::m" hole) [("opened_bodies", .arr #[path "dep::helper"])]
  refuse "preserve dependencies" ⟨[("dep::m", withDeps)]⟩ (invoke arg)
    "a template with entries in opened_bodies"

#eval show IO Unit from do
  let t := tag "Ty" "param" "T"
  let bound := recd "TraitRef" [("item", path "dep::Fits")]
  let requirement := Json.mkObj [("e", "ImplRef"), ("c", "bound"), ("t", .arr #[bound, t])]
  let evidence := named "ImplRef" "impl" [("path", path "app::FitsBool")]
  let apply := fun (i : Nat) (index proof a : Json) => call i "dep::fits" #[a]
    [("types", .arr #[index]), ("impls", .arr #[proof])]
  let param := recd "TyParam" [("name", "T"), ("bounds", .arr #[bound])]
  let m := tree "dep::m" (apply 3 t requirement hole) [("type_params", .arr #[param])]
  let arg := readAt 11 0
  let src := call 42 "dep::m" #[arg] [("types", .arr #[ty]), ("impls", .arr #[evidence])]
  check "type and bound" ⟨[("dep::m", m)]⟩ src (apply 42 ty evidence arg)
  let tables : Tables := ⟨#["dep::m"], #[ty], #[arg]⟩
  let refs := Json.arr #[refId "PathId" 0, refId "TyId" 0, refId "TermId" 0]
  unless written tables refs == .arr #[path "dep::m", ty, arg] do
    throw <| IO.userError "declaration-local table lookup"

end Reference.MacroPlaceTests
