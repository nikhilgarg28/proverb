import Reference.StraightSafety
import Reference.FinishLogic

/-! Exhaust all continuations of three short prefixes. An absurd tail
forces the checker to visit the entire prefix without imposing return
obligations. Only bodies with an accepted unit return are executed. -/
namespace Reference.Straight.Search
open Proverb.CoreSpec Kernel Reference.Shared.Sample
open Reference Reference.Owned Reference.Straight
abbrev S := Stmt Term SortOf
abbrev P := Place Term SortOf
def nt (n : String) : CTy Term SortOf := .named n [] [] []
def unitT : CTy Term SortOf := .tuple [] []
def callV (f : String) (p : P) (k : S) : S :=
  .var "u" unitT (.assign (.loc "u") (.call {callee := .fn f} [.val (.move p)] [] [] []) (.endE "u" k))
def g : P := .loc "g"
def b : P := .loc "b"
def e : P := .loc "e"
def bc : P := .field b "child"
def rs : Records := [("Box",{fields := [("child",.record "Guard"),("e",.record "Empty")]}),
  ("Empty",{fields := []}),
  ("Guard",{fields := [],drop := true})]
def glueG := callV (Shared.glue "Guard")
def takeSrc : S := glueG g (.ret (.const .unit) [])
def takeH : Shared.Header := {params := [("g",.val,.record "Guard")]}
def mkSrc : S := .var "g" (nt "Guard") (.assign g (.struct (nt "Guard") [] []) (.ret (.move g) []))
def mkH : Shared.Header := {params := [], result := .record "Guard"}

def alphabet : List (String × (S → S)) := [
  ("var g",.var "g" (nt "Guard")),
  ("g=Guard{}",.assign g (.struct (nt "Guard") [] [])),
  ("g=mk()",.assign g (.call {callee := .fn "mk"} [] [] [] [])),
  ("unpack g",.unpack g),
  ("pack g",.pack g []),
  ("drop g",glueG g),
  ("end g",.endE "g"),
  ("clear g",.clear g),
  ("take g",callV "take" g),
  ("var b",.var "b" (nt "Box")),
  ("b=Box{g,e}",.assign b (.struct (nt "Box") [("child",.move g),("e",.move e)] [])),
  ("unpack b",.unpack b),
  ("pack b",.pack b []),
  ("drop b",callV (Shared.glue "Box") b),
  ("end b",.endE "b"),
  ("clear b",.clear b),
  ("drop b.child",glueG bc),
  ("g=b.child",.assign g (.use (.move bc))),
  ("unpack b.child",.unpack bc),
  ("pack b.child",.pack bc []),
  ("b.child=Guard{}",.assign bc (.struct (nt "Guard") [] [])),
  ("b.child=g",.assign bc (.use (.move g))),
  ("b.child=mk()",.assign bc (.call {callee := .fn "mk"} [] [] [] [])),
  ("b=b'",.assign b (.use (.move b))),
  ("var e",.var "e" (nt "Empty")),
  ("e=Empty{}",.assign e (.struct (nt "Empty") [] [])),
  ("unpack e",.unpack e),
  ("pack e",.pack e []),
  ("end e",.endE "e"),
  ("clear e",.clear e)]

def entryH : Shared.Header := {params := []}
def w : Shared.World := {records := rs, functions := [("main",entryH),("take",takeH),("mk",mkH)]}
def chk (h : Shared.Header) (x : S) := let K := logicFor w; checkFn K (Shared.declarations K w) (oracle w) (h.sig K) x

def okPrefix (pre : List (S → S)) : Bool :=
  match chk entryH (pre.foldr (fun f k => f k) (.absurd (.var "$x"))) with
  | .ok _ => false | .error e => e.rule == "core.check.absurd"

def routines (main : S) : Except String (List Routine) := do
  return [⟨"main",entryH,main,← Input.body 99 main⟩,
    ⟨"take",takeH,takeSrc,← Input.body 99 takeSrc⟩,
    ⟨"mk",mkH,mkSrc,← Input.body 99 mkSrc⟩]

def execute (env : Lean.Environment) (body : S) : Except String Unit := do
  let entry::rest ← routines body | throw "no entry point"
  let p := Straight.runtime env rs (entry::rest)
  let mut m : Machine := {pc := .exec entry.code}
  for _ in [:200] do
    match (advance p).run m with
    | .ok (none,next) => m := next
    | .ok (some v,last) =>
      unless v.ids.isEmpty && (dropped last).mergeSort == List.range last.nextId do
        throw s!"wrong drops {dropped last} of {last.nextId}"
      return
    | .error (.fault f) => throw s!"fault {repr f}"
    | .error (.gap g) => throw g.form
    | .error .abort => throw "abort"
  throw "test step budget"

def search (env : Lean.Environment) (names : List String) (pre : List (S → S)) :
    Nat → Except String Nat
  | depth => do
    let body := pre.foldr (fun f k => f k) (.ret (.const .unit) [])
    let mut count := 0
    if (chk entryH body).isOk then
      if let .error e := execute env body then throw s!"{names}: {e}"
      count := 1
    match _h : depth with
    | 0 => pure ()
    | n+1 =>
      for (name,f) in alphabet do
        let next := pre ++ [f]
        if okPrefix next then
          count := count + (← search env (names ++ [name]) next n)
    return count
termination_by depth => depth
decreasing_by omega

run_cmd do
  for (h,x) in [(takeH,takeSrc),(mkH,mkSrc)] do
    unless (chk h x).isOk do throwError "callee rejected"
  for (names,expected) in [([],103),(["var g","g=Guard{}","var e","e=Empty{}","var b","b=Box{g,e}"],202),
                (["var g","var b","unpack b"],278)] do
    let some pre := names.mapM (alphabet.lookup ·) | throwError "unknown prefix"
    match search (← Lean.getEnv) names pre 3 with
    | .ok n => unless n == expected do throwError "{names}: expected {expected} accepted runs, got {n}"
    | .error e => throwError e

end Reference.Straight.Search
