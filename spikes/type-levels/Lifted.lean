import Proverb.ProofLibrary
open Lean Proverb.ProofKernel

/-- `c,p:k,..` : `max c (u_p + 1 + k) ..`; a parameter stands for a level of at least 1. -/
def lvl (s : String) (less : Nat := 0) : Level := Id.run do
  let parts := s.splitOn ","
  let mut l := level (parts.head!.toNat! - less)
  for p in parts.tail! do
    let [i, k] := p.splitOn ":" | panic! "level"
    let u := (List.range (k.toNat! + 1 - less)).foldl (fun l _ => Level.succ l) (.param (.num `u i.toNat!))
    l := if l == .zero then u else .max l u
  return l
def us (n : Nat) : List Name := (List.range n).map (Name.num `u ·)
def nm (s : String) : String := s.replace "\x01" " "

def isRec (n : String) : Bool := match (n.splitOn ".").getLast? with
  | some l => l == "rec" || l.startsWith "rec_"
  | none => false

def polyFunext (w u : Level) : Expr :=
  let eq (l : Level) (t a b : Expr) := mkApp3 (.const ``Eq [l]) t a b
  let pi (a b : Expr) := Expr.forallE `x a b .default
  let lam (a b : Expr) := Expr.lam `x a b .default
  let point := pi (.bvar 3) (eq u (.bvar 3) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 1) (.bvar 0)))
  let _ := eq
  lam (.sort w) (lam (.sort u) (lam (pi (.bvar 1) (.bvar 1)) (lam (pi (.bvar 2) (.bvar 2)) (lam point
    (mkAppN (.const ``funext [w, u]) #[.bvar 4, lam (.bvar 4) (.bvar 4), .bvar 2, .bvar 1, .bvar 0])))))

def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let text ← IO.FS.readFile args.head!
  let A ← IO.ofExcept (Admitted.start (← initial))
  let mut env := A.env
  let mut nodes : Array Expr := #[]
  let mut defs := 0
  let mut inds := 0
  let mut bad := 0
  let mut slow := 0
  let mut judged := 0
  let mut tasks : Array (Task (Except Kernel.Exception Environment)) := #[]
  let mut said := false
  let extra := ["std::slice::Traded", "std::slice::Trading"]
  let lines := text.splitOn "\n"
  let mut arity : Std.HashMap String Nat := {}
  for line in lines do
    if line.startsWith "I " then
      let w := (line.splitOn " ").toArray
      arity := arity.insert (nm w[1]!) w[2]!.toNat!
  for line in lines do
    if line.isEmpty then continue
    let w := (line.splitOn " ").toArray
    let e (i : Nat) := nodes[w[i]!.toNat!]!
    match w[0]! with
    | "S" => nodes := nodes.push (.sort (lvl w[1]!))
    | "B" => nodes := nodes.push (.bvar w[1]!.toNat!)
    | "N" => nodes := nodes.push (.lit (.natVal w[1]!.toNat!))
    | "C" =>
      let n := nm w[1]!
      let ls := (w.extract 2 w.size).toList.map lvl
      let c := if n == "polyFunext" then polyFunext ls[0]! ls[1]!
        else if primitives.contains n then .const (String.toName n) ls
        -- the motive's level is last here and first in Lean
        else
          let own := (w.extract 2 w.size).toList.map (lvl · 1)
          if isRec n then
            let base := ".".intercalate (n.splitOn ".").dropLast
            let have_ := (arity.get? base).getD 0
            if ls.length == have_ then .const (declName n) (if extra.contains base then .zero :: own else own)
            else .const (declName n) (ls.getLast! :: own.dropLast)
          else .const (declName n) own
      nodes := nodes.push c
    | "A" => nodes := nodes.push (mkAppN (e 1) ((w.extract 2 w.size).map fun i => nodes[i.toNat!]!))
    | "L" => nodes := nodes.push (.lam `x (e 1) (e 2) .default)
    | "P" => nodes := nodes.push (.forallE `x (e 1) (e 2) .default)
    | "E" => nodes := nodes.push (.letE `x (e 1) (e 2) (e 3) false)
    | "I" =>
      unless said do
        said := true
        IO.println s!"{nodes.size} terms read after {(← IO.monoMsNow) - start} ms"
      let mut ctors : List Constructor := []
      let mut i := 5
      while i < w.size do
        ctors := ctors ++ [{ name := declName (nm w[i]!), type := e (i + 1) }]
        i := i + 2
      let d := Declaration.inductDecl (us w[2]!.toNat!) w[3]!.toNat! [{ name := declName (nm w[1]!), type := e 4, ctors }] false
      match env.addDeclCore 0 0 d none with
      | .ok n => env := n; inds := inds + 1
      | .error x =>
        bad := bad + 1
        if bad < 6 then IO.println s!"inductive {nm w[1]!}: {← (x.toMessageData {}).toString}"
    | "D" =>
      let name := declName (nm w[1]!)
      let (type, value) := (e 3, e 4)
      let levelParams := us w[2]!.toNat!
      let d := if w[5]! == "1" then Declaration.opaqueDecl { name, levelParams, type, value, isUnsafe := false }
        else Declaration.defnDecl { name, levelParams, type, value, safety := .safe, hints := .regular (Proverb.ProofLibrary.height env value) }
      let here := env
      let t := Task.spawn (prio := .dedicated) fun _ => here.addDeclCore 2000000 0 d none
      match t.get with
      | .ok n => env := n; defs := defs + 1
      | .error x =>
        let retry := Task.spawn (prio := .dedicated) fun _ =>
          let (type, value) := (Proverb.ProofLibrary.inlineLets type, Proverb.ProofLibrary.inlineLets value)
          here.addDeclCore 2000000 0 (if w[5]! == "1" then Declaration.opaqueDecl { name, levelParams, type, value, isUnsafe := false }
            else Declaration.defnDecl { name, levelParams, type, value, safety := .safe, hints := .regular (Proverb.ProofLibrary.height here value) }) none
        match retry.get with
        | .ok n => env := n; defs := defs + 1
        | .error _ =>
          bad := bad + 1
          if bad < 6 then IO.println s!"{nm w[1]!}: {← (x.toMessageData {}).toString}"
    | "J" =>
      if judged == 0 then IO.println s!"{inds} inductive types and {defs} definitions accepted, {bad} not, after {(← IO.monoMsNow) - start} ms"
      judged := judged + 1
      if args.length > 1 then continue
      let (levelParams, value, type) := (us w[1]!.toNat!, e 2, e 3)
      let here := env
      tasks := tasks.push (Task.spawn (prio := .dedicated) fun _ =>
        let (type, value) := (Proverb.ProofLibrary.inlineLets type, Proverb.ProofLibrary.inlineLets value)
        here.addDeclCore 2000000 0 (.defnDecl { name := `judgement, levelParams, type, value, safety := .safe, hints := .regular (Proverb.ProofLibrary.height here value) }) none)
      if tasks.size == 32 then
        for t in tasks do
          match t.get with
          | .ok _ => pure ()
          | .error .deterministicTimeout => slow := slow + 1
          | .error x => bad := bad + 1; if bad < 6 then IO.println s!"judgement: {← (x.toMessageData {}).toString}"
        tasks := #[]
    | x => throw (IO.userError s!"line {x}")
  for t in tasks do
    match t.get with
    | .ok _ => pure ()
    | .error .deterministicTimeout => slow := slow + 1
    | .error _ => bad := bad + 1
  IO.println s!"{judged} judgements, {slow} out of time, {bad} refused in all, after {(← IO.monoMsNow) - start} ms"
  return 0
