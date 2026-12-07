/-
Macros (RFC 0016, `macro.use.expansion`): the meaning of a use, and the
cheaper check the compiler makes in its place.

A use of a macro means its expansion: the template's code with each
argument's code placed where the template places it, evaluated once for
each placement. That is the oracle: the expansion is checked by the core
checker of `Check.lean` as any other program is.

The compiler checks less. It checks the template once, where the macro is
declared, with each placement standing for a fresh value of the parameter's
type; and at a use it checks the arguments and what a summary of the
template says about how they meet it. The property this file tests is the
condition of `macro.use.expansion` on such a shortcut: what the cheap check
accepts, the expansion's check accepts. A use the summary cannot speak for
goes to the oracle (falls back to expansion).

The model is in the core: templates and arguments are core statements, so
the oracle is the real core checker. Hygiene is by identity: a template's
own locals and each placement's own locals are renamed apart, so an
argument cannot name a template's local, nor a template a caller's.
This is testing, not proof.
-/
import Proverb.Fuzz

namespace Proverb.Macro
open Proverb Proverb.Litmus

/-! ## Renaming the locals a fragment owns -/

section Rename
variable (f : String → String)

def rIx : Ix → Ix
  | .loc x => .loc (f x)
  | i => i

def rRoot : Root → Root
  | .loc x => .loc (f x)
  | r => r

def rPlace : Place → Place
  | .loc x => .loc (f x)
  | .field x g => .field (f x) g
  | .elem r i => .elem (rRoot f r) (rIx f i)
  | .range r a b => .range (rRoot f r) (rIx f a) (rIx f b)
  | p => p

def rOp : Operand → Operand
  | .copy p => .copy (rPlace f p)
  | .move p => .move (rPlace f p)
  | o => o

def rArg : Arg → Arg
  | .val o => .val (rOp f o)
  | .shr p => .shr (rPlace f p)
  | .mut p => .mut (rPlace f p)

def rLArg : LArg → LArg
  | .own k => .own (f k)
  | .shr k => .shr (f k)
  | .mut k => .mut (f k)

def rTerm : Term → Term
  | .var x => .var (f x)
  | .app a b => .app (rTerm a) (rTerm b)
  | t => t

def rRVal : RVal → RVal
  | .unary op o => .unary op (rOp f o)
  | .emptyArray t => .emptyArray t
  | .arrayRepeat o n => .arrayRepeat (rOp f o) n
  | .use o => .use (rOp f o)
  | .prim n a b => .prim n (rOp f a) (rOp f b)
  | .call g as ls bs => .call g (as.map (rArg f)) (ls.map (rLArg f)) (bs.map f)
  | .instance t as ls bs => .instance t (as.map (rArg f)) (ls.map (rLArg f)) (bs.map f)
  | .construct t fs => .construct t (fs.map fun (n, o) => (n, rOp f o))
  | .variant t v os => .variant t v (os.map (rOp f))
  | .struct n fs => .struct n (fs.map fun (n, o) => (n, rOp f o))
  | .enum n v os => .enum n v (os.map (rOp f))
  | .array os => .array (os.map (rOp f))
  | .len p => .len (rPlace f p)
  | .callPtr o as => .callPtr (rOp f o) (as.map (rArg f))

mutual
def rStmt : Stmt → Stmt
  | .skip => .skip
  | .seq a b => .seq (rStmt a) (rStmt b)
  | .var x t => .var (f x) t
  | .assign p r => .assign (rPlace f p) (rRVal f r)
  | .step g ls bs => .step g (ls.map (rLArg f)) (bs.map f)
  | .take k p => .take (f k) (rPlace f p)
  | .put p k => .put (rPlace f p) (f k)
  | .unpack x => .unpack (f x)
  | .destruct x => .destruct (f x)
  | .pack x => .pack (f x)
  | .caseE o as => .caseE (rOp f o) (rArms as)
  | .casePlace m p as => .casePlace m (rPlace f p) (rArms as)
  | .loop l b => .loop (f l) (rStmt b)
  | .brk l => .brk (f l)
  | .cont l => .cont (f l)
  | .ret o gs => .ret (rOp f o) (gs.map f)
  | .returnPlace p gs => .returnPlace (rPlace f p) (gs.map f)
  | .abort => .abort
  | .eliminateFalse => .eliminateFalse
  | .end_ x => .end_ (f x)
  | .drop p => .drop (rPlace f p)
  | .let_ h p => .let_ (f h) (rTerm f p)
  | .hold x m p => .hold (f x) m (rPlace f p)
  | .holdCall x g as ls bs => .holdCall (f x) g (as.map (rArg f)) (ls.map (rLArg f)) (bs.map f)
  | .holdCallInstance x g as ls bs =>
    .holdCallInstance (f x) g (as.map (rArg f)) (ls.map (rLArg f)) (bs.map f)
  | .release x => .release (f x)
  | .enter v g x bs => .enter (f v) g (f x) (bs.map f)
  | .enterInstance v g h x bs => .enterInstance (f v) g h (f x) (bs.map f)
def rArms : Arms → Arms
  | .nil => .nil
  | .cons v bs s rest => .cons v (bs.map f) (rStmt s) (rArms rest)
end
end Rename

/-- Rename the names in `own` with a prefix; every other name is the
caller's, or a declaration's, and stays. -/
def own (own : List String) (pre : String) (x : String) : String :=
  if own.contains x then pre ++ x else x

-- The names a statement declares: locals, permission variables, labels.
mutual
def declared : Stmt → List String
  | .seq a b => declared a ++ declared b
  | .var x _ => [x]
  | .assign _ (.call _ _ _ bs) | .assign _ (.instance _ _ _ bs) => bs
  | .step _ _ bs => bs
  | .caseE _ as | .casePlace _ _ as => declaredArms as
  | .loop l b => l :: declared b
  | .let_ h _ => [h]
  | .hold x _ _ => [x]
  | .holdCall x _ _ _ bs | .holdCallInstance x _ _ _ bs => x :: bs
  | .enter v _ _ bs | .enterInstance v _ _ _ bs => v :: bs
  | _ => []
def declaredArms : Arms → List String
  | .nil => []
  | .cons _ bs s rest => bs ++ declared s ++ declaredArms rest
end

-- The caller's names a statement moves, lends or consumes. A statement
-- that does none of these only copies the caller's values.
mutual
def touches (caller : List String) : Stmt → List String
  | .seq a b => touches caller a ++ touches caller b
  | .assign p r => (if caller.contains p.root then [p.root] else []) ++ rvalTouches r
  | .caseE o as => opTouches o ++ touchesArms caller as
  | .casePlace _ p as =>
      (if caller.contains p.root then [p.root] else []) ++ touchesArms caller as
  | .loop _ b => touches caller b
  | .hold _ _ p | .drop p | .take _ p | .put p _ | .returnPlace p _ =>
      if caller.contains p.root then [p.root] else []
  | .end_ x | .unpack x | .destruct x | .pack x => if caller.contains x then [x] else []
  | .holdCall _ _ as _ _ | .holdCallInstance _ _ as _ _ => as.flatMap argTouches
  | .enter _ _ x _ | .enterInstance _ _ _ x _ => if caller.contains x then [x] else []
  | _ => []
  where
    opTouches : Operand → List String
      | .move p => if caller.contains p.root then [p.root] else []
      | _ => []
    argTouches : Arg → List String
      | .val o => opTouches o
      | .shr p | .mut p => if caller.contains p.root then [p.root] else []
    rvalTouches : RVal → List String
      | .unary _ o | .arrayRepeat o _ => opTouches o
      | .emptyArray _ => []
      | .use o => opTouches o
      | .prim _ a b => opTouches a ++ opTouches b
      | .call _ as _ _ | .instance _ as _ _ | .callPtr _ as => as.flatMap argTouches
      | .construct _ fs | .struct _ fs => fs.flatMap (opTouches ·.2)
      | .variant _ _ os | .enum _ _ os | .array os => os.flatMap opTouches
      | .len _ => []
def touchesArms (caller : List String) : Arms → List String
  | .nil => []
  | .cons _ _ s rest => touches caller s ++ touchesArms caller rest
end

/-! ## Macros and uses -/

/-- The code of a template. A placement `place k x` evaluates argument `k`
into the template's new local `x`. -/
inductive TStmt where
  | core (s : Stmt)
  | place (k : Nat) (x : String)
  | seq (a b : TStmt)
  /-- a branch on a `bool` local of the template -/
  | ite (c : String) (a b : TStmt)
  /-- a loop of the template, which its body may leave with `brk l` -/
  | loop (l : String) (body : TStmt)
  deriving Inhabited

structure Macro where
  /-- the type of each parameter, an `Expr<T>` -/
  params : List Ty
  body : TStmt
  deriving Inhabited

/-- An argument: statements that compute its value into `out`. It may name
the caller's locals. -/
structure Argument where
  body : List Stmt
  out : String
  ty : Ty
  deriving Inhabited

/-- A use, in a caller: what the caller does before it and after it. -/
structure Use where
  args : List Argument
  before : List Stmt
  after : List Stmt
  deriving Inhabited

def templateLocals : TStmt → List String
  | .core s => declared s
  | .place _ x => [x]
  | .seq a b => templateLocals a ++ templateLocals b
  | .ite c a b => c :: templateLocals a ++ templateLocals b
  | .loop l b => l :: templateLocals b

/-- The placements, in the order of the text: argument, and whether it is
under a branch or a loop. -/
def placements : TStmt → (guarded : Bool := false) → List (Nat × Bool)
  | .core _, _ => []
  | .place k _, g => [(k, g)]
  | .seq a b, g => placements a g ++ placements b g
  | .ite _ a b, _ => placements a true ++ placements b true
  | .loop _ b, _ => placements b true

-- Whether template code can leave the caller: `ret`, `abort`, or a
-- `brk`/`cont` of a loop it does not declare.
mutual
def exits (labels : List String) : Stmt → Bool
  | .seq a b => exits labels a || exits labels b
  | .caseE _ as | .casePlace _ _ as => exitsArms labels as
  | .loop l b => exits (l :: labels) b
  | .ret _ _ | .returnPlace _ _ | .abort | .eliminateFalse => true
  | .brk l | .cont l => !labels.contains l
  | _ => false
def exitsArms (labels : List String) : Arms → Bool
  | .nil => false
  | .cons _ _ s rest => exits labels s || exitsArms labels rest
end

def tExits (labels : List String) : TStmt → Bool
  | .core s => exits labels s
  | .place _ _ => false
  | .seq a b => tExits labels a || tExits labels b
  | .ite _ a b => tExits labels a || tExits labels b
  | .loop l b => tExits (l :: labels) b

/-! ## The oracle: expansion -/

/-- The statements an argument's placement adds: its code, with its own
names renamed for this placement, and the move of its value into `x`. -/
def placeArg (a : Argument) (pre x : String) (t : Ty) : List Stmt :=
  let ren := own (a.out :: a.body.flatMap declared) pre
  a.body.map (rStmt ren) ++ [letv x t (.use (.move (.loc (ren a.out))))]

/-- The template with every placement expanded. `n` numbers placements,
so that two placements of one argument have names of their own. -/
def expandT (m : Macro) (args : List Argument) (tren : String → String) :
    TStmt → StateM Nat Stmt
  | .core s => pure (rStmt tren s)
  | .place k x => do
      let n ← get
      set (n + 1)
      let a := args.getD k default
      let t := m.params.getD k .unit
      pure (blk (placeArg a s!"a{k}.{n}." (tren x) t))
  | .seq a b => do pure (.seq (← expandT m args tren a) (← expandT m args tren b))
  | .ite c a b => do pure (ite (.copy (.loc (tren c))) (← expandT m args tren a) (← expandT m args tren b))
  | .loop l b => do pure (.loop (tren l) (← expandT m args tren b))

/-- The caller with the use expanded: the meaning of the use. -/
def expansion (m : Macro) (u : Use) : Program :=
  let tren := own (templateLocals m.body) "m."
  let (body, _) := (expandT m u.args tren m.body).run 0
  withCore .unit (u.before ++ [body] ++ u.after ++ [retU])

def oracle (m : Macro) (u : Use) : Bool :=
  match checkProgram (expansion m u) with
  | .ok _ => true
  | .error _ => false

/-! ## The cheap check -/

/-- The template where the macro is declared: each placement takes a fresh
value of its parameter's type, a parameter of a function of its own. -/
def definitionCheck (m : Macro) : Bool :=
  let ps := placements m.body
  let params : List Param := (ps.zipIdx).map fun ((k, _), i) =>
    ⟨s!"#p{i}", .val, m.params.getD k .unit⟩
  let rec go : TStmt → StateM Nat Stmt
    | .core s => pure s
    | .place k x => do
        let i ← get
        set (i + 1)
        pure (letv x (m.params.getD k .unit) (.use (.move (.loc s!"#p{i}"))))
    | .seq a b => do pure (.seq (← go a) (← go b))
    | .ite c a b => do pure (ite (.copy (.loc c)) (← go a) (← go b))
    | .loop l b => do pure (.loop l (← go b))
  let (body, _) := (go m.body).run 0
  let f : FnDecl := { name := "macro", params := params, body := some (blk [body, retU]) }
  match checkProgram { withCore .unit [retU] with fns := (withCore .unit [retU]).fns ++ [f] } with
  | .ok _ => true
  | .error _ => false

/-- What the summary says of a use. -/
inductive Verdict where
  | accept
  | reject
  /-- the summary cannot speak for this use: expand it -/
  | expand
  deriving BEq, Repr, Inhabited

/-- The sink for an argument's value in the check of the arguments alone:
the template consumes it, and the definition check has seen to that. -/
def sink (x : String) (t : Ty) : List Stmt :=
  if t == Ticket then [letv s!"{x}.sunk" .unit (call "redeem" [.val (mv x)])] else []

/-- The arguments in the order the template places them, each consumed at
once, between what the caller does before and after: the use as the
caller's places see it, when the template cannot leave and places every
argument that touches them once and unconditionally. -/
def argumentsCheck (m : Macro) (u : Use) : Bool :=
  let ps := placements m.body
  let stmts := (ps.zipIdx).flatMap fun ((k, _), i) =>
    let a := u.args.getD k default
    let pre := s!"a{k}.{i}."
    let ren := own (a.out :: a.body.flatMap declared) pre
    a.body.map (rStmt ren) ++ sink (ren a.out) a.ty
  match checkProgram (withCore .unit (u.before ++ stmts ++ u.after ++ [retU])) with
  | .ok _ => true
  | .error _ => false

/-- The cheap check of a use. `defOk` is the definition check, done once
for the macro. -/
def cheap (m : Macro) (defOk : Bool) (u : Use) : Verdict :=
  let caller := u.before.flatMap declared
  let ps := placements m.body
  -- each argument's type is its parameter's
  if (u.args.zip m.params).any (fun (a, t) => a.ty != t) || u.args.length != m.params.length then
    .reject
  else if !defOk then .reject
  else
  -- the compiler's rule (`compiler/crates/macros`): an argument that names
  -- anything, a local or a function, may touch the caller's places; only
  -- an argument of literals may be placed any number of times. (A finer
  -- rule, `touches`, would admit copies of the caller's plain locals too.)
  let _ := touches caller
  let literal : Stmt → Bool
    | .seq (.var _ _) (.assign _ (.use o)) => match o with
      | .copy _ | .move _ => false
      | _ => true
    | _ => false
  let impure := fun k => !(u.args.getD k default).body.all literal
  -- an argument that may touch the caller's places must be placed exactly
  -- once, unconditionally
  let placedOnce := fun k => (ps.filter (·.1 == k)).length == 1 && ps.all (fun p => p.1 != k || !p.2)
  -- a template that can leave the caller leaves the caller's places as they
  -- are at that point, whatever its arguments are: that is the caller's to
  -- check, at the use (found by this model's random test)
  if tExits [] m.body then .expand
  else if (List.range m.params.length).any (fun k => impure k && !placedOnce k) then .expand
  else if argumentsCheck m u then .accept else .reject

/-- The compiler's verdict on a use: the cheap check, and the oracle where
it cannot speak. -/
def verdict (m : Macro) (defOk : Bool) (u : Use) : Bool :=
  match cheap m defOk u with
  | .accept => true
  | .reject => false
  | .expand => oracle m u

end Proverb.Macro
