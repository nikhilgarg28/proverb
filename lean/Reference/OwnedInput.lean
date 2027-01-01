import Reference.FinishImport
import Reference.Owned

/-! Share one runtime projection of the checked, emitted Core body between
the ownership machine and CoreSpec.Run. Proof terms are not evaluated.
Parameters may refer to caller slots for the duration of a call. -/
namespace Reference.Owned.Input
open Proverb.CoreSpec Kernel
open Reference.Shared.Sample

abbrev Result := Except String
abbrev Src := Stmt Term SortOf

mutual
  def ty : CTy Term SortOf → Result Kernel.Ty
    | .bool => pure .bool
    | .int w s z => pure (.int w s z)
    | .named n [] [] [] => pure (.named n [] [] [])
    | .array t n => do return .array (← ty t) n
    | .tuple ts [] => do return .tuple (← tys ts)
    | _ => throw "type"
  def tys : List (CTy Term SortOf) → Result (List Kernel.Ty)
    | [] => pure []
    | t::ts => do return (← ty t)::(← tys ts)
end

mutual
  def place : Place Term SortOf → Result (Place KTm KTy)
    | .loc x => pure (.loc x)
    | .field p f => do return .field (← place p) f
    | .payload p t => do return .payload (← place p) t
    | .elem p i _ => do return .elem (← place p) (← op i) (.var "$bounds")
    | _ => throw "place"
  def op : Operand Term SortOf → Result (Operand KTm KTy)
    | .const c => pure (.const c)
    | .move p => do return .move (← place p)
    | .copy p => do return .copy (← place p)
    | _ => throw "operand"
end

def arg : Arg Term SortOf → Result (Arg KTm KTy)
  | .val o => do return .val (← op o)
  | .shr p => do return .shr (← place p)
  | .mut p => do return .mut (← place p)
  | _ => throw "grouped argument"

def rhs : RVal Term SortOf → Result (RVal KTm KTy)
  | .use o => do return .use (← op o)
  | .struct t fs [] => do
    return .struct (← ty t) (← fs.mapM fun (f,o) => do return (f,← op o)) []
  | .tuple os none [] => do return .tuple (← os.mapM op)
  | .variant t v os [] => do return .variant (← ty t) v (← os.mapM op) []
  | .array t os => do return .array (← ty t) (← os.mapM op)
  | .call f args .. => do
    let .fn g := f.callee | throw "callee"
    return .call {callee := .fn g} (← args.mapM arg) [] [] []
  | .replace p o => do return .replace (← place p) (← op o)
  | _ => throw "rvalue"

def body : Nat → Src → Result Owned.Body
  | 0, _ => throw "body depth"
  | n+1, b => do
    match b with
    | .var x t k => return .var x (← ty t) (← body n k)
    | .assign p r k => return .assign (← place p) (← rhs r) (← body n k)
    | .unpack p k => return .unpack (← place p) (← body n k)
    | .pack p _ k => return .pack (← place p) [] (← body n k)
    | .destruct p k => return .destruct (← place p) (← body n k)
    | .clear p k => return .clear (← place p) (← body n k)
    | .endE x k => return .endE x (← body n k)
    | .ret o _ => return .ret (← op o) []
    | .case o h arms =>
      return .case (← op o) h (← arms.mapM fun (t,xs,k) => do return (t,xs,← body n k))
    | .casePlace false p h arms =>
      return .casePlace false (← place p) h (← arms.mapM fun (t,k) => do return (t,← body n k))
    | .join j _ _ a k => return .join j [] [] (← body n a) (← body n k)
    | .jump j _ => return .jump j []
    | .loop l _ _ _ _ _ a k => return .loop l [] [] [] [] [] (← body n a) (← body n k)
    | .break l _ => return .break l []
    | .absurd _ => return .absurd (.var "$unreachable")
    | .continue l _ => return .continue l []
    | .hold .. | .release .. | .holdCall .. => throw "borrow"
    | .letE _ _ _ k | .bind _ _ k => body n k
    | _ => throw "statement"

def signature (h : Shared.Header) : FnSig KTm KTy :=
  { params := h.params.map fun (x,m,t) => (x,m,t.core)
    ret := .owned h.result.core
    dropDef := h.dropDef }

def project (base : Program) (inputs : List Shared.Input) : Result Program := do
  let some p := inputs.head? | throw "empty program"
  let w := p.world
  let fns := (w.functions.take inputs.length).reverse
  let mut bodies := []
  for ((name,_),input) in fns.zip inputs do
    let task := Shared.program (logicFor w) search input
    if (checkedCore input task).isSome then throw "not accepted"
    let .accept b := task.result | throw "no emitted body"
    bodies := (name,← body 1000 b)::bodies
  -- The only supported import is std::mem::swap specialized to u32.
  -- Execute its exchange in both interpreters, including both final cells.
  let mut imports := []
  if let some h := (w.functions.drop inputs.length).lookup "swap" then
    imports := [("swap",signature h)]
    let t := (Shared.Ty.int 32 false).core
    let swap : Owned.Body := .var "tmp" t
      (.assign (.loc "tmp") (.use (.copy (.loc "a")))
      (.assign (.loc "a") (.use (.copy (.loc "b")))
      (.assign (.loc "b") (.use (.copy (.loc "tmp"))) (.ret (.const .unit) []))))
    bodies := ("swap",swap)::bodies
  let structs := w.records.map fun (n,d) =>
    { name := n, fields := d.fields.map fun (f,t) => (f,t.core)
      linear := w.linearNames.contains n, copy := d.copy
      drop := if d.drop then some ("$method." ++ n) else none : StructDecl }
  let enums := w.enums.map fun (n,d) =>
    { name := n, variants := d.variants.map fun (v,ts) => (v,ts.map Shared.Ty.core)
      linear := w.linearNames.contains n, copy := d.copy : EnumDecl }
  let glue := w.glueSigs.map fun (n,h) => (n,{signature h with intrinsic := some .drop})
  return {base with structs, enums, bodies, fns := glue ++ imports ++ fns.map fun (n,h) => (n,signature h)}

end Reference.Owned.Input
