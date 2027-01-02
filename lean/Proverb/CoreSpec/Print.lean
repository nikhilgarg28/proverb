import Proverb.CoreSpec.Export

/-!
# Printing chapter 13 Core

A program of the chapter 13 core as text, in the notation of
`core.syntax`, for reading: a debug form, not an input. The compiler's
printer (`core::chapter13::print`) writes the same text for the same
program; `export chapter13` writes this printer's text beside each
fixture, and the compiler's corpus test compares the two.

Where chapter 13 gives no notation, the text is this file's choice:
- a kernel term's binders are de Bruijn indices: `fun _: A => b`,
  `(_: A) -> B`, `let _: A := v; b`, and `#i` for the variable bound `i`
  binders out;
- an integer type is `i32` or `u8`, and an integer constant `5u32`;
- a character constant is `char(97)`, its scalar value;
- a permission parameter of `needs` is `perm z: M A`, and one given back
  at another type is `perm z: &mut A -> A'`;
- a function's flags are attributes on the line before it;
- an array value names its element type: `array<T>[o, ..]`;
- a permission variable passed by value is `perm k`;
- a term with no free variable whose text is longer than 60 characters
  (a proof, a witness, a kernel definition) prints as `@h`, the FNV-1a
  hash of its text in 8 hex digits (the low 32 bits), and the text is
  listed once at the end as `@h := ..`, inner terms first.

The hashing is a pass over the text: `term` wraps such a term in `⟦..⟧`,
and `hashed` replaces each innermost pair by its hash.

Every function here is `partial`, as `lower` and `shapeOf` are: nothing is
proved about the text.
-/
namespace Proverb.CoreSpec.Print
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

def commas (xs : List String) : String := ", ".intercalate xs

/-- `<T..; t..>`, nothing when both are empty. -/
def generics (tys tms : List String) : String :=
  match tys, tms with
  | [], [] => ""
  | _, [] => "<" ++ commas tys ++ ">"
  | _, _ => "<" ++ commas tys ++ "; " ++ commas tms ++ ">"

/-- `(a..; b..)`, without the semicolon when `b` is empty. -/
def groups (a b : List String) : String :=
  match b with
  | [] => "(" ++ commas a ++ ")"
  | _ => "(" ++ commas a ++ "; " ++ commas b ++ ")"

/-- A string literal: `\\`, `\"`, `\n`, `\r`, `\t`, other control
characters as `\u{hex}`, the rest as written. -/
def quote (s : String) : String :=
  let esc (c : Char) : String :=
    if c == '\\' then "\\\\"
    else if c == '"' then "\\\""
    else if c == '\n' then "\\n"
    else if c == '\r' then "\\r"
    else if c == '\t' then "\\t"
    else if c.toNat < 0x20 || c.toNat == 0x7f || c == '⟦' || c == '⟧' then "\\u{" ++ hex c.toNat ++ "}"
    else c.toString
  "\"" ++ String.join (s.toList.map esc) ++ "\""
where
  hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- A term with no free variable longer than this is printed by hash. -/
def hashFrom : Nat := 60

mutual
/-- The term, marked for hashing when it is closed and long. -/
partial def term (t : KTm) : String :=
  let s := raw t
  if !t.anyVar (fun _ => true) && s.length > hashFrom then "⟦" ++ s ++ "⟧" else s
partial def raw : KTm → String
  | .var x => x
  | .bound i => "#" ++ toString i
  | .sort u => "Sort " ++ toString u
  | .const n [] => n
  | .const n ls => n ++ ".{" ++ commas (ls.map toString) ++ "}"
  | .app f a => spine f [a]
  | .lam d b => "fun _: " ++ term d ++ " => " ++ term b
  | .pi d b => "(_: " ++ term d ++ ") -> " ++ term b
  | .letE A v b => "let _: " ++ term A ++ " := " ++ term v ++ "; " ++ term b
  | .nat n => toString n
  | .field t f => atom t ++ "." ++ f
  | .setField t f v => atom t ++ "{" ++ f ++ " := " ++ term v ++ "}"
  | .record s vs => shape s ++ "{" ++ commas (vs.toList.map term) ++ "}"
  | .variant s v vs => shape s ++ "::" ++ v ++ "(" ++ commas (vs.toList.map term) ++ ")"
  | .isBool t b => "@(" ++ term t ++ " === " ++ toString b ++ ")"
  | .shapeTy s => "Snap(" ++ shape s ++ ")"
  | .cases _ t R u arms => "cases " ++ atom t ++ " : " ++ atom R ++ (if u == 1 then "" else " in Sort " ++ toString u) ++ " {" ++ commas (arms.toList.map term) ++ "}"
  | .model t R => "model " ++ atom t ++ " : " ++ atom R
  | .unrepresented w => "unrepresented(" ++ w ++ ")"
  | .hole i => s!"?{i}"
  | .now i x => s!"now{i}({x})"
/-- An application, its head and its arguments in order. -/
partial def spine : KTm → List KTm → String
  | .app f a, args => spine f (a :: args)
  | f, args => " ".intercalate (atom f :: args.map atom)
/-- A term in an argument position. -/
partial def atom (t : KTm) : String :=
  let s := term t
  if s.startsWith "⟦" then s
  else match t with
  | .sort _ | .app _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ => "(" ++ s ++ ")"
  | _ => s
/-- A snapshot type: the term of a scalar's type, or a declaration's name. -/
partial def shape : Shape → String
  | .scalar A | .proof A => atom A
  | .record n _ => n
  | .named n .nil => n
  | .named n args => n ++ "<" ++ commas (args.toList.map term) ++ ">"
end

def kty : KTy → String
  | .ty A => term A
  | .snap s => "Snap(" ++ shape s ++ ")"
  | .none => "none"
  | .defined A v => kty A ++ " := " ++ term v

/-- A kernel term, as a term of the logic. -/
def kterm (t : ProofKernel.Term) : String := term (embed t)

/-- A const argument. -/
def len : Len → String
  | .lit n => toString n
  | .param n => n

def mode : CoreSpec.Mode → String
  | .val => ""
  | .shr => "&"
  | .mut => "&mut "

partial def ty : CTy KTm KTy → String
  | .const n => len n
  | .int w s z => (if s then "i" else "u") ++ (if z then "size" else toString w)
  | .bool => "bool"
  | .char => "char"
  | .float w => "f" ++ toString w
  | .ptr t => "Ptr<" ++ ty t ++ ">"
  | .static t => "static " ++ ty t
  | .array t n => "[" ++ ty t ++ "; " ++ len n ++ "]"
  | .slice t => "[" ++ ty t ++ "]"
  | .str => "str"
  | .tuple [t] .. => "(" ++ ty t ++ ",)"
  | .tuple ts .. => "(" ++ commas (ts.map ty) ++ ")"
  | .named n args is _ => n ++ generics (args.map ty) (is.map term)
  | .fnPtr ms ps r => "fn(" ++ commas ((ms.zip ps).map fun (m, p) => mode m ++ ty p) ++ ") -> " ++ ty r
  | .externFn ms ps r =>
    "extern fn(" ++ commas ((ms.zip ps).map fun (m, p) => mode m ++ ty p) ++ ") -> " ++ ty r
  | .assoc i n args is _ => i ++ "::" ++ n ++ generics (args.map ty) (is.map term)
  | .never => "!"
  | .param n => n
  | .logical A _ => kty A
  -- `Any<|S: I.., a: A..| T>`, binders printed by their position names
  -- (`core.any.type`): `%any0.i` for a type binder, `%anyl0.j` for a logical
  -- one, counted from this trait value outward.
  | .any bs ls body =>
      let tys := bs.mapIdx fun i (bounds, marks) =>
        let bs' := (if marks.maybeLinear then ["?Discard"] else []) ++ (if marks.maybeLocal then ["?Send"] else [])
          ++ bounds.map fun (I, args, fixed) =>
            let shown := args.map ty ++ fixed.map fun (n,t) => n ++ " = " ++ ty t
            if shown.isEmpty then I else I ++ "<" ++ commas shown ++ ">"
        anyBinder 0 i ++ (if bs'.isEmpty then "" else ": " ++ " + ".intercalate bs')
      let logicals := ls.mapIdx fun j A => anyLogical 0 j ++ ": " ++ kty A
      let binders := match logicals with
        | [] => commas tys
        | _ => commas tys ++ "; " ++ commas logicals
      "Any<|" ++ binders ++ "| " ++ ty body ++ ">"

def const : CoreSpec.Const → String
  | .int v w s z => toString v ++ (if s then "i" else "u") ++ (if z then "size" else toString w)
  | .bool b => toString b
  | .char c => "char(" ++ toString c ++ ")"
  | .unit => "()"
  | .str s => quote s

partial def datum : Datum → String
  | .const c => const c
  | .fields xs => "(" ++ commas (xs.map datum) ++ ")"
  | .variant v xs => v ++ "(" ++ commas (xs.map datum) ++ ")"
  | .array xs => "[" ++ commas (xs.map datum) ++ "]"
  | .repeated x => "[" ++ datum x ++ "; _]"
  | .address x => "&static " ++ x
  | .within m x => m ++ "{" ++ datum x ++ "}"

mutual
partial def place : Place KTm KTy → String
  | .loc x => x
  | .stat x => "static " ++ x
  | .field p f => place p ++ "." ++ f
  | .elemAt p i t => place p ++ "[" ++ term i ++ "; " ++ term t ++ "]"
  | .elem p o t => place p ++ "[" ++ operand o ++ "; " ++ term t ++ "]"
  | .fixed p n t => place p ++ "[; " ++ len n ++ "; " ++ term t ++ "]"
  | .range p lo hi t => place p ++ "[" ++ operand lo ++ ".." ++ operand hi ++ "; " ++ term t ++ "]"
  | .payload p v => place p ++ "@" ++ v
  | .anyPayload p => place p ++ "@any"
partial def operand : Operand KTm KTy → String
  | .copy p => "copy " ++ place p
  | .move p => "move " ++ place p
  | .const c => const c
  | .param n => n
  | .offsetOf record field => "offset_of!(" ++ ty record ++ ", " ++ field ++ ")"
  | .fnAddr g tys is _ => "fn " ++ g ++ generics (tys.map ty) (is.map term)
  | .staticAddr p => "&static " ++ place p
end

def places (ps : List (Place KTm KTy)) : String := "(" ++ commas (ps.map place) ++ ")"

partial def grouped : Grouped KTm String → String
  | .leaf p => p
  | .node parts es =>
    "(" ++ commas (parts.map grouped) ++ (if es.isEmpty then "" else "; " ++ commas (es.map term)) ++ ")"

def addrSum (a : AddrSum KTm KTy) : String :=
  let index := match a.index with
    | some (i, k) => " + " ++ operand i ++ " * " ++ toString k
    | none => ""
  let disp := if a.disp == 0 then "" else if a.disp < 0 then " - " ++ toString a.disp.natAbs
    else " + " ++ toString a.disp
  operand a.base ++ index ++ disp

def arg : Arg KTm KTy → String
  | .val o => operand o
  | .shr p => "&" ++ place p
  | .mut p => "&mut " ++ place p
  | .group ps shape proofs => "&" ++ ((groupPlaces shape proofs (ps.map place)).map grouped).getD "?"
  | .shrs ps => "&" ++ places ps
  | .muts ps [] => "&mut " ++ places ps
  | .muts ps shape =>
    "&mut " ++ (groupFold (fun j as => some <|
      (if j = .merged then "merged" else "") ++ "(" ++ commas as ++ ")") shape (ps.map place)).getD "?"
  | .part U p h => "part " ++ ty U ++ " " ++ place p ++ (h.map (" # " ++ term ·)).getD ""
  | .addr a => "addr " ++ addrSum a
  | .memAt m p a =>
    "mem " ++ (match m with | .val => "" | .shr => "&" | .mut => "&mut ") ++ place p ++ " at " ++
      addrSum a.toAddrSum ++ " # " ++ term a.proof
  | .mem .val p => "mem " ++ place p
  | .mem .shr p => "mem &" ++ place p
  | .mem .mut p => "mem &mut " ++ place p

def larg : LArg KTm KTy → String
  | .term t => term t

def target (f : CoreSpec.Target KTm KTy) : String :=
  let head := match f.callee with
    | .fn g => g
    | .member i args m is => i ++ generics (args.map ty) (is.map term) ++ "::" ++ m
  head ++ generics (f.types.map ty) (f.indices.map term)

/-- ` -> (x..)`, nothing when there is none. -/
def binds : List String → String
  | [] => ""
  | xs => " -> (" ++ commas xs ++ ")"

/-- ` apart (t..)`, nothing when there is none. -/
def apart : List KTm → String
  | [] => ""
  | ts => " apart (" ++ commas (ts.map term) ++ ")"

def call (f : CoreSpec.Target KTm KTy) (args : List (Arg KTm KTy)) (largs : List (LArg KTm KTy))
    (bs : List String) (ap : List KTm) : String :=
  target f ++ groups (args.map arg) (largs.map larg) ++ binds bs ++ apart ap

def rval : RVal KTm KTy → String
  | .term t => "term " ++ term t
  | .use o => operand o
  | .call f args largs bs ap => call f args largs bs ap
  | .callPtr o args => "call " ++ operand o ++ "(" ++ commas (args.map arg) ++ ")"
  | .struct t fs ls =>
      let rt := fs.map fun (f, o) => f ++ " = " ++ operand o
      let lt := ls.map fun (f, t) => f ++ " = " ++ term t
      ty t ++ " {" ++ (match lt with
        | [] => " " ++ commas rt
        | _ => " " ++ commas rt ++ "; " ++ commas lt) ++ " }"
  | .variant t v fs ls => ty t ++ "::" ++ v ++ groups (fs.map operand) (ls.map term)
  | .tuple [o] .. => "(" ++ operand o ++ ",)"
  | .tuple os .. => "(" ++ commas (os.map operand) ++ ")"
  | .array t os => "array<" ++ ty t ++ ">[" ++ commas (os.map operand) ++ "]"
  | .repeated o n => "[" ++ operand o ++ "; " ++ len n ++ "]"
  | .addr q => "addr " ++ q
  | .addrOf p => "addr copy " ++ place p
  | .ptr T p q h => "ptr " ++ ty T ++ " " ++ place p ++ " as " ++ term q ++ " # " ++ term h
  | .len p => "len(&" ++ place p ++ ")"
  | .replace p o => "replace(&mut " ++ place p ++ ", " ++ operand o ++ ")"
  | .transport o T ps => operand o ++ " by (" ++ commas (ps.map term) ++ ") as " ++ ty T
  | .anyMk t Cs ts _ o => ty t ++ "[" ++ commas (Cs.map ty) ++ "; " ++ commas (ts.map term) ++ "](" ++ operand o ++ ")"

/-- `[x -> v, ..]`, with `x -> v := t` for a defined variable, nothing
when nothing is listed. -/
def listed : List (Listed KTm) → String
  | [] => ""
  | xs => "[" ++ commas (xs.map fun xv =>
      xv.shown ++ " -> " ++ xv.var ++ (match xv.value with | none => "" | some t => " := " ++ term t)) ++ "]"

def params (ps : List (String × KTy)) : String :=
  "(" ++ commas (ps.map fun (y, A) => y ++ ": " ++ kty A) ++ ")"

def indent (n : Nat) : String := String.ofList (List.replicate (4 * n) ' ')

/-- The statement as lines at depth `d`, each ending in a newline. -/
partial def stmt (d : Nat) : Stmt KTm KTy → String
  | .var x t s => line ("var " ++ x ++ ": " ++ ty t ++ ";") s
  | .assign p r s => line (place p ++ " := " ++ rval r ++ ";") s
  | .letE x A t s => line ("let " ++ x ++ ": " ++ kty A ++ " := " ++ term t ++ ";") s
  | .bind x p s => line ("bind " ++ x ++ " := " ++ place p ++ ";") s
  | .unpack p s => line ("unpack " ++ place p ++ ";") s
  | .destruct p s => line ("destruct " ++ place p ++ ";") s
  | .pack p [] s => line ("pack " ++ place p ++ ";") s
  | .pack p ts s => line ("pack " ++ place p ++ " using (" ++ commas (ts.map term) ++ ");") s
  | .case o h arms =>
      indent d ++ "case " ++ operand o ++ " as " ++ h ++ " of {\n"
        ++ String.join (arms.map fun (v, xs, s) =>
          arm (v ++ (match xs with | none => "" | some xs => "(" ++ commas xs ++ ")")) s)
        ++ indent d ++ "}\n"
  | .casePlace x p h arms =>
      indent d ++ "case " ++ (if x then "&mut " else "&") ++ place p ++ " as " ++ h ++ " of {\n"
        ++ String.join (arms.map fun (v, s) => arm v s)
        ++ indent d ++ "}\n"
  | .openAny p t xs ls body =>
      indent d ++ "open " ++ place p ++ ": " ++ ty t ++ " as <" ++ commas (xs ++ ls) ++ "> {\n"
        ++ stmt (d + 1) body ++ indent d ++ "}\n"
  | .asm arch xs ys s =>
    line ("asm " ++ arch ++ " [" ++ commas xs ++ "] new [" ++ commas ys ++ "];") s
  | .endAsm gone s => line ("end asm [" ++ commas gone ++ "];") s
  | .labels ls s =>
      indent d ++ "labels {\n" ++ String.join (ls.map fun (l, b) =>
        indent (d + 1) ++ toString l.order ++ ": " ++ l.name ++ listed l.listed
          ++ (if l.gone.isEmpty then "" else " gone [" ++ commas l.gone ++ "]") ++ params l.params ++ " = {\n"
          ++ stmt (d + 2) b ++ indent (d + 1) ++ "}\n")
        ++ indent d ++ "} in\n" ++ stmt d s
  | .branch r h a s =>
      indent d ++ "branch " ++ rval r ++ " as " ++ h ++ " {\n" ++ stmt (d + 1) a ++ indent d ++ "};\n" ++ stmt d s
  | .goto r a => indent d ++ "goto " ++ rval r ++ " {\n" ++ stmt (d + 1) a ++ indent d ++ "}\n"
  | .address q h p s => line ("let " ++ q ++ ", " ++ h ++ " = address " ++ place p ++ ";") s
  | .select p v t h s =>
    line ("select " ++ place p ++ " as " ++ v ++ " using " ++ term t ++ " as " ++ h ++ ";") s
  | .selectVal o v t h xs s =>
    line ("select " ++ operand o ++ " as " ++ v ++ "(" ++ commas xs ++ ") using " ++
      term t ++ " as " ++ h ++ ";") s
  | .join j ls ps body s =>
      indent d ++ "join " ++ j ++ listed ls ++ params ps ++ " = {\n" ++ stmt (d + 1) body
        ++ indent d ++ "} in\n" ++ stmt d s
  | .jump j as => indent d ++ "jump " ++ j ++ "(" ++ commas (as.map larg) ++ ")\n"
  | .loop l ls ps inits els eps body s =>
      let ps' := (ps.zip inits).map fun ((y, A), a) => y ++ ": " ++ kty A ++ " := " ++ larg a
      indent d ++ "loop " ++ l ++ listed ls ++ "(" ++ commas ps' ++ ") exit " ++ listed els ++ params eps
        ++ " {\n" ++ stmt (d + 1) body ++ indent d ++ "};\n" ++ stmt d s
  | .continue l as => indent d ++ "continue " ++ l ++ "(" ++ commas (as.map larg) ++ ")\n"
  | .break l as => indent d ++ "break " ++ l ++ "(" ++ commas (as.map larg) ++ ")\n"
  | .ret o gs => indent d ++ "return " ++ groups [operand o] (gs.map larg) ++ "\n"
  | .retPlaces ps gs => indent d ++ "return places " ++ groups (ps.map place) (gs.map larg) ++ "\n"
  | .absurd t => indent d ++ "absurd " ++ term t ++ "\n"
  | .endE x s => line ("end " ++ x ++ ";") s
  | .clear p s => line ("clear " ++ place p ++ ";") s
  | .hold x m p ap s =>
      line ("hold " ++ x ++ " = " ++ (if m then "&mut " else "&") ++ place p ++ apart ap ++ ";") s
  | .holdCall x f args largs bs ap s =>
      line ("hold " ++ x ++ " = " ++ call f args largs bs ap ++ ";") s
  | .release x bs s => line ("release " ++ x ++ binds bs ++ ";") s
  | .enter v f x args bs s =>
      line ("enter " ++ v ++ " := " ++ target f ++ "(" ++ commas (("&" ++ x) :: args.map arg) ++ ") -> (" ++ commas bs ++ ");") s
where
  line (text : String) (s : Stmt KTm KTy) : String := indent d ++ text ++ "\n" ++ stmt d s
  arm (head : String) (s : Stmt KTm KTy) : String :=
    indent (d + 1) ++ head ++ " => {\n" ++ stmt (d + 2) s ++ indent (d + 1) ++ "}\n"

/-- `I`, or `I<T, ..>` with its arguments. -/
def bound (b : Kernel.Bound) : String :=
  if b.args.isEmpty && b.bindings.isEmpty then b.trait
  else b.trait ++ "<" ++ commas (b.args.map ty ++ b.bindings.map fun (n, t) => n ++ " = " ++ ty t) ++ ">"

def tyParam (p : Kernel.TyParam) : String :=
  if p.const then "const " ++ p.name ++ ": usize" else
  let bounds := (if p.maybeLinear then ["?Discard"] else []) ++ (if p.maybeLocal then ["?Send"] else [])
    ++ (if p.copy then ["Copy"] else []) ++ (if p.maybeForeign then ["?Foreign"] else [])
    ++ p.bounds.map bound
  match bounds with
  | [] => p.name
  | _ => p.name ++ ": " ++ " + ".intercalate bounds

def needs (n : NeedsParam KTy) : String :=
  n.name ++ ": " ++ kty n.ty ++ match n.place with
    | some (x, w) => " = ptr " ++ ".".intercalate (x :: w)
    | none => n.form.elim "" (" = form " ++ ·)

def result : CoreSpec.Result KTm KTy → String
  | .owned t => "val " ++ ty t
  | .places [(x, t)] => (if x then "&mut " else "&") ++ ty t
  | .places cs => "(" ++ commas (cs.map fun (x, t) => (if x then "&mut " else "&") ++ ty t) ++ ")"

def opMode : CoreSpec.OpMode → String
  | .proved => "proved"
  | .wrapping => "wrapping"
  | .overflowing => "overflowing"

def intrinsic : CoreSpec.Intrinsic → String
  | .arith op m => (match op with
      | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"
      | .shl => "shl" | .shr => "shr" | .and => "and" | .or => "or" | .xor => "xor") ++ " " ++ opMode m
  | .cmp op => match op with
      | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
  | .charFrom => "char_from"
  | .charCode => "char_code"
  | .abort => "abort"
  | .floatBits => "float_bits"
  | .not => "not"
  | .neg m => "neg " ++ opMode m
  | .convert m => "convert " ++ opMode m
  | .drop => "drop"
  | .mem op => match op with
      | .load => "load" | .take => "take" | .store => "store" | .copy => "copy"
      | .move => "move" | .writeBytes => "write_bytes" | .via => "via" | .viaMut => "via_mut" | .offset => "offset"
      | .ptrCast => "ptr_cast" | .ptrAddress => "ptr_address"
      | .tagSet => "tag_set" | .tagClear => "tag_clear" | .tagBits => "tag_bits"
      | .transmute => "transmute"
      | .common => "common"
      | .grantsAligned => "grants_aligned"
      | .coerceCells => "coerce_cells" | .recast => "recast"
      | .coerce => "coerce" | .coerceRef => "coerce_ref" | .coerceMut => "coerce_mut"
      | .view => "view" | .viewMut => "view_mut"
      | .zeroed => "zeroed"
      | .staticGet => "static_get" | .sharedStatic x => "shared_static " ++ x
      | .reserveSystem => "reserve_system" | .returnSystem => "return_system"
      | .enterInline => "enter_inline" | .leaveInline => "leave_inline" | .sliceBound => "slice_bound"
      | .inlineBytes => "inline_bytes" | .inlineBlock => "inline_block"
      | .staticMark => "static_mark" | .staticStorage => "static_storage" | .staticUnmark => "static_unmark"
      | .freshEmpty => "fresh_empty"
      | .cellNew => "cell_new" | .cellInto => "cell_into" | .cellAt => "cell_at"
      | .cellGet => "cell_get" | .cellGetMut => "cell_get_mut"
      | .sizeOf => "size_of" | .alignOf => "align_of" | .viewStride => "view_stride"
      | .sameType => "same_type"
  | .atomic op => "atomic " ++ match op with
      | .load => "load" | .store => "store" | .swap => "swap" | .compareExchange => "compare_exchange"
      | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
      | .min => "min" | .max => "max" | .fence => "fence"
  | .bits op => match op with
      | .countOnes => "count_ones" | .countZeros => "count_zeros" | .leadingZeros => "leading_zeros"
      | .trailingZeros => "trailing_zeros" | .rotateLeft => "rotate_left" | .rotateRight => "rotate_right"
      | .swapBytes => "swap_bytes"
  | .bytes op => match op with
      | .toLe => "to_le_bytes" | .toBe => "to_be_bytes" | .fromLe => "from_le_bytes" | .fromBe => "from_be_bytes"

/-- The attribute lines of a signature's flags. -/
def flags (s : CoreSpec.FnSig KTm KTy) : String :=
  String.join ([
    (s.erased, "#[erased]"),
    (s.intrinsic.isSome, "#[intrinsic(" ++ (s.intrinsic.map intrinsic).getD "" ++ ")]"),
    (s.instruction.isSome, (s.instruction.map fun i => "#[instruction(" ++ i.arch ++ ", " ++ i.text.quote
      ++ ((i.jump.map (", jump " ++ ·)).getD "") ++ ")]").getD ""),
    (s.cAbi, "#[c_abi]"),
    (s.dropDef, "#[drop_def]")].filterMap fun (b, a) => if b then some (a ++ "\n") else none)

/-- `fn name<a: I, ..; y: A, ..>(x: M T, ..; z: A, ..) -> (r: R; w: A, ..)`. -/
def signature (kw name : String) (s : CoreSpec.FnSig KTm KTy) : String :=
  let gen := generics (s.typeParams.map tyParam) (s.generic.map fun (y, A) => y ++ ": " ++ kty A)
  let ps := s.params.map fun (x, m, t) => x ++ ": " ++ mode m ++ ty t
  let gs := s.gives.map fun (w, A) => w ++ ": " ++ kty A
  flags s ++ kw ++ " " ++ name ++ gen ++ groups ps (s.needs.map needs) ++ " -> "
    ++ groups [s.result ++ ": " ++ result s.ret] gs

def body : Option (Stmt KTm KTy) → String
  | none => ";\n"
  | some s => " {\n" ++ stmt 1 s ++ "}\n"

def definition (x : ProofKernel.Definition) : String :=
  (if x.opaqueBody then "opaque def " else "def ") ++ x.name ++ ": " ++ kterm x.type ++ " := "
    ++ kterm x.value ++ "\n"

/-- `#[drop(f)]`: the type's `Drop` implementation's `drop` is `f`. -/
def dropAttr : Option String → String
  | some f => "#[drop(" ++ f ++ ")]\n"
  | none => ""

def numBound : NumBound → String
  | .lit n => toString n
  | .param a => a
  | .neg a => "-" ++ numBound a
  | .op o a b =>
    let o := match o with | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%" | .shl => "<<"
    "(" ++ numBound a ++ " " ++ o ++ " " ++ numBound b ++ ")"

/-- `#[number(n < 5)]`: a proof of the struct bounds its field `n`. -/
def condition (k : Condition) : String :=
  let o := match k.compare with | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="
  let at_ := match k.given with | some t => ": " ++ ty t | none => ""
  "#[number(" ++ k.field ++ at_ ++ " " ++ o ++ " " ++ numBound k.bound ++ ")]\n"

def structDecl (s : Kernel.StructDecl) : String :=
  String.join (s.conditions.map condition) ++ (if s.plain then "#[plain]\n" else "") ++ (if s.linear then "#[linear]\n" else "")
    ++ (if s.copy then "#[copy]\n" else "") ++ dropAttr s.drop
    ++ (if s.cAbi then "#[c_abi]\n" else "") ++ "struct " ++ s.name ++ generics (s.typeParams.map tyParam) (s.indices.map fun (i, A) => i ++ ": " ++ kty A) ++ " { "
    ++ commas (s.fields.map fun (f, t) => f ++ ": " ++ ty t) ++ " }\n"

def enumDecl (e : Kernel.EnumDecl) : String :=
  (if e.plain then "#[plain]\n" else "") ++ (if e.linear then "#[linear]\n" else "") ++ (if e.copy then "#[copy]\n" else "")
    ++ (e.tag.elim "" fun t => s!"#[repr(C, {ty t})]\n") ++ dropAttr e.drop ++ "enum " ++ e.name ++ generics (e.typeParams.map tyParam) [] ++ " { "
    ++ commas (e.variants.map fun (v, ts) => match ts with
      | [] => v
      | _ => v ++ "(" ++ commas (ts.map ty) ++ ")") ++ " }\n"

def traitDecl (t : Kernel.TraitDecl) : String :=
  let supers := (if t.maybeLocal then ["?Send"] else []) ++ t.supers.map bound
  let params := t.lead.tail.map tyParam
  "trait " ++ t.name ++ generics params []
    ++ (if supers.isEmpty then "" else ": " ++ " + ".intercalate supers) ++ " {\n"
    ++ indent 1 ++ "interface := " ++ term t.interface ++ ";\n"
    ++ String.join (t.assocs.map fun n =>
      let bs := (if t.maybeLinearAssocs.contains n then ["?Discard"] else []) ++
        (if t.maybeLocalAssocs.contains n then ["?Send"] else []) ++
        (if t.copyAssocs.contains n then ["Copy"] else []) ++
        (t.assocBounds.filterMap fun (m, b) => if m == n then some (bound b) else none)
      indent 1 ++ "type " ++ n ++ (if bs.isEmpty then "" else ": " ++ " + ".intercalate bs) ++ ";\n")
    ++ String.join (t.members.map fun (m, s) =>
      String.join (((signature "fn" m s ++ ";").splitOn "\n").map fun l => indent 1 ++ l ++ "\n"))
    ++ String.join (t.defaults.map fun (m, f) => indent 1 ++ "default " ++ m ++ " = " ++ f ++ ";\n")
    ++ "}\n"

def implDecl (i : Kernel.Impl) : String :=
  "impl" ++ generics (i.typeParams.map tyParam) [] ++ " " ++ i.trait ++ generics (i.args.map ty) [] ++ " for " ++ ty i.ty ++ " {\n"
    ++ indent 1 ++ "witness := " ++ term i.witness ++ ";\n"
    ++ String.join (i.assocTys.map fun (n, t) => indent 1 ++ "type " ++ n ++ " = " ++ ty t ++ ";\n")
    ++ String.join (i.members.map fun (m, f) => indent 1 ++ m ++ " = " ++ f ++ ";\n")
    ++ "}\n"

def staticDecl (s : Kernel.StaticDecl) : String :=
  "static " ++ (if s.mutable then "mut " else if s.shared then "shared " else "") ++ s.name ++ ": " ++ ty s.ty ++ " = " ++ datum s.init ++ ";\n"

/-- FNV-1a, 64 bits, over the UTF-8 bytes of `s`; its low 32 bits as 8
hex digits. -/
def hash (s : String) : String :=
  let h := s.toUTF8.foldl (fun (h : UInt64) b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037
  let digits := Nat.toDigits 16 (h.toNat % 2 ^ 32)
  String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

/-- Replace each innermost `⟦t⟧` by `@h`, then list each `@h := t` once,
in the order first met, after the text. -/
def hashed (s : String) : String := Id.run do
  let mut stack : List String := [""]
  let mut seen : List String := []
  let mut table : String := ""
  for c in s.toList do
    if c == '⟦' then stack := "" :: stack
    else if c == '⟧' then
      match stack with
      | inner :: outer :: rest =>
        let h := hash inner
        if !seen.contains h then
          seen := seen ++ [h]
          table := table ++ "@" ++ h ++ " := " ++ inner ++ "\n"
        stack := (outer ++ "@" ++ h) :: rest
      | _ => pure ()
    else
      match stack with
      | top :: rest => stack := top.push c :: rest
      | [] => pure ()
  let text := stack.headD ""
  if table.isEmpty then text else text ++ "\n" ++ table

/-- The program's declarations, one after another with a blank line
between: definitions, structs, enums,
traits, implementations, statics, erased functions,
then functions, each with its body when it has one and the bodies with no
signature after them. -/
def program (P : Kernel.Exported) : String :=
  let sigs := P.fns.map (·.1)
  let decls :=
    P.definitions.map definition
    ++ P.structs.map structDecl
    ++ P.enums.map enumDecl
    ++ P.traits.map traitDecl
    ++ P.impls.map implDecl
    ++ P.statics.map staticDecl
    ++ P.erasedFns.map (fun (n, s, b) => signature "erased fn" n s ++ body b)
    ++ P.fns.map (fun (n, s) => signature "fn" n s ++ body (P.bodies.lookup n))
    ++ (P.bodies.filter fun (n, _) => !sigs.contains n).map (fun (n, b) => "body " ++ n ++ body (some b))
  hashed ("\n".intercalate decls)

end Proverb.CoreSpec.Print
