/-!
# The lexical rules, as a reference for the compiler's lexer

Source text, as bytes, to tokens: each a kind and the bytes it covers.
Written from the lexical rules (the grammar chapter's `syntax.lex.*`, and
`text.fmt.holes` for formatting literals), not from the compiler's code.
`cargo xtask lean-compare parse` compares its tokens and the codes and
places of its errors with the compiler's on every litmus program and on
generated text.

A kind is named as the compiler names it in a printed tree (`Ident`,
`LParen`, `FormatStart`, ...). Names are ASCII here: a file with a byte
above 127 outside a string, a character or a comment is reported as not
covered, and left out of the comparison.

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/

namespace Reference.Parse

structure Tok where
  kind : String
  start : Nat
  stop : Nat
  deriving Repr, BEq, Inhabited

/-- An error: its code (`P0001` is 1) and the byte at which its first label
starts. -/
structure LexError where
  code : Nat
  at_ : Nat
  deriving Repr, BEq, Inhabited

def keywords : List (String × String) :=
  [("as", "As"), ("asm", "Asm"), ("break", "Break"), ("const", "Const"), ("continue", "Continue"),
   ("else", "Else"), ("enum", "Enum"), ("exists", "Exists"), ("export", "Export"),
   ("extern", "Extern"), ("false", "False"), ("fn", "Fn"), ("for", "For"),
   ("forall", "Forall"), ("if", "If"), ("impl", "Impl"), ("import", "Import"),
   ("use", "Use"), ("in", "In"), ("interface", "OldInterface"), ("trait", "Trait"),
   ("let", "Let"), ("logic", "Logic"), ("loop", "Loop"), ("match", "Match"),
   ("move", "Move"), ("mut", "Mut"), ("prop", "Prop"), ("prove", "Prove"),
   ("pub", "Pub"), ("return", "Return"), ("rewrite", "OldRewrite"), ("unfold", "Unfold"),
   ("self", "SelfLower"), ("Self", "SelfUpper"), ("static", "Static"),
   ("struct", "Struct"), ("true", "True"), ("trusted", "Trusted"), ("try", "Try"), ("type", "Type"),
   ("union", "Union"), ("using", "Using"), ("where", "Where"), ("while", "While")]

/-- Marks, longest first: of two that both start here, the longer is the token. -/
def marks : List (String × String) :=
  [("===", "EqEqEq"), ("==>", "Implies"), ("!==", "NeEq"), ("..=", "DotDotEq"),
   ("==", "EqEq"), ("=>", "FatArrow"), ("!=", "Ne"), ("->", "Arrow"), ("::", "ColonColon"),
   ("..", "DotDot"), (".*", "DotStar"), ("+=", "PlusEq"), ("-=", "MinusEq"), ("*=", "StarEq"),
   ("/=", "SlashEq"), ("%=", "PercentEq"), ("^=", "CaretEq"),
   ("(", "LParen"), (")", "RParen"), ("{", "LBrace"), ("}", "RBrace"), ("[", "LBracket"),
   ("]", "RBracket"), (",", "Comma"), (";", "Semi"), (":", "Colon"), (".", "Dot"),
   ("=", "Eq"), ("<", "Lt"), (">", "Gt"), ("&", "Amp"), ("|", "Pipe"), ("+", "Plus"),
   ("-", "Minus"), ("*", "Star"), ("/", "Slash"), ("%", "Percent"), ("^", "Caret"),
   ("!", "Bang"), ("?", "Question"), ("@", "At"), ("#", "Hash")]

def intSuffixes : List String :=
  ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"]
def floatSuffixes : List String := ["f32", "f64"]

def isAlpha (b : UInt8) : Bool := (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122)
def isDigit (b : UInt8) : Bool := b ≥ 48 && b ≤ 57
def isNameStart (b : UInt8) : Bool := isAlpha b || b == 95
def isNamePart (b : UInt8) : Bool := isNameStart b || isDigit b
def isHex (b : UInt8) : Bool := isDigit b || (b ≥ 65 && b ≤ 70) || (b ≥ 97 && b ≤ 102)

/-- The bytes one UTF-8 character takes, from its first byte. -/
def charLen (b : UInt8) : Nat :=
  if b < 0x80 then 1 else if b < 0xE0 then 2 else if b < 0xF0 then 3 else 4

/-- Where a backquote, `$` and a parenthesis mean something for templates
(`macro.template`). -/
inductive Mode where
  /-- directly in a template that opens at this offset -/
  | template (start : Nat)
  /-- in the parentheses of a splice, with how many are open -/
  | code (depth : Nat)

structure St where
  src : ByteArray
  pos : Nat := 0
  toks : Array Tok := #[]
  errs : Array LexError := #[]
  lifetimeSaid : Bool := false
  /-- a name byte above 127 was met outside any literal or comment -/
  uncovered : Bool := false
  /-- the templates and splices the text at `pos` stands in, innermost first -/
  modes : List Mode := []

abbrev L := StateM St

def at? (k : Nat) : L UInt8 := do
  let s ← get
  return s.src.get! (s.pos + k) |> fun b => if s.pos + k < s.src.size then b else 0

def atEnd : L Bool := do let s ← get; return s.pos ≥ s.src.size
def adv (n : Nat) : L Unit := modify fun s => { s with pos := s.pos + n }
def push (kind : String) (start : Nat) : L Unit :=
  modify fun s => { s with toks := s.toks.push ⟨kind, start, s.pos⟩ }
def err (code at_ : Nat) : L Unit :=
  modify fun s => { s with errs := s.errs.push ⟨code, at_⟩ }

def text (a b : Nat) : L String := do
  let s ← get
  return String.fromUTF8! (s.src.extract a b)

/-- Over one character, whatever its width. -/
def advChar : L Unit := do adv (charLen (← at? 0))

partial def digits (ok : UInt8 → Bool) : L Nat := do
  let rec go (n : Nat) : L Nat := do
    if ← atEnd then return n
    let b ← at? 0
    if ok b then adv 1; go (n + 1)
    else if b == 95 then adv 1; go n
    else return n
  go 0

partial def nameRun : L Unit := do
  if ← atEnd then return
  let b ← at? 0
  if isNamePart b then adv 1; nameRun
  else if b ≥ 0x80 then
    modify fun s => { s with uncovered := true }
    advChar; nameRun
  else return

/-- An escape at a backslash: whether it is one, after passing over it. -/
def escape (bytes : Bool) : L Unit := do
  let start := (← get).pos
  adv 1
  if ← atEnd then return
  let c ← at? 0
  let simple := [110, 114, 116, 92, 39, 34, 48]   -- n r t \ ' " 0
  if simple.contains c then adv 1
  else if c == 120 then                           -- \xNN
    adv 1
    let h1 ← at? 0
    let h2 ← at? 1
    if isHex h1 && isHex h2 then
      let v := (if isDigit h1 then h1 - 48 else (h1 ||| 32) - 87).toNat * 16
      adv 2
      if !bytes && v ≥ 128 then err 3 start
    else
      -- the malformed digits stay in the literal, its delimiter does not
      let mut n := 0
      for k in [0:2] do
        let b ← at? k
        if n == k && !(b == 39 || b == 34 || b == 92 || b == 13 || b == 10 || b == 0) then
          n := n + 1
      adv n
      err 3 start
  else if c == 117 then                           -- \u{..}
    adv 1
    if (← at? 0) != 123 then err 3 start
    else
      let s ← get
      let mut j := s.pos + 1
      while j < s.src.size && s.src.get! j != 125 do j := j + 1
      if j ≥ s.src.size then err 3 start
      else
        let body := String.fromUTF8! (s.src.extract (s.pos + 1) j)
        adv (j + 1 - s.pos)
        let clean := (if body.startsWith "_" then "" else body).replace "_" ""
        let v := clean.foldl (fun (acc : Option Nat) ch =>
          acc.bind fun a =>
            if ch.isDigit then some (a * 16 + (ch.toNat - 48))
            else if 'a' ≤ ch && ch ≤ 'f' then some (a * 16 + (ch.toNat - 87))
            else if 'A' ≤ ch && ch ≤ 'F' then some (a * 16 + (ch.toNat - 55))
            else none) (some 0)
        let valid := match v with
          | some n => clean != "" && n ≤ 0x10FFFF && !(0xD800 ≤ n && n ≤ 0xDFFF)
          | none => false
        if bytes || !valid then err 3 start
  else
    advChar
    err 3 start

/-- A string after its prefix: up to its closing quote, or the end of the line. -/
partial def stringBody (start prefixLen : Nat) (escapes : Bool) (bytes : Bool) : L Unit := do
  let rec go : L Unit := do
    let b ← at? 0
    if b == 34 then adv 1
    else if (← atEnd) || b == 10 then err 2 start
    else if b == 92 && escapes then escape bytes; go
    else advChar; go
  let _ := prefixLen
  go

partial def number (start : Nat) : L Unit := do
  let b0 ← at? 0
  let b1 ← at? 1
  let radix : Option Nat :=
    if b0 == 48 && b1 == 120 then some 16 else if b0 == 48 && b1 == 111 then some 8
    else if b0 == 48 && b1 == 98 then some 2 else none
  let mut float := false
  match radix with
  | some r =>
    adv 2
    let ok : UInt8 → Bool := fun b =>
      if r == 16 then isHex b else if r == 8 then b ≥ 48 && b ≤ 55 else b == 48 || b == 49
    let n ← digits ok
    if n == 0 then err 4 start
  | none =>
    let _ ← digits isDigit
    if (← at? 0) == 46 && isDigit (← at? 1) then
      float := true; adv 1; let _ ← digits isDigit
    let sign := if (← at? 1) == 43 || (← at? 1) == 45 then 1 else 0
    let e ← at? 0
    if (e == 101 || e == 69) && isDigit (← at? (1 + sign)) then
      float := true; adv (1 + sign); let _ ← digits isDigit
  let suffixStart := (← get).pos
  nameRun
  let suffix ← text suffixStart (← get).pos
  if suffix != "" then
    let isFloatTy := floatSuffixes.contains suffix
    let known := isFloatTy || (intSuffixes.contains suffix && !float)
    if isFloatTy && radix.isNone then float := true
    if !known || (isFloatTy && radix.isSome) then err 4 suffixStart
  push (if float then "Float" else "Int") start

/-- How many name bytes start at `i`. -/
partial def nameLen (src : ByteArray) (i : Nat) : Nat :=
  if i < src.size && isNamePart (src.get! i) then 1 + nameLen src (i + 1) else 0

def character (start : Nat) : L Unit := do
  let quote := (← get).pos
  let bytes := quote > start
  adv 1
  -- `'a` with no closing quote is how Rust writes a lifetime
  let s ← get
  let n := nameLen s.src s.pos
  if n > 0 && (s.pos + n ≥ s.src.size || s.src.get! (s.pos + n) != 39) then
    adv n
    if !(← get).lifetimeSaid then
      modify fun s => { s with lifetimeSaid := true }
      err 5 start
    push "Unknown" start
    return
  let before := (← get).errs.size
  let b ← at? 0
  if b == 92 then escape bytes
  else if b == 39 || b == 10 || (← atEnd) then pure ()
  else advChar
  if (← at? 0) == 39 then
    adv 1
    -- one character, or one byte escape; an escape already reported is not said again
    let body ← text (quote + 1) ((← get).pos - 1)
    let single := body.length == 1 || body.startsWith "\\"
    let ascii := !bytes || body.all (fun (ch : Char) => ch.toNat < 128)
    if (← get).errs.size == before && (!single || !ascii || body == "") then err 6 start
  else
    err 2 quote
  push "Char" start

/-- The end of the line that starts at `i`: the index of its newline, or
the end of the text. -/
partial def lineEnd (src : ByteArray) (i : Nat) : Nat :=
  if i ≥ src.size || src.get! i == 10 then i else lineEnd src (i + 1)

/-- The bytes of `[a, b)` with spaces, tabs and carriage returns trimmed off
the end are empty. -/
def blank (src : ByteArray) (a b : Nat) : Bool :=
  (List.range (b - a)).all fun k => let c := src.get! (a + k); c == 32 || c == 9 || c == 13

/-- A fence: a line of three or more `-` at `i`; how many, and where the
rest of its line starts. -/
def fence? (src : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  let e := lineEnd src i
  let n := (List.range (e - i)).takeWhile (fun k => src.get! (i + k) == 45) |>.length
  if n ≥ 3 then some (n, i + n) else none

/-- Whether the rest of a fence line, trailing white space aside, is `info`. -/
def restIs (src : ByteArray) (a : Nat) (info : String) : Bool :=
  let e := lineEnd src a
  let b := info.toUTF8
  a + b.size ≤ e && (List.range b.size).all (fun k => src.get! (a + k) == b.get! k)
    && blank src (a + b.size) e

/-- From the line after `i`, the end of the first line that is a fence of
exactly `n` dashes and nothing else, if there is one. -/
partial def closingFence (src : ByteArray) (n i : Nat) : Option Nat :=
  let e := lineEnd src i
  if e ≥ src.size then none
  else
    let j := e + 1
    match fence? src j with
    | some (m, r) => if m == n && blank src r (lineEnd src r) then some (lineEnd src j)
                     else closingFence src n j
    | none => closingFence src n j

mutual
/-- One token, or the white space or comment at the current byte. -/
partial def token : L Unit := do
  let start := (← get).pos
  let b ← at? 0
  let b1 ← at? 1
  if b == 32 || b == 9 || b == 10 || b == 13 then adv 1
  else if b == 47 && b1 == 47 then
    while !(← atEnd) && (← at? 0) != 10 do adv 1
  else if b == 96 then
    -- a backquote closes the template it stands in, and opens one anywhere else
    adv 1
    match (← get).modes with
    | .template _ :: rest => modify (fun s => { s with modes := rest }); push "TemplateClose" start
    | ms => modify (fun s => { s with modes := .template start :: ms }); push "TemplateOpen" start
  else if b == 36 && (match (← get).modes with | .template _ :: _ => true | _ => false) then
    adv 1
    push "Dollar" start
    -- `$(`: the splice's own code, up to its `)`
    if (← at? 0) == 40 then modify fun s => { s with modes := .code 0 :: s.modes }
  else if (b == 40 || b == 41) && (match (← get).modes with | .code _ :: _ => true | _ => false) then
    modify fun s => match s.modes with
      | .code d :: rest =>
        let d := if b == 40 then d + 1 else d - 1
        { s with modes := if d == 0 then rest else .code d :: rest }
      | _ => s
    punctuation start
  else if b == 34 then adv 1; stringBody start 1 true false; push "Str" start
  else if b == 114 && (← rawHashes) then rawString start
  else if b == 102 && b1 == 34 then formatLiteral start
  else if b == 98 && b1 == 34 then adv 2; stringBody start 2 true true; push "Str" start
  else if b == 98 && b1 == 39 then adv 1; character start
  else if b == 39 then character start
  else if isDigit b then number start
  else if b == 45 && (start == 0 || (← get).src.get! (start - 1) == 10)
      && (fence? (← get).src start).isSome then
    -- a fence after the start of the file: one error, the misplaced manifest with it
    let src := (← get).src
    let (n, r) := (fence? src start).get!
    let first := lineEnd src start
    let stop := if blank src r first then first else (closingFence src n start).getD first
    adv (stop - start)
    err 8 start
    push "Unknown" start
  else if isNameStart b || b ≥ 0x80 then
    if b ≥ 0x80 then modify fun s => { s with uncovered := true }
    nameRun
    let w ← text start (← get).pos
    push (if w == "_" then "Underscore" else (keywords.lookup w).getD "Ident") start
  else punctuation start

/-- Whether an `r` here starts a raw string: `#`s, then a quote. -/
partial def rawHashes : L Bool := do
  let s ← get
  let mut h := 0
  while s.pos + 1 + h < s.src.size && s.src.get! (s.pos + 1 + h) == 35 do h := h + 1
  return s.pos + 1 + h < s.src.size && s.src.get! (s.pos + 1 + h) == 34

/-- `r"..."` and `r#"..."#`: no escapes, ended by a quote and as many `#`. -/
partial def rawString (start : Nat) : L Unit := do
  let s ← get
  let mut h := 0
  while s.src.get! (s.pos + 1 + h) == 35 do h := h + 1
  adv (h + 2)
  let rec go : L Unit := do
    if ← atEnd then err 2 start; return
    let s ← get
    if s.src.get! s.pos == 34 && (List.range h).all (fun k => s.pos + 1 + k < s.src.size && s.src.get! (s.pos + 1 + k) == 35) then
      adv (h + 1)
    else adv 1; go
  go
  push "Str" start

partial def punctuation (start : Nat) : L Unit := do
  let s ← get
  let startsWith (m : String) : Bool :=
    let b := m.toUTF8
    s.pos + b.size ≤ s.src.size && (List.range b.size).all (fun k => s.src.get! (s.pos + k) == b.get! k)
  match marks.find? (fun (m, _) => startsWith m) with
  | some (m, k) => adv m.length; push k start
  | none =>
    -- text that is nothing in Proverb: all of it that touches
    let rec go (first : Bool) : L Unit := do
      if ← atEnd then return
      let b ← at? 0
      let known := b == 32 || b == 9 || b == 10 || b == 13 || isNameStart b || isDigit b
        || (b < 128 && marks.any (fun (m, _) => m.toUTF8.get! 0 == b)) || b == 34 || b == 39
      if known && !first then return
      advChar
      if known then return
      go false
    go true
    err 1 start
    push "Unknown" start

/-- `f".."`: `FormatStart`, runs of `FormatText`, holes, `FormatEnd`. -/
partial def formatLiteral (start : Nat) : L Unit := do
  adv 2
  push "FormatStart" start
  let rec text : L Unit := do
    let t := (← get).pos
    let rec run : L (Option UInt8) := do
      let b ← at? 0
      if b == 34 then return some 34
      if (← atEnd) || b == 10 then return none
      if b == 92 then escape false; run
      else if (b == 123 || b == 125) && (← at? 1) == b then adv 2; run
      else if b == 123 then return some 123
      else if b == 125 then
        err 7 (← get).pos; adv 1; run
      else advChar; run
    let stop ← run
    if (← get).pos > t then push "FormatText" t
    match stop with
    | some 34 => let q := (← get).pos; adv 1; push "FormatEnd" q
    | some _ => if ← hole then text
    | none => err 2 start
  text

/-- A hole at its `{`: whether the literal goes on after it. -/
partial def hole : L Bool := do
  let o := (← get).pos
  adv 1
  push "LBrace" o
  let rec go (depth : Nat) : L Bool := do
    let b ← at? 0
    if b == 32 || b == 9 || b == 13 then adv 1; go depth
    else if b == 10 || b == 34 || (← atEnd) then
      err 2 o
      if b == 34 then let q := (← get).pos; adv 1; push "FormatEnd" q
      return false
    else if b == 125 && depth == 0 then
      let c := (← get).pos; adv 1; push "RBrace" c; return true
    else if b == 58 && depth == 0 && (← at? 1) != 58 then
      let sp := (← get).pos
      while !(← atEnd) && !((← at? 0) == 125 || (← at? 0) == 34 || (← at? 0) == 10) do advChar
      push "FormatSpec" sp
      go depth
    else
      let d := if b == 40 || b == 91 || b == 123 then depth + 1
        else if b == 41 || b == 93 || b == 125 then depth - 1 else depth
      token
      go d
  go 0
end

/-- Before the first token: a byte-order mark, a `#!` line, blank lines and
an embedded manifest. -/
partial def preamble : L Unit := do
  let src := (← get).src
  if src.size ≥ 3 && src.get! 0 == 0xEF && src.get! 1 == 0xBB && src.get! 2 == 0xBF then adv 3
  let p := (← get).pos
  let byte := fun i => if i < src.size then src.get! i else 0
  if byte p == 35 && byte (p + 1) == 33 && byte (p + 2) != 91 then
    adv (lineEnd src p - p)
    push "Shebang" p
  let rec skipBlank (i : Nat) : Nat :=
    let e := lineEnd src i
    if blank src i e && e < src.size then skipBlank (e + 1) else i
  let at_ := skipBlank (← get).pos
  match fence? src at_ with
  | none => pure ()
  | some (n, r) =>
    modify fun s => { s with pos := at_ }
    if !restIs src r "proverb" then err 8 at_
    match closingFence src n at_ with
    | some stop => adv (stop - at_)
    | none => err 8 at_; adv (src.size - at_)
    push "Frontmatter" at_

partial def run : L Unit := do
  if ← atEnd then
    -- a template with no closing backquote, reported where it opens,
    -- outermost first
    for m in (← get).modes.reverse do
      match m with
      | .template start => err 2 start
      | .code _ => pure ()
    let s ← get
    push "Eof" s.src.size
    return
  token
  run

/-- The tokens of a text, its errors, and whether every name in it is ASCII. -/
def lex (src : ByteArray) : Array Tok × Array LexError × Bool :=
  let ((), s) := (preamble *> run).run { src }
  (s.toks, s.errs, !s.uncovered)

end Reference.Parse
