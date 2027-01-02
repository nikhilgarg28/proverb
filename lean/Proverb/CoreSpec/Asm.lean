import Proverb.CoreSpec.Context

/-!
# Asm code (`asm.code`, `asm.instr`, RFC 0121)

`asm A [x, ..] new [y, ..]; s` starts a block of asm code and `end asm [..]; s`
ends it. The locals `x..` and `y..` are registers of the architecture `A`: a
value of a register's type is in that register between the two statements.

What the instructions need and give is their signatures, and a register is
an ordinary place, so the rules of `Checks` hold in a block as they do
outside. What is left is what may stand where, and it is a property of the
text alone: `asmFault` finds the first statement in the wrong place. It is
total and decidable, so the rules and the executable checker share it, as
they do `Place.noStatic`.
-/

namespace Proverb.CoreSpec

variable {Tm LT : Type}

/-- What the walk knows at a statement. -/
structure AsmScope where
  /-- The block around it: its architecture and its registers. -/
  block : Option (String × List String) := none
  /-- The locals of a register's type, each with its register. -/
  registers : List (String × Register) := []
  /-- The labels of the block in scope (`asm.label`). -/
  labels : List String := []
  /-- The labels of blocks that have ended, which nothing may jump to. -/
  ended : List String := []
  /-- The holds that started in the block. Their end runs nothing. -/
  holds : List String := []
  /-- On the way into a label, where only what runs nothing may stand. -/
  taken : Bool := false

/-- A rule and what is wrong. -/
abbrev AsmFault := Option (String × String)

namespace AsmScope

/-- `x` is declared with the type `T`. -/
def declare (D : Decls Tm LT) (A : AsmScope) (x : String) (T : CTy Tm LT) : AsmScope :=
  match D.register T with
  | some r => { A with registers := (x, r) :: A.registers }
  | none => A

/-- `x` has ended, so its name may be declared again. -/
def forget (A : AsmScope) (x : String) : AsmScope :=
  { A with registers := A.registers.filter (·.1 != x) }

/-- `j` names a join point from here on. -/
def shadow (A : AsmScope) (j : String) : AsmScope :=
  { A with labels := A.labels.filter (· != j), ended := A.ended.filter (· != j) }

/-- A jump to `j` (`asm.label`): in a block to its labels alone, and after a
block to none of them. -/
def jump (A : AsmScope) (j : String) : AsmFault :=
  if A.block.isSome then
    if A.labels.contains j then none else some ("asm.block", "control leaves asm code before its end")
  else if A.ended.contains j then some ("asm.label", s!"a jump to {j} from outside its block")
  else none

/-- `x` is a flag. -/
def isFlag (A : AsmScope) (x : String) : Bool :=
  (A.registers.lookup x).any (·.flag)

/-- `asm arch [xs..] new [ys..]`: each is a register of the architecture,
no two are one register (`asm.reg`), and no input is a flag. -/
def start (A : AsmScope) (arch : String) (xs ys : List String) : AsmFault :=
  let rs : List (Option Register) := (xs ++ ys).map fun x => A.registers.lookup x
  if A.block.isSome then some ("asm.code", "asm code in asm code")
  else if !(rs.all fun r => r.any (·.arch == arch)) then
    some ("asm.reg", s!"a block lists a local that is not a register of {arch}")
  else if !decide (rs.map (·.map Register.name)).Nodup then
    some ("asm.reg", "a block lists one register twice")
  else if xs.any A.isFlag then some ("asm.input", "a flag is an input of a block")
  else none

/-- `end asm [gone..]`, which keeps no flag. -/
def finish (A : AsmScope) (gone : List String) : AsmFault :=
  match A.block with
  | none => some ("asm.block", "the end of asm code outside it")
  | some (_, regs) =>
    if !gone.all regs.contains then some ("asm.block", "a block ends a local that is not one of its registers")
    else if regs.any fun x => A.isFlag x && !gone.contains x then
      some ("asm.block", "a flag leaves a block")
    else none

end AsmScope

/-- The local a place is, or is a part of. A static, an element and a range
are none. -/
def Place.registerRoot : Place Tm LT → Option String
  | .loc x => some x
  | .field p _ | .payload p _ => p.registerRoot
  | _ => none

/-- The local whose memory a place is in, or is a part of, at an offset that
is known when the program is compiled (`core.asm.mem`). -/
def Place.frameRoot : Place Tm LT → Option String
  | .loc x => some x
  | .field p _ | .elem p (.const _) _ => p.frameRoot
  | _ => none

/-- An operand of an instruction names a register of the block, whole, or
reads what it holds, or is a constant, or a place in memory that is no
register (`asm.operand`): none of these runs anything. -/
def Arg.isAsmOperand (regs : List String) : Arg Tm LT → Bool
  | .mut (.loc x) | .shr (.loc x) => regs.contains x
  | .val (.copy p) => p.registerRoot.any regs.contains
  | .val (.const _) => true
  | .mem _ p => p.frameRoot.any (!regs.contains ·)
  | .memAt _ _ a => sum a.toAddrSum
  | .part _ p _ => p.registerRoot.any regs.contains
  | .addr a => sum a
  | _ => false
where
  sum (a : AddrSum Tm LT) : Bool := reads a.base && a.index.all fun i => reads i.1
  reads : Operand Tm LT → Bool
    | .copy p => p.registerRoot.any regs.contains
    | _ => false

/-- A place in memory (`core.asm.mem`), which no jump takes. -/
def Arg.isMem : Arg Tm LT → Bool
  | .mem .. | .memAt .. => true
  | _ => false

/-- A call of a function with the signature `fs`, as a jump or not. -/
def callFault (A : AsmScope) (jumps : Bool) (fs : FnSig Tm LT) (args : List (Arg Tm LT)) : AsmFault :=
  match fs.instruction, A.block with
  | none, none => none
  | none, some _ => if fs.erased then none else some ("asm.code", "a call of an ordinary function in asm code")
  | some _, none => some ("asm.instr", "an instruction is called outside asm code")
  | some i, some (arch, regs) =>
    if A.taken then some ("asm.jump", "an instruction on the way into a label")
    else if i.jump.isSome != jumps then
      some ("asm.jump", if jumps then "an instruction that does not jump as a jump" else "a jump that goes nowhere")
    else if i.arch != arch then some ("asm.instr", s!"an instruction of {i.arch} in asm code for {arch}")
    else if jumps && args.any (·.isMem) then
      some ("asm.operand", "a jump with a place in memory as an operand")
    else if !args.all (·.isAsmOperand regs) then
      some ("asm.operand", "an operand is neither a register of the block, what one holds, nor a constant")
    else none

/-- What an assignment computes. A pure term runs nothing. -/
def rvalFault (D : Decls Tm LT) (A : AsmScope) : RVal Tm LT → AsmFault
  | .term _ => none
  | .call f args .. =>
    -- a function that is not declared is an error of `RValOk`
    (D.sig f.callee f.evidence).bind fun fs => callFault A false fs args
  | _ => if A.block.isSome then some ("asm.code", "a value is computed in asm code") else none

/-- What a jump calls. -/
def jumpFault (D : Decls Tm LT) (A : AsmScope) : RVal Tm LT → AsmFault
  | .call f args .. =>
    if A.block.isNone then some ("asm.code", "a jump outside asm code")
    else match D.sig f.callee f.evidence with
      | some fs =>
        if fs.instruction.isNone then some ("asm.jump", "a jump that is no instruction")
        else callFault A true fs args
      | none => none
  | _ => some ("asm.jump", "a jump that is no instruction")

/-- `rule` is broken where the statement stands in asm code. -/
def AsmScope.outside (A : AsmScope) (rule detail : String) : AsmFault :=
  if A.block.isSome then some (rule, detail) else none

mutual
/-- The first statement that may not stand where it does. In asm code stand
calls of instructions and what runs nothing: declarations, logical code,
borrows, and what opens and closes a place. Control leaves a block only at
its end (`asm.block`). -/
def asmFault (D : Decls Tm LT) (A : AsmScope) : Stmt Tm LT → AsmFault
  | .asm arch xs ys s =>
    (A.start arch xs ys).or (asmFault D { A with block := some (arch, xs ++ ys), labels := [], holds := [] } s)
  | .endAsm gone s =>
    ((A.finish gone).or (if A.taken then some ("asm.jump", "a block ends on the way into a label") else none)).or
      (asmFault D { A with block := none, labels := [], ended := A.labels ++ A.ended } s)
  | .labels ls s =>
    let names := ls.map fun l => l.1.name
    let B := { A with labels := names ++ A.labels }
    ((if A.block.isNone then some ("asm.label", "labels outside asm code")
      else if A.taken then some ("asm.label", "labels on the way into a label")
      else if names.any A.labels.contains then some ("asm.label", "two labels of a block have one name")
      else none).or (labelsFault D B ls)).or (asmFault D B s)
  | .branch r _ a s =>
    ((jumpFault D A r).or (asmFault D { A with taken := true } a)).or (asmFault D A s)
  | .goto r a => (jumpFault D A r).or (asmFault D { A with taken := true } a)
  | .assign _ r s => (rvalFault D A r).or (asmFault D A s)
  | .var x T s => asmFault D (A.declare D x T) s
  | .endE x s =>
    (if A.block.any (·.2.contains x) then some ("asm.reg", "a register of a block ends in it") else none).or
      (asmFault D (A.forget x) s)
  | .letE _ _ _ s | .bind _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s
  | .select _ _ _ _ s | .address _ _ _ s | .clear _ s => asmFault D A s
  | .hold x _ _ _ s => asmFault D { A with holds := x :: A.holds } s
  -- another release may run a scope's `exit` or give an accessor's place back
  | .release x _ s =>
    (if A.holds.contains x then none else A.outside "asm.code" "a borrow from before asm code is released in it").or
      (asmFault D { A with holds := A.holds.filter (· != x) } s)
  | .selectVal _ _ _ _ _ s => (A.outside "asm.code" "a value is moved in asm code").or (asmFault D A s)
  | .holdCall _ f args _ _ _ s =>
    ((A.outside "asm.code" "an accessor is called in asm code").or
      ((D.sig f.callee f.evidence).bind fun fs => callFault A false fs args)).or (asmFault D A s)
  | .enter _ _ _ _ _ s => (A.outside "asm.code" "a scope is entered in asm code").or (asmFault D A s)
  | .openAny _ _ _ _ s => (A.outside "asm.code" "a trait value is opened in asm code").or (asmFault D A s)
  | .case _ _ arms => (A.outside "asm.code" "a branch in asm code").or (armsFault D A arms)
  | .casePlace _ _ _ arms => (A.outside "asm.code" "a branch in asm code").or (placeArmsFault D A arms)
  | .join j _ _ b s => (A.outside "asm.code" "a join point in asm code").or
      ((asmFault D A b).or (asmFault D (A.shadow j) s))
  | .loop l _ _ _ _ _ b s => (A.outside "asm.code" "a loop in asm code").or
      ((asmFault D (A.shadow l) b).or (asmFault D A s))
  | .jump j _ => A.jump j
  | .continue j _ | .break j _ => (A.outside "asm.block" "control leaves asm code before its end").or (A.jump j)
  | .ret .. | .retPlaces .. =>
    A.outside "asm.block" "control leaves asm code before its end"
  -- no run reaches it
  | .absurd _ => none
def labelsFault (D : Decls Tm LT) (A : AsmScope) : List (LabelHead Tm LT × Stmt Tm LT) → AsmFault
  | [] => none
  | (_, b) :: r => (asmFault D A b).or (labelsFault D A r)
def armsFault (D : Decls Tm LT) (A : AsmScope) :
    List (String × Option (List String) × Stmt Tm LT) → AsmFault
  | [] => none
  | (_, _, b) :: r => (asmFault D A b).or (armsFault D A r)
def placeArmsFault (D : Decls Tm LT) (A : AsmScope) : List (String × Stmt Tm LT) → AsmFault
  | [] => none
  | (_, b) :: r => (asmFault D A b).or (placeArmsFault D A r)
end

end Proverb.CoreSpec
