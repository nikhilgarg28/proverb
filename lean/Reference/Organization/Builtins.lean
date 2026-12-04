/-! Surface rules for fixed bang forms, after parsing and before lowering.
Typer judgments on operands and destinations are supplied by the caller. -/
namespace Reference.Organization

inductive Builtin where
  | cfg | snap | model | finalValue | held | prove | unfold | debug | abort | assert | assertEq
  deriving BEq, Repr

def resolveBuiltin : List String → Option Builtin
  | ["cfg"] => some .cfg
  | ["snap"] => some .snap
  | ["model"] => some .model
  | ["final"] => some .finalValue
  | ["held"] => some .held
  | ["prove"] => some .prove
  | ["unfold"] => some .unfold
  | ["debug"] => some .debug
  | ["abort"] => some .abort
  | ["assert"] => some .assert
  | ["assert_eq"] => some .assertEq
  | _ => none

inductive MessageSyntax where
  | formatLiteral | staticString | other
  deriving BEq, Repr

inductive Destination where
  | insideMessage | outsideMessage
  deriving BEq, Repr

structure AssertionMessage where
  form : MessageSyntax
  destinations : List Destination
  checked : Bool
  deriving Repr

def validAssertionMessage (message : AssertionMessage) : Bool :=
  message.form != .other && message.checked &&
    message.destinations.all (· == .insideMessage)

inductive AssertionEvent where
  | evaluateOperand (index : Nat)
  | compare
  | evaluateMessage
  | formatFailure
  | abort
  deriving BEq, Repr

/-- The comparison result is an input. Each operand is evaluated once and
borrowed places stay available until the failure report has been formatted. -/
def assertionEvents (equality passed hasMessage : Bool) : List AssertionEvent :=
  let input := if equality then [.evaluateOperand 0, .evaluateOperand 1, .compare]
               else [.evaluateOperand 0]
  if passed then input
  else input ++ (if hasMessage then [.evaluateMessage] else []) ++ [.formatFailure, .abort]

structure DebugCapture where
  formatLiteral : Bool
  placeCapturesOnly : Bool
  checked : Bool
  deriving Repr

/-- none rejects the form, false accepts and elides it, and true emits it. -/
def selectDebug (enabled : Bool) (debug : DebugCapture) : Option Bool :=
  if debug.formatLiteral && debug.placeCapturesOnly && debug.checked then some enabled
  else none

end Reference.Organization
