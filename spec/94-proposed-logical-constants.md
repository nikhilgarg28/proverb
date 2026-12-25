# 94. Proposed: constants of logical types (RFC 0094)

**This chapter is from [RFC 0094](../design/rfcs/0094-logical-constants.md),
a draft, and is not yet accepted.**

r[const.logical]
A constant whose type is logical is a logical constant: `const NAME: T =
e;` with `T` a logical type. It has no run-time value and is erased. It
may be used wherever logical code may use a value of type `T`, and there
it stands for its value: the search and the kernel see through it, and
`unfold!(NAME)` is its value. It is otherwise a logic fn of no parameters,
written without parentheses.

```
const ORIGIN: Pt = Pt { x: 0, y: 3 };
const THREE: Nat = ORIGIN.y;

fn main() { let h = prove!(unfold!(THREE) === ORIGIN.y); }
```

r[const.logical.expr]
A logical constant's initializer is logical code, checked as a logic fn's
body at `T`. It may call logic fns and name other logical constants. It
may not call a run-time fn or name a local. `const.expr` and `const.eval`
do not apply to it.

r[const.logical.index]
A logical constant may be a logical type argument (`types.param.index`).
Two such arguments are the same when they name the same constant. Type
equality never evaluates a constant, so a constant is never the same
argument as another constant or a literal, whatever their values.

```
const ONE: Frac = Frac { num: 1, den: 1 };
const OTHER: Frac = Frac { num: 1, den: 1 };

fn mixed(t: Tag<ONE>) -> Tag<OTHER> { t }   // rejected: `Tag<ONE>` is not `Tag<OTHER>`
```
