# Fixed layouts and transmute

- **Kind:** decision
- **Status:** open
- **Blocks:** reading a value from bytes and writing one as bytes; wire and file formats; reusing memory at another type
- **Rules:** `mach.value`, `mem.layout`, `trust.layout`

## Question

How does a type promise where its bytes are, and when may a value of one
type be read as a value of another? RFC 0111 proposes an answer. It needs
these choices.

| # | Question | Recommendation | State |
|---|---|---|---|
| T1 | How `#[repr(C)]` relates to `extern struct` | `#[repr(C)]` fixes the layout only; `extern struct` keeps meaning that layout and permission to cross to C | the owner agreed, 2026-12-23 10:10Z |
| T2 | Which types may be transmuted | A type opts in with a derive, which refuses padding, pointers, logical data, `Drop` and linear types | the owner agreed, 2026-12-23 10:11Z |
| T3 | What `transmute` asks of its caller | Equal sizes when any bytes are valid for the target; otherwise a proof that these bytes are | open |
| T4 | How an enum fixes its tag | `#[repr(u8)]` without payloads, `#[repr(C, u8)]` with them, and tag values written in the declaration | open |
| T5 | Whether `align(N)` and `packed` are in scope | `align(N)` yes, `packed` no | open |
| T6 | Whether a borrow can be viewed at another type | Yes, in this RFC, when the alignment of the types allows it | open |
| T7 | Whether proofs know the target's byte order | Yes, as they know its pointer width | open |

## What earlier decisions settle

- Field order and offsets of a type with no `repr` are not promised
  (`default-layout-opaque`). Its size and alignment are known to proofs
  (owner, 2026-12-23).
- A pointer never becomes an integer, nor an integer a pointer
  (`mem.model`, `types.ptr`).
- Proofs hold for the selected target (`types.target.proofs`).

## Log

### 2026-12-23, project thread "Design repr and transmute"
Raised with the draft of RFC 0111. The owner asked for `repr(C)` and
similar so that transmute can be proved.

### 2026-12-23 10:10Z, the owner on T1
Both stay. `#[repr(C)]` fixes the layout of any struct, and `extern struct`
means that layout and that its values may cross to C.

### 2026-12-23 10:11Z, the owner on T2
A type can be transmuted only when its author derives it. The other two
answers were any type with a `repr`, and any type whose fields the caller
can see.
