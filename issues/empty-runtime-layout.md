# Public layout of empty runtime types

- **Kind:** decision
- **Status:** open
- **Blocks:** public layout queries and foreign ABI support for empty runtime types
- **Rules:** `types.struct`, `types.tuple`, `trust.layout`, `mem.layout`

## Question

What are the size, alignment and embedding rules for unit and runtime
structs with no runtime fields? Logical fields occupy no space, but
standard C11 has no empty struct. This includes `struct Ticket {}` and a
runtime struct whose fields are all permissions.

Options include a one-byte empty runtime object, zero-sized objects using
a C extension, or omitting empty values from aggregate representations
with a separate rule for taking their addresses. These differ in layout,
portability and the semantics of `size_of` and `align_of`.

M1 uses a one-byte placeholder internally, with the owner's approval.
Core format 0 cannot query layout or declare foreign exports, so this does
not decide a public layout rule. Logical fields remain absent from C.

## Log

### 2026-11-30, M1 owner conversation

The owner approved C11 with one-byte placeholders as an internal
representation, explicitly leaving public layout and ABI open. Resolve
this question before exposing that representation to layout queries or C
callers.
