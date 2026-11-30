# Decisions

The design decisions behind the specification, grouped by area. Each line
is a decision and, where it is not obvious, the reason. The specification
is the authority on what a rule says; this file records that it was chosen.

## Shape of the language

| Decision | Reason |
|---|---|
| No garbage collector, no `async`, no `unsafe` | The whole language is to be formalized |
| Compiles to C; C ABI and C struct layout; imports C headers | Reach every platform and library C reaches |
| A failure aborts; no unwinding | An open place is then never observed, and destructors need no failure paths |
| Integer overflow is always checked; wrapping is explicit | When an operation returns, its model is the mathematical result |
| No macros | Compile time, and everything stays typed |
| A module depends only on signatures | Compile time |
| Generics: dictionary passing in development builds, specialization in release, one ABI | Compile time without a second semantics |
| The language knows interfaces, never library types | Anything that can be a library is a library |
| Nothing a function needs is missing from its signature | No ambient capabilities, no effect system |

## Ownership and places

| Decision | Reason |
|---|---|
| Structs and enums are move-only by default; `Copy` is declared | One small lattice |
| `Discard` is a class every type has unless declared `!Discard`; a type without it is linear | A class names something a type can do. Being let go is the ability; a linear type is one that gave it up |
| A type with a linear field must declare `!Discard` or implement `Drop`, never neither or both; linearity is not inferred from fields | A private field must not change how clients treat a type. `Drop` is how linear contents are wrapped into something that can be let go |
| A type parameter is `Discard` unless marked `?Discard` | Ordinary generic code pays nothing; a `Drop` impl never needs to be conditional |
| `!` is written only on a declaration, before `Discard` | No negative bounds in the interface system |
| Three modes: unmarked is by value, `&` is a read-only borrow, `&mut` an exclusive one; written Rust's way in declarations and at call sites | A bare name always means the value; the spelling is the one the intended users already read |
| `&T` and `&mut T` annotate parameters and results only; they are not types | References stay second-class |
| References are second-class | No lifetimes or borrow checker in the core |
| A runtime place in logical code means its model; `snap(x)` asks for the snapshot | A name has one meaning in logical code |
| Every type has a model: the structural one unless it implements `Model` | A generic container's contract must be writable for every element type, including types whose author declared nothing; a bound or a derive on every type does not survive other people's types |
| Snapshot types belong to the compiler: no implementations on them, bounded integers with named functions only | The snapshot is the one image of a value that nobody can redefine |
| `===` is sameness and permits substitution; `==` in logic is the type's own equivalence and does not | Two values may be equivalent without being interchangeable |
| The standard interfaces state their contracts against the model's relations, and the laws are proved on the model type | One proof per relation, and a runtime comparison is tied to what proofs speak about |
| Derivation by structural representation; `#[derive(Model)]` from the compiler; `#[model(derive(..))]` for relations on a derived model | Law proofs are written once in a library; the compiler knows no interface by name |
| A `str` is valid UTF-8 always | The guarantee Rust programmers expect; decoding never meets invalid data |
| Slicing a `str` needs boundary facts and emits no check; a position from elsewhere is tested with `assert` | The same policy as indexing, and every possible abort is visible in the program's own source |
| String functions return positions with their boundary facts | Slicing at a found position needs nothing more, and no value has to hold a borrow |
| `str` and `char` are built in | Each has an invariant that literals and decoding rely on |
| A string's model is its bytes | Lengths and positions are in bytes |
| Raw bytes, paths and C strings are `[u8]`, with `c_string` a precondition | Not all bytes are text, and no second unsized type is needed |
| Literal data is read through `Static`, a proof; a literal becomes a value through the `Literal` interface | Data that is never written or freed needs no permission; the language knows an interface and no library type |
| Stored borrowed text is `Ref<k, str>` | No value holds a second-class borrow |
| `move` closures own their captures and are anonymous struct values | Tasks, iterator adapters and stored callbacks need a closure that can be kept; the core gains nothing |
| A `move` closure implements whichever one-method interface its bound names; the receiver decides how often it may be called | The language knows no call interface by name |
| A `move` closure's class follows from its captures | It has no declaration to carry one |
| A mention of a field captures that field | The same as a partial move |
| A `move` closure's type has no name and cannot be a declared result | Result types given only by an interface are a feature of their own |
| `using name = e;` enters a `Scope` to the end of the block, or of its own block when one follows; exit is inserted on every way out | A lifetime, a lock or a transaction needs an extent tied to the caller's code, where `return` and `?` still work; a closure scope does not give that |
| `Scope`'s `enter` and `exit` are callable only by `using` | Entry and exit cannot be separated |
| An associated type may take logical parameters | `Scope` relates what is bound and what is held to the key of one entry |
| Lending a held place for a lifetime is a library implementation of `Scope`, with one trusted rule | The language knows no lifetimes |
| No `defer` or `errdefer` | `using` covers entry paired with exit; cleanup that names locals stays an open question |
| A formatting sink is a closure taking text; `Display`, `Debug` and the radix interfaces take it and a `Spec` | No value can hold a reference to a file or a runtime |
| `f".."` is sugar for a closure, with Rust's grammar in holes | One piece of syntax bound to interfaces, as `?` and indexing are |
| `debug(f"..")` writes to standard error with nothing in scope; all other printing takes the runtime | A debugging print should not change signatures; program output must be capturable and visible in signatures |
| No code computes types at compile time | A generic function is verified once against its bounds |
| `const` items with literal, operator and aggregate initializers | Tables and sizes without an evaluator for functions |
| One module body per target under one signature, plus target constants | A contract cannot differ between targets, and no code goes unchecked for being inactive |
| `let x = &p;` and `let x = &mut p;` name a place to the end of the block, with the rules of an argument held during a call | Several statements on one sub-place, and a name for an accessor's result to prove things about. No reference type and no lifetime |
| An alias's extent is the enclosing block and is never inferred | Inferring the end of a borrow is where a borrow checker starts |
| An alias is fixed and cannot be re-pointed | A cursor needs regions to check; it stays with ownership, handles and the lifetime library |
| An alias may be an accessor's result | Otherwise nothing can be proved about a yielded place inside the function that returns it |
| No value contains a reference; no confined or non-escapable types | That would be a borrow checker under another name |
| An access to a `Copy` value ends with its expression | `v.push(v.len())` |
| Accessors return places: `-> &T`, `-> &mut T` | Indexing and dereference without first-class references |
| An accessor's result must be rooted in what the caller lent | A place must not outlive the storage it names |
| A tuple of places is a place | Lending two places at once |
| Struct places are open or whole; partial moves are allowed and restored before use | Replaces `mem::replace` and `Option::take` |
| States must agree where paths join; no drop flags | No hidden run-time state |
| Enums have no open state | Simplicity |
| A by-value `match` moves only in arms that bind by value | The arm that takes nothing should not have to put it back |
| A `match` with a `&` or `&mut` scrutinee can be a place | `Option` can define its own payload accessor |
| Distinct fields of a struct borrow independently | Needed by every method that reads one field while lending another |
| `Drop` interface; destructor, then fields in declaration order | |
| `drop` may leave fields moved out | A destructor must be able to hand its tokens to `free` |
| A type implementing `Drop` is not made linear by its fields; `drop` must consume them | Leak-freedom without making every container linear |
| Prefix `*r`; `.` dereferences its left side and nothing else does | Explicit where a value is passed or compared; quiet where a member is reached |
| `Ptr<T>` is non-null; `Option<Ptr<T>>` is a nullable pointer | A null test is a `match` |

## Logic

| Decision | Reason |
|---|---|
| Lean's type theory; a small kernel checks proof terms | |
| Types classify; no `ghost` keyword | |
| `Int` built in, `Nat` a refined `Int`; bounded integer snapshots without arithmetic | |
| `logic fn` is total; a lemma is a logic fn returning a proof | One notion |
| A logic fn with a permission in its signature is a resource step, not a term | Creating a token must give a fresh location each time; the signature decides, so no new keyword |
| A snapshot describes permissions and never contains one | A snapshot can be duplicated |
| Totality: structural recursion or `#[decreases(e)]` | |
| Logical operators are total (`a / 0` is `0`) | No undefined terms in the logic |
| Naming a runtime place in logical code reads its model; `snap(x)` asks for the representation | Public contracts should not depend on representation: a deep clone equals its original in model, not in snapshot |
| `prove(P)` is an expression yielding a proof; `by e` after it gives the proof, and `by compute` or `by linear` names one procedure. `by` is written nowhere else | Producing a proof is one form with one grammar |
| A procedure is anything that returns a term the kernel checks | No procedure is trusted, so the list can grow without touching soundness |
| A proof step changes what is left to prove: a closure, a `match`, an `if`, a `rewrite`. There are no tactics that leave unnamed subgoals | The structure of a proof is in its text |
| `rewrite t => u [using e];` makes the checker compare modulo one equality or equivalence, to the end of the block; both terms are always written | Explicit, directional, and no search. A rewrite changes how things are compared, not the facts, so scoping needs no undoing |
| No list of chosen facts and no braces form for `rewrite` | `subst` handles one fact; a plain block narrows the extent |
| Equalities are otherwise used through `sym`, `trans`, `congr`, `subst` | Library lemmas, no language rule |
| `cast` stays for assigning a token across an index equality | |
| Holes try a known fact, `compute`, `linear`, and nothing else | Deterministic, explainable proof search |
| No procedure for sequences; the procedure list stays narrow | |
| No loop-invariant construct; kept facts and kept permissions are `let mut` bindings | One general mechanism |
| A logic fn's body is visible only in its file; there is no way to expose one | Nothing depends on another item's body, so checking is per item |
| `unreachable(p: @False) -> !` is a library function | No special form for contradictions |
| Final values may appear only inside proofs and propositions until the borrow ends | Soundness of reasoning about values that do not exist yet |
| Nothing is known of a final value replaced inside a loop | Simplicity over completeness |

## Contracts

| Decision | Reason |
|---|---|
| `needs(..)` and `gives(..)` blocks holding only proofs and permissions | They are lists of implicit inputs and outputs, not propositions |
| The blocks introduce no variables | Values are ordinary parameters and results |
| A `prop` is declared by arms, each with witnesses and a condition; a proof is built with `Name::Arm(w) @ proof` and used by matching | Building is constructive: a witness must be given |
| A match on a proof produces a proof; a witness does not leave it as a value | Two proofs of one proposition are the same proof, so a proof does not record its witness |
| A witness needed as a value is a logical result, a logical field or a kept binding | The dependency is then visible in the signature |
| Choice is the library functions `choose` and `choose_spec`, not a form of matching | A call does not read as taking a proof apart |
| An initialized cell is the home of what its stored value holds; `PointsTo` is only the right to reach the cell | Fractions of the right can be split without splitting what is stored |
| A witness may also be returned as a logical result | Sometimes the value reads better beside the proof than inside it |
| A permission with state stays a permission: it may sit in `needs` and `gives` and be found by type | Stating primitives on fully indexed tokens was considered and costs more than it gives |
| Proofs in `needs` are discharged as holes; permissions are found by exact type | |
| `#` at a call passes or binds entries explicitly | A second, optional channel |
| Permissions take the same three modes as data | |
| `final(x)` for a `&mut` parameter and for a `&mut` accessor result | |
| Closure types carry no contracts; permissions are ordinary closure parameters | |
| Contracts are optional per function; verification is not a mode | |

## Operations

| Decision | Reason |
|---|---|
| Shape preconditions are proved, magnitude preconditions are checked | Bound facts are usually local; overflow facts are not |
| `v[i]` carries its bound as an obligation; no bounds checks are emitted | Performance, and the test is usually already there |
| No checked variants; `assert(c)` gives `@c` | Aborts stay visible in the source |
| `v[i]` via `Index`/`IndexMut`; fixed arrays `[T; N]` built in | |
| `?`, bound to an interface, no implicit error conversion, refused while a linear value is live | |
| `for i in a..b` built in, with the range fact in scope | A `for` over an iterator knows only what `next` gives |
| One `Iterator` interface; an iterator over a collection holds references from the lifetime library | One desugaring of `for`, adapters written once, and traversals that carry their own state |
| `for x in &p` and `for x in &mut p` open a `using` scope over `p` | The common loop needs no scope written out; the language still knows only interfaces |
| `for` takes an `Iterator`, or else a `Consume` | A single `into_iter` for both needs a blanket implementation beside ordinary ones |
| `.` looks through `Deref` for fields and methods; arguments and operands do not | Elements of a loop are references; explicit `(*u).f` everywhere is noise |
| A receiver may have a type that dereferences to `Self` | `iter` takes a reference value, not a borrow |
| `&p` in other value positions is not a lend | It would hold `p` to the end of the block with only an `&` to show it |

## Generics

| Decision | Reason |
|---|---|
| Interfaces with laws; nominal, explicit implementations | Laws are what make generic code provable |
| Conditional implementations; no general blanket implementations; no specialization | Coherence stays simple |
| Associated types as sugar for an implicit parameter, never used for selection | |
| Const parameters: integers, with literal or parameter arguments | |
| An interface method may have a default body, which an implementation may replace; callers know the declared contract only | Adapters on every iterator, with per-type versions where one is faster; a later override cannot break a caller's proof |
| An associated permission type for what a method needs; a `move` closure's is the permissions its body borrows | A stored closure cannot capture or own a borrowed permission, so it is passed at each call |
| Permission types form tuples | An adapter needs what its parts need |
| An interface may take a logical parameter of an opaque type | `Allocator<a>` |
| No interface values in the first version | |
| A runtime type takes logical parameters only of opaque types | Type equality never needs arithmetic |
| Standard interfaces (`Eq`, `Ord`, `Hash`, ..) carry laws; `Clone` preserves the model | A deep clone has a different representation |

## Permissions and memory

| Decision | Reason |
|---|---|
| Three sorts: data, proofs, permissions | |
| One primitive, `Token<R>(loc, v)`, over a `Resource` interface, with five rules | Everything else is library |
| A sixth rule, Validate-two, for two borrowed tokens with different values | Two `&` arguments may be one token; unequal values show they are not |
| Permissions may be fields of any struct, enum or union | No built-in permission collections |
| A permission may be declared `!Discard` | |
| The stored value is the token's state, not a type index | A write through a `&mut` place must not change a type |
| Struct fields may depend on sibling fields, including a sibling token's state | A container's tokens are typed by its own fields |
| Index mismatches on named tokens become equality obligations | Exact matching is too strict for arithmetic |
| Memory is blocks, ranges and offsets; no pointer-integer casts | |
| The memory permissions are `!Discard` for every `T`; `vacate` empties cells of `Copy` values without reading them | No class that depends on `Copy`; a dropped token would strand its allocation anyway |
| `Block` is `!Discard` | A leaked allocation is a compile error |
| `free` needs a block of more than zero cells; an empty block is discarded, not freed | An empty block can be made at any address and must not be authority to deallocate |
| Range place primitives; a bulk `move_range` | |
| The block token names its allocator and is a library permission over an authoritative map | Authority to free belongs to a particular allocator; mixing allocators is a type error |
| A byte-level view of memory, with trusted steps between uninitialized bytes and uninitialized cells | Without it an allocator cannot be written in the language |
| A container takes its allocator per call, carries the allocator's identity in its type, and is `!Discard` | A value cannot hold a reference to an arena; linearity makes the explicit style safe |
| Functions that take an allocator return a `Result` on failure | The caller chose the allocator and can handle its exhaustion |
| A whole structure in an arena is released by an erased walk: `Held<T>`, `held(x)`, the trusted `abandon`, and a `Dissolve` interface | Following pointers at run time only to return tokens that are not in memory is wasted work |
| Everyday containers (`Vec<T>`) are wrappers over the allocator-taking form at the system allocator | The two have different interfaces, and a wrapper needs no language rule |
| A union (an enum with a logical tag) for inline, partly initialized storage | Address-keyed tokens cannot describe storage that moves |

## Trust

| Decision | Reason |
|---|---|
| No `assume` | |
| Only imported C declarations carry assumed contracts, each `trusted "reason"` | One reviewable place |
| Every imported function is trusted, and its declaration asserts a frame | A C function can disturb storage it was never passed |
| Conditional resources ride in enum payloads or in result-computed indices | |

## First-class references

| Decision | Reason |
|---|---|
| The lifetime library is part of the first version | Cursors and stored references need it |
| `needs(&Alive(k))` is always written | Explicit over implied |
| Eleven trusted rules, stated over any permission | |
| A closure without `move` cannot consume a capture | Its type does not say how often it is called |
| Shapes by value and by `&` only; a borrowed shape is projections into the original place | A shape's layout differs from the type's, and a mutable shape could break a struct's dependent fields |
| The package is the unit of distribution, not of compilation; an item depends only on other items' declarations | No rule forces a large unit of checking or code generation |
| The specification does not assume a C backend | Machine code may be generated directly later |
| An import block is complete in itself and is checked against its header by a C compiler; structs are full or opaque, constants stated | A binding does not depend on how the compiler generates code |
| No parameter mode for C outputs | A pointer and a contract say it; the binding wraps it once |
| A module is a directory whose files share one namespace; a package is a tree of modules | Nothing declares the tree a second time |
| Four visibilities: the file by default, then `pub(mod)`, `pub(pkg)`, `pub` | Privacy guards invariants, so the default is the tightest; the directory alone is too coarse |
| `import path;` binds the last segment and names are used qualified; a braces list brings names in; no wildcard; imports are per file | Where a name comes from is answerable at its use |
| A type's own methods need no import; methods from implementations written elsewhere need the interface's module imported | An unrelated dependency cannot change or break a call; own methods just work |
| A method clash is an error, never resolved by precedence | A new method cannot silently change what a call means |
| No re-exports | Whether a name is visible is read off its declaration |
| Modules of one package may use each other freely; packages are acyclic | Layering is forced only where code is distributed separately |
| Wrapping, checked, overflowing and saturating arithmetic are methods; `+` stays checked and there are no wrapping operators | The default aborts on overflow; anything else is said by name |
| `as` is checked when narrowing; `truncate`, `try_from`, `cast_signed`, `cast_unsigned` are the other conversions | A conversion never loses bits silently |
| Integers convert to and from byte arrays by value; floats to and from their bits | Parsing and serialization need no reinterpretation of memory |
| `static` is an immutable global read without a permission; its type is `Discard` | Nothing writes it, and nothing could consume a linear value in it |
| `static mut` is guarded by the ordinary memory permission, handed out by `acquire` and returned by `release` | Static memory is memory from another source, not another kind of permission |
| `acquire` promises a value of the type, not the initial value | It may be acquired again after a release |
| No mutable state without a permission, and no code before `main` | State shows in signatures; startup has no hidden order |
| A `static mut` stands for a library cell in an immutable static | The language needs only `static` once a constant can call a constructor |
| Function pointers `fn(..) -> R` carry no contract; a function with one is not converted | A contract in a structural type makes type equality compare propositions; structs with proof fields carry most guarantees |
| Function pointers are not compared | The C compiler may merge or duplicate functions |
| `extern fn` is a separate type with an exact C prototype; a value of it is called only in trusted code | C on the other side keeps no contract |
| A lookup that may fail returns an ordinary `Option` of a library reference; the language has no optional place | An enum of places that cannot be stored is a second kind of `Option` |
| A failed exclusive lookup returns the reference it was given | Otherwise the collection is unreachable for the rest of the scope |
| No handle interfaces | An index with a fact about it needs none |
| A reference keeps its lifetime; there is no rule to shorten one. Places that need a common lifetime are lent together | A proof that one lifetime outlives another needs a guarantee that the longer cannot end first, and nothing gave one |
| Closures generic in a logical value; `with_cell`; slices as reference targets | What the library needed from the language |

## Left out of the first version

Invariants (and with them `Mutex`, atomics, reference counting), threads,
interface values, green threads.
