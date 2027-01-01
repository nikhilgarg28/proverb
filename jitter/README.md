# Jitter

Jitter runs functions of a program while they are being compiled. Each run
has a process of its own, which confines crashes and state. A function is
compiled when a run first calls it. It is linked once, into memory that all
runs share. Jitter needs Linux on x86-64 or 64-bit ARM, or macOS on 64-bit
ARM. `src/arch` has what differs between the processors, and `src/memory` and
`src/isolate/process` have what differs between the systems. It is a Rust
workspace of its own, and neither it nor its [store](store/README.md) depends
on the Proverb compiler.

## Build and test

Use stable Rust from this directory. The tests compile some functions with
the system's `cc`.

```sh
cargo test --locked --workspace
cargo run --locked --features demo --example embed
```

The [example](examples/embed.rs) runs two calls and prints `main(20) = 42`
and `main(0) = 7`. The feature `demo` has the compiler for the small
language that it and the tests use.

## How a run works

```text
compiler process                         worker process
  threads that call Image::run    fork     one child for each run
        |                      <-------->        |
        |  writes                                |  can only read
        +-----------> shared memory <------------+
```

A [worker](src/isolate/worker.rs) is a fresh process of the embedder's own
executable, which does nothing but fork. The compiler and the worker map
the same [memory](src/space.rs):

- **Slots** say where each function is. Every image has its own.
- **Text** holds a gate for each function, then bodies, constants and
  tables. A gate jumps to where its slot says. Code calls every function
  through its gate, so it does not change when its callees do.
- **Zeroed storage** is private to each run.

The slot of a function that is not there yet leads to an entry that saves
the arguments, asks the compiler for the function by its number and waits.
The thread that called [`Image::run`](src/isolate/mod.rs) gets that request,
[finds or compiles](src/engine.rs) the object, [links](src/link.rs) it,
writes its address to the slot and answers. The call then goes on. Other
runs call the function directly from then on.

On ARM they do not. A core there can still have old bytes for the memory of new
code, until its thread synchronizes. A run that was answered did so, but others
did not. So each run has [slots of its own](src/isolate/own.rs) there. It copies
those of the image when it starts, and with each answer those that are new on a
list that the compiler keeps.
Once a run has started a thread, new slots lead through an instruction that
synchronizes at each call.

On macOS three things differ:

- A process can only run shared code from a memory object of the kernel, and
  can only leave that to a process that it starts. So a `Linked` program, which
  another process runs, takes a copy of the code that it can reach.
- No process ends with its parent. Each run has a thread that waits for the end
  of the worker, or for the compiler to let go of the run, and then ends it. The
  worker ends when its connection to the compiler does.
- Runs have no limit on their memory, as macOS does not enforce one.

An [`ImageFactory`](src/isolate/factory.rs) keeps its worker for the next
image. A function whose input did not change, and whose storage is where it
was, needs no object there. Bodies of earlier images stay until their memory
is three quarters full. The next image then gets a new worker.

## Embedding

1. Describe a program with a [`Revision`](src/revision.rs), or list its
   functions in a [`Program`](src/lib.rs). A `Function` has a name, the
   bytes that it is compiled from, and a digest of everything else that
   decides the result, such as the signatures of what it calls. A revision
   must give the same answers for as long as it exists.
2. Implement [`Codegen`](src/lib.rs). It returns a relocatable ELF object
   for a function, on macOS too, and its identity must change with everything
   that affects all objects. Functions are called as C functions of the system
   are. An object
   - defines `jitter_body_NAME` and exports nothing else
   - calls other functions as `jitter_call_NAME`
   - refers to storage as `jitter_data_NAME`
   - may use `memcpy`, `memmove`, `memset`, `malloc`, `aligned_alloc`,
     `free`, the helpers for 128-bit division
     `__udivti3`, `__divti3`, `__umodti3` and `__modti3`, and
     `jitter_abort(uint64_t)`, which ends the run with that number
   - may keep two words for each thread: `jitter_scratch(size_t)` gives their
     address, and the first of them is the address of that many bytes, which
     are freed when the thread ends
   - may start a thread with `jitter_thread_start(run, argument)`, which gives
     zero when the system refuses, and wait for it with
     `jitter_thread_join(thread)`. The thread calls
     `run(void **result, void **argument)` once
   - calls other functions of the C library as `jitter_outside_NAME`, if it is
     for a `Linked` program and `offers` says that the library has them
   - has constants, but no data that it writes to.

   Any other import, export or section is an error.
3. Make a [`Client`](src/engine.rs) from a Tokio runtime for the store, the
   [store](store/README.md) and the code generator. Objects are stored by
   their function's input and the identity of the code generator.
4. Make an `ImageFactory` from the path of an executable that calls
   `worker_main` before anything else when its first argument is
   `--image-worker`. The executable must stay as it is.
5. Call `prepare` for each program and `run` for each entry, from as many
   threads as there are to be runs at a time. An entry takes and returns one
   64-bit integer. The time limit includes compiling. A run that reaches it
   is killed and returns a `TestTimeout`, and one that calls `jitter_abort`
   returns a `TestAbort`.

Call `prestart` where it is known early that there will be a program. It
starts the worker without waiting for it. `Client::save` sends new objects
to the store and `saved` also waits for them.

Storage is declared with the revision and checked before the first run.
`zeroed` storage can be written to. `initialized` storage is constant and can
hold addresses of functions, which are those of their gates. It is placed
when a body that reads it is linked. `Initializer::deferred` puts off making
the bytes until then. What compiled code assumes about the size and layout
of storage has to be part of its input.

Jitter trusts the program and its compiler. It does not check signatures,
and a run can do whatever its process can.
See the [Proverb driver](../compiler/crates/driver/src/jit.rs) for how a
compiler uses Jitter.

## Timings

`Client::with_timings` keeps a [row](src/timing.rs) for each function that a
run waited for: where its object came from, how long looking it up,
compiling and linking took, and an error if there was one. `Image::links`
counts the functions that were linked for an image and those that it took
over, and `Client::stats` counts the objects.
