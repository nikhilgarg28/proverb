"""Measure development test sessions and validate the result of each edit."""
import argparse
import contextlib
import ctypes
import json
import math
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time


def child_usage():
    """Cumulative resources of reaped children, sampled outside the timer."""
    if os.name == "posix":
        import resource
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        return {"process_cpu_ms": 1000 * (usage.ru_utime + usage.ru_stime),
                "process_system_ms": 1000 * usage.ru_stime,
                "minor_faults": usage.ru_minflt, "major_faults": usage.ru_majflt,
                "voluntary_switches": usage.ru_nvcsw, "involuntary_switches": usage.ru_nivcsw}
    times = os.times()
    return {"process_cpu_ms": 1000 * (times.children_user + times.children_system)}


def clock_ns():
    if sys.platform == "linux":
        return time.clock_gettime_ns(time.CLOCK_MONOTONIC)
    return time.perf_counter_ns()


def launch_breakdown(stage, start, complete, wall):
    """Disjoint portions outside the startup and request timers."""
    if stage.get("main_ns") is None:
        return {}  # Older baselines and platforms without a shared clock.
    main, session, request = (stage[k] for k in ("main_ns", "session_ns", "request_ns"))
    ready = session + round(stage["ms"] * 1e6)
    if not start <= main <= session <= ready <= request <= request + wall <= complete:
        raise RuntimeError("invalid process and session clock ordering")
    return {"launch_ms": (main - start) / 1e6,
            "dispatch_ms": (session - main) / 1e6,
            "first_input_ms": (request - ready) / 1e6,
            "completion_gap_ms": (complete - request - wall) / 1e6}


def adopt_daemons():
    """A command compiles in a daemon that is not its child. Make it ours, so
    that its work counts among that of our children."""
    child_subreaper = 36  # PR_SET_CHILD_SUBREAPER of <linux/prctl.h>
    if sys.platform == "linux" and ctypes.CDLL(None).prctl(child_subreaper, 1, 0, 0, 0):
        raise RuntimeError("cannot adopt the daemon")


def compiling(process, compiler, root, env):
    """The process that compiles for a command. Older compilers have no daemon."""
    status = subprocess.run([compiler, "daemon", "status"], cwd=root, env=env,
                            capture_output=True, text=True).stdout
    daemon = re.match(r"daemon (\d+) ", status)
    return int(daemon[1]) if daemon else process.pid


def environment(sysroot):
    env = dict(os.environ, PROVERB_DAEMON_IDLE="0")
    if sysroot is not None:
        env["PROVERB_SYSROOT"] = str(sysroot)
    return env


def launch(stack, compiler, root, jobs, jitter, env, verify):
    log = stack.enter_context((root / "stderr").open("w"))
    args = [compiler, "test", "--session", "--timings", "-j", str(jobs)]
    if verify:
        args.append("--verify-incremental")
    args.append("--jit" if jitter else "--aot")
    process = stack.enter_context(subprocess.Popen(
        args + ["report"], cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=log, text=True, env=env,
    ))
    return process


def startup_breakdown(stage):
    """Partition elapsed startup by the union of the worker intervals."""
    limit = round(stage["ms"] * 1e6)
    previous = covered = 0
    for span in sorted(stage["intervals"], key=lambda entry: entry["start_ns"]):
        start, end = span["start_ns"], span["end_ns"]
        if not 0 <= start <= end <= limit or span["input_bytes"] < 0:
            raise RuntimeError(f"invalid startup interval {span}")
        covered += max(0, end - max(previous, start))
        previous = max(previous, end)
    return {"covered_ms": covered / 1e6, "uncovered_ms": (limit - covered) / 1e6}


def request(process, revision, start, expected, jitter, command="run"):
    print(command, file=process.stdin, flush=True)
    report = None
    for line in process.stdout:
        now = clock_ns()
        event = json.loads(line)
        if event.get("event") == "finished":
            if report is not None or event.get("code") != expected or event.get("name") != "report":
                raise RuntimeError(event)
            report = now
        if event.get("event") == "revision-complete":
            if report is None or event["revision"] != revision or event["success"]:
                raise RuntimeError(event)
            stages = event["stages"]
            if any(s["stage"] == "jitter-unit" for s in stages) != jitter:
                raise RuntimeError("unexpected execution path")
            row = dict(result_ms=(report-start)/1e6, complete_ms=(now-start)/1e6,
                       stages=stages, snapshot=event.get("snapshot"))
            # Older baselines do not emit coordinator boundaries. Never
            # sum nested stage timers or worker times to estimate elapsed time.
            if "wall_ns" in event:
                phases = {}
                previous = 0
                for phase, end in event["wall_ns"]:
                    if end < previous or phase in phases:
                        raise RuntimeError(f"invalid single-report timeline {event['wall_ns']}")
                    phases[phase] = (end-previous)/1e6
                    if phase == "report":
                        row["driver_result_ms"] = end/1e6
                    previous = end
                row["phases_ms"] = phases
                row["outside_ms"] = row["complete_ms"] - previous/1e6
                row["cache"] = event.get("cache")
                for stage in stages:
                    if stage["stage"] == "session-startup" and "intervals" in stage:
                        row["startup"] = startup_breakdown(stage)
                        row["startup"].update(launch_breakdown(stage, start, now, previous))
                        # Includes process launch, transport and coordinator gaps.
                        row["startup"]["outside_session_ms"] = row["outside_ms"] - stage["ms"]
            return row
    raise RuntimeError(f"driver stopped with status {process.wait()}")


def mixed_edits(args):
    # The ordinal names a stable function even as its position changes.
    count = args.functions - 2
    width = len(str(count))
    values = [10**width + 2*k for k in range(count)]
    order = list(range(count))
    chosen = 0
    for i in range(args.samples + 1):
        if i and i % 13 == 0:
            order.reverse()
        if i and i % 4 == 0:
            chosen = (chosen + 1) % count
        if i:
            edited = chosen if i % 3 else (chosen + 1) % count
            values[edited] ^= 1
        gap = " " * ((i // 7) % 2)
        functions = "".join(f"fn val{k:0{width}}() -> u32 {{ {values[k]}u32 }}\n"
                            for k in order)
        caller = f"fn caller() -> u32 {{ val{chosen:0{width}}() }}\n"
        report = "#[test] fn report() -> Result<(),u32> { Err(caller()) }\n"
        yield gap + functions + caller + report, values[chosen], None


def targets(row, counts):
    """Of the test target and of the library, the counts that a run has: the
    library has a check of its own only for a comparison."""
    return counts if row.get("verify_incremental") else counts[:1]


def check_mixed_replay(row):
    # On edits that change only a literal, even a Core store reset
    # should leave the other typed exports reusable.
    i = row["sample"]
    if i % 4 and i % 7 and i % 13:
        counts = [(s["reused"], s["recomputed"]) for s in row["stages"]
                  if s["stage"] == "typed-export"]
        n = row["functions"]
        if counts != targets(row, [(n, 1), (n - 2, 1)]):
            raise RuntimeError(f"sample {i} expected one changed export per target, got {counts}")


def check_moving_replay(row):
    """A byte displacement must meet the same work budget as a fixed-width edit."""
    check_leaf_replay(row)
    if not row["sample"]:
        return
    n = row["functions"]
    bodies = [(s["visited"], s["relocated_exports"], s["declarations_reused"])
              for s in row["stages"] if s["stage"] == "resident-bodies"]
    if bodies != targets(row, [(1, n, True), (1, n - 2, True)]):
        raise RuntimeError(f"sample {row['sample']} unexpected relocation counts {bodies}")


def check_leaf_replay(row):
    """Check what an edit costs, independently of wall time."""
    if not row["sample"]:
        return
    n = row["functions"]
    # Two methods share one top-level impl. Its header, the struct and
    # the enum contribute elaboration jobs but no executable bodies.
    headers = 3 if row.get("edit_method") else 0
    roots = n + 1 if headers else n
    other_files = 1 + row.get("siblings", 0) if row.get("modules") else 0
    # All helpers live in the second module. Its groups are unchanged.
    groups = ((n - (4 if headers else 3) + 127) // 128 + other_files - 1
              if other_files else roots // 128)
    # No test is in the library as others use it, so nothing of it is lowered.
    # The first edit is the first to call its helper.
    calls = row.get("edit_method") or row.get("edit_body")
    erased = 2 if calls and row["sample"] == 1 else 1
    # The files of the library without its tests are selected in any case.
    selected = [
        ("module-revisions", [(other_files, 1), (other_files + 1, 0)]),
        ("selected-source-groups", [(groups, 1)]),
        ("root-projections", [(1, 0), (1, 0)]),
        ("external-projections", [(other_files, 0)] * 2),
    ]
    if not row.get("verify_incremental"):
        selected.append(("compared-files", [(other_files, 1)]))
    checked = [
        ("interface-revisions", [(1, 0), (1, 0)]),
        ("resolved-environment", [(1, 0), (1, 0)]),
        ("typed-export", [(n, 1), (n - 2, 1)]),
        ("elaborated-decl", [(n + headers, 1), (n - 2 + headers, 1)]),
        ("checked-body", [(n, 1), (n - 2, 1)]),
        ("erased-instance", [erased, 0]),
        ("resident-bodies", [(True, True, 1)] * 2),
        ("elaboration-ready", [(True, 1)] * 2),
        ("admission-work", [(True, 1)] * 2),
    ]
    for stage, expected in selected + [(stage, targets(row, both)) for stage, both in checked]:
        rows = [s for s in row["stages"] if s["stage"] == stage]
        if stage == "resident-bodies":
            actual = [(s["declarations_reused"], s["sparse"], s["visited"]) for s in rows]
        elif stage in ("elaboration-ready", "admission-work"):
            count = "visited" if stage == "elaboration-ready" else "body_jobs"
            actual = [(s["sparse"], s[count]) for s in rows]
        elif stage == "erased-instance":
            actual = [s["recomputed"] for s in rows]
        else:
            actual = [(s["reused"], s["recomputed"]) for s in rows]
        if actual != expected:
            raise RuntimeError(f"sample {row['sample']} {stage} expected {expected}, got {actual}")


def beside(kind):
    """Match the leaf offset even when only the candidate contains the macro."""
    if kind in ("plain", "copy"):
        attr = "#[derive(Copy)]"
        return (attr if kind == "copy" else " " * len(attr)) + "\npub struct Marker { pub v: u32 }\n"
    header = ("use std::macros::Expr;\n"
              "macro fn square(x: Expr<u32>) -> Expr<u32> { `{ let v = $x; v.wrapping_mul(v) }` }\n")
    body = "pub fn marker(n: u32) -> u32 { "
    expanded = body + "{ let v = n; v.wrapping_mul(v) } }\n"
    fixed = header + body + "square!(n) }\n"
    return fixed if kind == "fixed" else expanded.rjust(len(fixed))


def check_beside(row):
    """A restarted test may load a few roots. It must not visit every filler."""
    if not row["sample"]:
        return
    stages = row["stages"]
    # A test target may cover its library after a file comparison.
    # A missing body stage by itself is never evidence for that.
    targets = sum(s["stage"] == "typed-export" for s in stages)
    if targets != 2 and not (targets == 1 and any(s["stage"] == "compared-files" for s in stages)):
        raise RuntimeError(f"sample {row['sample']} unexpected target count {targets}")
    for stage, field, maximum in [
        ("resident-bodies", "visited", 5 if row["fresh"] else 1),
        ("checked-body", "recomputed", 4 if row["fresh"] else 1),
    ]:
        counts = [s[field] for s in stages if s["stage"] == stage]
        if len(counts) != targets or any(n < 1 or n > maximum for n in counts):
            raise RuntimeError(f"sample {row['sample']} {stage}.{field}: "
                               f"expected 1..{maximum} per target, got {counts}")
    if row["mode"] == "jitter":
        emitted = [s["recomputed"] for s in stages if s["stage"] == "jitter-object"]
        if emitted != [1]:
            raise RuntimeError(f"sample {row['sample']} expected one JIT object, got {emitted}")


def edits(args):
    if args.edit_some:
        # Keep the visible API fixed. A warm edit of the producer must
        # refresh its readers without visiting the unrelated functions.
        prefix = ("trait Read { fn read(&self) -> u32; }\n"
                  "impl Read for u32 { fn read(&self) -> u32 { 32 } }\n"
                  "impl Read for u64 { fn read(&self) -> u32 { 64 } }\n")
        prefix += "".join(f"fn unused_{i}() -> u32 {{ {i}u32 }}\n"
                          for i in range(args.functions - 5))
        for i in range(args.samples + 1):
            width = 64 if i % 2 else 32
            source = (prefix + f"fn hidden() -> Some<|S: Read| -> S> {{ 1u{width} }}\n"
                      "fn caller() -> u32 { hidden().read() }\n"
                      "#[test] fn report() -> Result<(),u32> { Err(caller()) }\n")
            yield source, width, None
        return
    if args.edit_body or args.edit_method:
        caller = "let n = Number { value: 3u32 }; n.other()" if args.edit_method else "leaf()"
        rest = "".join(f"fn unused_{i}() -> u32 {{ {i}u32 }}\n"
                       for i in range(args.functions - 5 - int(args.edit_method)))
        rest += ("fn left(x: u32, _y: u32) -> u32 { x }\n"
                 "fn right(_x: u32, y: u32) -> u32 { y }\n"
                 f"fn caller() -> u32 {{ {caller} }}\n"
                 "#[test] fn report() -> Result<(),u32> { Err(caller()) }\n")
        for i in range(args.samples + 1):
            value = 10000 + i
            body = (f"let x = {value}u32; if true {{ right(0u32, x) }} else {{ 0u32 }}"
                    if i % 2 else f"left({value}u32, 0u32)")
            if args.edit_method:
                prefix = ("struct Number { value: u32 }\nimpl Number {\n"
                          f"fn read(&self) -> u32 {{ {body} }}\n"
                          "fn other(&self) -> u32 { self.read() } }\n"
                          "enum Shade { Light, Dark }\n")
                yield prefix + rest, value, None
            else:
                yield f"fn leaf() -> u32 {{ {body} }}\n" + rest, value, None
        return
    if args.edit_width:
        # Put the edit first so every subsequent absolute position moves.
        rest = "".join(f"fn unused_{i}() -> u32 {{ {i}u32 }}\n"
                       for i in range(args.functions - 3))
        rest += ("fn caller() -> u32 { leaf() }\n"
                 "#[test] fn report() -> Result<(),u32> { Err(caller()) }\n")
        for i in range(args.samples + 1):
            value = (10000 if i % 2 else 1000000) + i
            yield f"fn leaf() -> u32 {{ {value}u32 }}\n" + rest, value, None
        return
    if args.edit_mixed:
        yield from mixed_edits(args)
        return
    if args.edit_signature:
        prefix = "".join(f"fn unused_{i}() -> u32 {{ {i}u32 }}\n"
                         for i in range(args.functions - 2))
        for i in range(args.samples + 1):
            ty, arg = ("bool", "true") if i % 2 else ("u32", "42u32")
            value = 10000 + i
            source = (prefix + f"fn leaf(_x:{ty}) -> u32 {{ {value}u32 }}\n"
                      f"#[test] fn report() -> Result<(),u32> {{ Err(leaf({arg})) }}\n")
            yield source, value, None
        return
    if args.edit_predicates:
        bounds = [10] * (args.functions - 1)
        last = len(bounds) - 1
        for i in range(args.samples + 1):
            pos = (0, last, last, 0)[(i - 1) % 4]
            bounds[pos] = 11 if bounds[pos] == 10 else 10
            source = "".join(f"logic fn p{k}(n: Nat) -> Prop {{ n < {n} }}\n"
                             for k, n in enumerate(bounds))
            yield source + "#[test] fn report() -> Result<(),u32> { Err(73u32) }\n", 73, pos
        return
    if args.edit_generic_body:
        prefix = ("fn identity<T>(x: T) -> T { x }\n"
                  + "".join(f"fn unused_{i}<T>(x: T) -> T {{ identity(x) }}\n"
                            for i in range(args.functions - 3)))
        for i in range(args.samples + 1):
            value = 10000 + i
            source = (prefix + f"fn leaf<T>(_x: T) -> u32 {{ identity({value}u32) }}\n"
                      "#[test] fn report() -> Result<(),u32> { Err(leaf(true)) }\n")
            yield source, value, None
        return
    if args.call_chain:
        callers = "".join(f"fn hop_{k}() -> u32 {{ hop_{k-1}() }}\n"
                          for k in range(1, args.functions - 1))
        for i in range(args.samples + 1):
            value = 10000 + i
            source = (f"fn hop_0() -> u32 {{ {value}u32 }}\n" + callers
                      + "#[test] fn report() -> Result<(),u32> "
                      + f"{{ Err(hop_{args.functions-2}()) }}\n")
            yield source, value, None
        return
    extras = args.functions - 3 - int(bool(args.untaken)) - int(args.edit_generic_edge)
    before, after = "identity(" * args.call_depth, ")" * args.call_depth

    def fillers(literal=None):
        return "".join(f"fn unused_{i}() -> u32 {{ {before}{i if literal is None else literal}u32{after} }}\n"
                       for i in range(extras))

    if args.callbacks:
        prefix = ("fn mask(x:i16) -> i16 { x | 1i16 }\n"
                  "fn apply(f:fn(i16)->i16, x:i16) -> i16 { f(x) }\n")
        prefix += "".join(f"fn unused_{i}() -> i16 {{ apply(mask, {i % 32768}i16) }}\n"
                          for i in range(extras - 2))
    else:
        prefix = "" if args.edit_many else fillers()
    if args.edit_static:
        for i in range(args.samples + 1):
            value = 10000 + i
            source = (prefix + f"static DATA: u32 = {value}u32;\n"
                      "fn leaf() -> u32 { DATA }\n"
                      "fn caller() -> u32 { leaf() }\n"
                      "#[test] fn report() -> Result<(),u32> { Err(caller()) }\n")
            yield source, value, None
        return
    if args.edit_generic_edge:
        # A previous root already requested this exact specialization.
        prefix += ("fn identity<T>(x:T) -> T { x }\n"
                   "fn anchor() -> u32 { identity(1u32) }\n")
        for i in range(args.samples + 1):
            value = 10000 + i
            expr = f"identity({value}u32)" if i % 2 else f"{value}u32"
            yield (prefix + f"fn leaf() -> u32 {{ {expr} }}\n"
                   "#[test] fn report() -> Result<(),u32> { Err(leaf()) }\n"), value, None
        return
    if args.edit_caller:
        for i in range(args.samples + 1):
            value = 10000 + i
            source = (prefix + "fn identity(n:u32) -> u32 { n }\n"
                      f"fn leaf() -> u32 {{ identity({value}u32) }}\n"
                      "#[test] fn report() -> Result<(),u32> { Err(leaf()) }\n")
            yield source, value, None
        return
    if args.beside:
        prefix = beside(args.beside) + prefix
    caller = "leaf()"
    if args.untaken:
        calls = "".join(f"let _ = unused_{i}(); " for i in range(args.untaken))
        prefix += f"fn skipped() -> u32 {{ {calls}0u32 }}\n"
        caller = "if leaf() == 0u32 { skipped() } else { leaf() }"
    for i in range(args.samples + 1):
        value = 10000 if args.unchanged else 10000 + i
        if args.edit_many:
            prefix = fillers(value)
        source = (prefix + f"fn leaf() -> u32 {{ {value}u32 }}\n"
                  f"fn caller() -> u32 {{ {caller} }}\n"
                  "#[test] fn report() -> Result<(),u32> { Err(caller()) }\n")
        yield source, value, None


def measure(args, root, jitter, compiler, sysroot):
    (root / "src").mkdir(parents=True)
    (root / "Proverb.toml").write_text('[package]\nname = "suite"\n')
    mode = "jitter" if jitter else "aot"
    env = environment(sysroot)
    with contextlib.ExitStack() as stack:
        process = None
        for i, (source, value, pos) in enumerate(edits(args)):
            command = "run"
            if args.modules:
                start = source.index("fn unused_")
                end = source.index("fn caller()")
                helpers = source[start:end].replace("fn ", "pub fn ")
                source = ("mod helpers;\n" + source[:start].replace("left(", "self::helpers::left(")
                          .replace("right(", "self::helpers::right(") + source[end:])
                if not i:
                    (root / "src/helpers.prvb").write_text(helpers)
                if args.siblings:
                    source = "".join(f"mod peer{k};\n" for k in range(args.siblings)) + source
                    if not i:
                        for k in range(args.siblings):
                            # A homonym of the unchanged test's actual target.
                            (root / f"src/peer{k}.prvb").write_text(
                                f"pub fn caller() -> u32 {{ {k}u32 }}\n")
            if args.ranges:
                header = "fn read(&self) -> u32 { " if args.edit_method else "fn leaf() -> u32 { "
                offset = source.index(header) + len(header)
                replacement = str(value) if args.edit_width else source[offset:source.index("\n", offset)-2]
            if args.ranges and i:
                edit = dict(base=i, path="src/lib.prvb", start=offset,
                            end=offset + len(previous), text=replacement)
                if args.fresh:
                    edit.update(base=0, snapshot=snapshot)
                command += " " + json.dumps(edit)
            elif not args.unchanged or i == 0:
                (root / "src/lib.prvb").write_text(source)
            if args.ranges and (not args.fresh or not i):
                previous = replacement
            if args.fresh:
                before = child_usage()
            start = clock_ns()
            if process is None:
                process = launch(stack, compiler, root, args.jobs, jitter, env, args.verify_incremental)
            row = request(process, 1 if args.fresh else i+1, start, value, jitter, command)
            if args.fresh or not i:
                daemon = compiling(process, compiler, root, env)
            if args.check_lazy_llvm and not i:
                # Check the compiler after a real result. Only the LLVM
                # backend is to load LLVM.
                mappings = Path(f"/proc/{daemon}/maps").read_bytes()
                if any(name in mappings for name in (b"/libLLVM-", b"/libLLVM.so")):
                    raise RuntimeError(f"{mode} session loaded LLVM")
            if args.fresh and args.ranges and not i:
                snapshot = row["snapshot"]
                if not snapshot:
                    raise RuntimeError("expected a checked source snapshot")
            row.update(mode=mode, fresh=args.fresh, functions=args.functions,
                       jobs=args.jobs, sample=i, expected=value, untaken=args.untaken)
            if args.modules:
                row["modules"] = True
            if args.siblings:
                row["siblings"] = args.siblings
            if args.beside:
                row["beside"] = args.beside
                if args.check_beside:
                    check_beside(row)
            if args.callbacks:
                row["callbacks"] = True
                if jitter:
                    unit = next(s for s in row["stages"] if s["stage"] == "jitter-unit")
                    if unit["eligible"] - unit["resolved"] < args.untaken + 3:
                        raise RuntimeError(f"untaken callbacks unexpectedly demanded: {unit}")
            if args.verify_incremental:
                row["verify_incremental"] = True
            if args.unchanged:
                row["unchanged"] = True
            if args.edit_mixed:
                row["edit_mixed"] = True
            if args.edit_method:
                row["edit_method"] = True
                row["ranges"] = args.ranges
            if args.edit_body:
                row["edit_body"] = True
                row["ranges"] = args.ranges
            if args.edit_width:
                row["edit_width"] = True
                row["ranges"] = args.ranges
            if args.edit_many:
                row["edit_many"] = True
            if args.call_chain:
                row["call_chain"] = True
            if args.edit_static:
                row["edit_static"] = True
            if args.edit_some:
                row["edit_some"] = True
            if args.edit_signature:
                row["edit_signature"] = True
            if args.edit_generic_body:
                row["edit_generic_body"] = True
            if args.edit_generic_edge:
                row["edit_generic_edge"] = True
            if args.edit_caller:
                row["edit_caller"] = True
                row["call_depth"] = args.call_depth
            if pos is not None:
                row["predicate_index"] = pos
            status = Path(f"/proc/{daemon}/status")
            if status.is_file():
                for line in status.read_text().splitlines():
                    if line.startswith("VmHWM:"):
                        row["driver_peak_kib"] = int(line.split()[1])
            if args.fresh or i == args.samples:
                exiting = clock_ns()
                process.stdin.close()
                # The guest deliberately returns the edited value via Err.
                if process.wait() != 1:
                    raise RuntimeError("driver did not report the expected failing test")
                row["process_exit_ms"] = (clock_ns()-exiting)/1e6
                if daemon != process.pid and sys.platform == "linux":
                    # Since #1274 the command has waited for it already.
                    with contextlib.suppress(ChildProcessError):
                        os.waitpid(daemon, 0)
                if args.fresh:
                    # Exactly one process tree per request. Include waited
                    # children, linker and shutdown. Never subtract across
                    # live sessions or compare this with first-result time.
                    for key, value in child_usage().items():
                        row[key] = round(value - before[key], 3)
                stack.close()
                process = None
            yield row


def compare(args, root, jitter):
    mode = "jitter" if jitter else "aot"
    versions = {"candidate": (args.compiler, None)}
    if args.baseline:
        versions["baseline"] = (args.baseline, args.baseline_sysroot)
    # Absolute source paths are serialized in the archive. One extra
    # character can push a lookup onto another page in just one run.
    projects = {name: root / f"version-{i}" for i, name in enumerate(versions)}
    if len({len(os.fsencode(path)) for path in projects.values()}) != 1:
        raise RuntimeError("unequal fixture path lengths can change archive page counts")
    times = {name: [] for name in versions}
    with contextlib.ExitStack() as stack:
        runs = {}
        for name, (compiler, sysroot) in versions.items():
            run = measure(args, projects[name], jitter, compiler, sysroot)
            runs[name] = stack.enter_context(contextlib.closing(run))
        for sample in range(args.samples + 1):
            # Alternate the first driver. Never time concurrent requests.
            for name in (reversed(runs) if sample % 2 else runs):
                try:
                    row = next(runs[name])
                except Exception:
                    log = projects[name] / "stderr"
                    if log.exists():
                        print(log.read_text()[-2000:], file=sys.stderr)
                    raise
                if (name == "candidate" and (args.edit_width or args.edit_body or args.edit_method)
                        and not args.verify_incremental and not args.fresh):
                    check_moving_replay(row)
                if name == "candidate" and args.check_leaf:
                    check_leaf_replay(row)
                if name == "candidate" and args.edit_mixed and args.verify_incremental and not args.fresh:
                    check_mixed_replay(row)
                if args.baseline:
                    row["version"] = name
                print(json.dumps(row), flush=True)
                if sample:
                    times[name].append(row["result_ms"])
    for name, values in times.items():
        p95 = sorted(values)[math.ceil(0.95 * len(values))-1]
        label = f"{mode} {name}" if args.baseline else mode
        print(label, f"median {statistics.median(values):.2f} ms",
              f"p95 {p95:.2f} ms", file=sys.stderr)
    if args.baseline:
        deltas = [a - b for a, b in zip(times["candidate"], times["baseline"], strict=True)]
        print(mode, f"median paired difference {statistics.median(deltas):+.2f} ms",
              f"candidate faster in {sum(d < 0 for d in deltas)}/{len(deltas)}", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--runner", choices=("aot", "jitter"), help="isolate one runner for paired controls")
    parser.add_argument("--baseline", type=Path, help="alternate edits with this compiler")
    parser.add_argument("--baseline-sysroot", type=Path, help="override PROVERB_SYSROOT for the baseline")
    parser.add_argument("--check-lazy-llvm", action="store_true",
                        help="require on Linux that a Cranelift session does not load LLVM")
    parser.add_argument("--functions", type=int, default=10000)
    parser.add_argument("--samples", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--modules", action="store_true", help="move the public helpers to a sibling module")
    parser.add_argument("--ranges", action="store_true",
                        help="supply the changed literal or body as a revision-relative byte range")
    workload = parser.add_mutually_exclusive_group()
    workload.add_argument("--edit-some", action="store_true",
                          help="change the private witness of an opaque result")
    workload.add_argument("--edit-method", action="store_true",
                          help="grow and shrink a receiver method before another method and mixed declarations")
    workload.add_argument("--edit-body", action="store_true",
                          help="alternate calls, local bindings and branches before a long suffix")
    workload.add_argument("--edit-width", action="store_true",
                          help="grow and shrink a leaf before all other functions")
    workload.add_argument("--check-leaf", action="store_true",
                          help="require warm declaration reuse and one changed body per target")
    workload.add_argument("--beside", choices=["plain", "copy", "expanded", "fixed"],
                          help="edit a leaf beside a struct, a Copy derive, an expanded or a fixed macro")
    parser.add_argument("--check-beside", action="store_true",
                        help="require bounded warm frontend work on --beside, including after restart")
    workload.add_argument("--unchanged", action="store_true",
                          help="repeat the same filtered request without touching the source")
    workload.add_argument("--edit-mixed", action="store_true",
                          help="cycle literals and bindings, move spans and reverse declarations")
    workload.add_argument("--edit-many", action="store_true",
                          help="edit the leaf and all uncalled literal functions")
    workload.add_argument("--edit-predicates", action="store_true",
                          help="alternate first and last predicate edits with a fixed test")
    workload.add_argument("--call-chain", action="store_true",
                          help="execute a chain of unchanged callers above an edited leaf")
    workload.add_argument("--edit-signature", action="store_true",
                          help="alternate a leaf parameter and its caller between bool and u32")
    workload.add_argument("--edit-static", action="store_true",
                          help="change a static initializer read through an unchanged caller")
    workload.add_argument("--edit-generic-body", action="store_true",
                          help="change only a literal inside a generic caller")
    workload.add_argument("--edit-generic-edge", action="store_true",
                          help="add and remove a call to an already requested specialization")
    workload.add_argument("--edit-caller", action="store_true",
                          help="edit the argument passed to a separate function")
    workload.add_argument("--untaken", type=int, default=0,
                          help="call this many functions behind an untaken branch")
    parser.add_argument("--callbacks", action="store_true",
                        help="give --untaken bodies a callback address and a signed literal")
    parser.add_argument("--call-depth", type=int, default=0,
                        help="nest calls in each unchanged function with --edit-caller")
    parser.add_argument("--verify-incremental", action="store_true",
                        help="also check incremental results against fresh compiler work")
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--siblings", type=int, default=0,
                        help="extra module files with identically named unrelated functions")
    args = parser.parse_args()
    if args.siblings < 0 or args.siblings and not (args.modules and args.fresh and args.ranges):
        parser.error("--siblings needs --modules --fresh --ranges and a nonnegative file count")
    args.compiler = args.compiler.resolve(strict=True)
    if args.baseline:
        args.baseline = args.baseline.resolve(strict=True)
    if args.baseline_sysroot:
        if not args.baseline:
            parser.error("--baseline-sysroot requires --baseline")
        args.baseline_sysroot = args.baseline_sysroot.resolve()
    if args.modules and not (args.edit_method or args.edit_body):
        parser.error("--modules needs --edit-method or --edit-body")
    if args.ranges and not (args.edit_width or args.edit_body or args.edit_method):
        parser.error("--ranges needs --edit-width, --edit-body or --edit-method")
    if args.functions < 3 or args.samples < 1 or args.jobs < 1:
        parser.error("need at least three functions, one sample and one job")
    if args.check_leaf and (args.fresh or args.verify_incremental or args.samples >= 90000):
        parser.error("--check-leaf needs a live session with fixed-width edits and verification off")
    if args.check_beside and (not args.beside or args.verify_incremental or args.samples >= 90000
                              or args.functions < 10):
        parser.error("--check-beside needs --beside, >=10 functions, fixed-width edits and verification off")
    if args.edit_method and args.functions < 6:
        parser.error("--edit-method needs at least 6 functions")
    if args.edit_some and args.functions < 5:
        parser.error("--edit-some needs at least 5 functions")
    if args.edit_body and args.functions < 5:
        parser.error("--edit-body needs at least 5 functions")
    if args.edit_mixed and args.functions < 4:
        parser.error("--edit-mixed needs at least four functions")
    if args.edit_generic_edge and args.functions < 4:
        parser.error("--edit-generic-edge needs at least four functions")
    if args.call_depth < 0 or (args.call_depth and not args.edit_caller):
        parser.error("--call-depth requires --edit-caller and a nonnegative depth")
    if args.untaken < 0 or (args.untaken and args.untaken + 4 > args.functions):
        parser.error("the untaken calls plus four functions must fit in --functions")
    if args.callbacks and (not args.untaken or args.untaken + 6 > args.functions):
        parser.error("--callbacks needs --untaken and room for two extra helpers")
    adopt_daemons()
    for jitter in ([False, True] if args.runner is None else [args.runner == "jitter"]):
        with tempfile.TemporaryDirectory() as directory:
            compare(args, Path(directory), jitter)


if __name__ == "__main__":
    main()
