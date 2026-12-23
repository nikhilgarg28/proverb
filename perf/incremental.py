"""Exercise the live compiler's work budgets, independent of machine speed."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


def records(row, name, count=2):
    stages = [s for s in row["stages"] if s["stage"] == name]
    if len(stages) != count:
        raise RuntimeError(f"{name} expected {count} records, got {len(stages)}")
    return stages


def budget(row, name, limits, field="recomputed"):
    actual = [s[field] for s in records(row, name, len(limits))]
    if any(not isinstance(v, int) or v < 0 or v > limit
           for v, limit in zip(actual, limits, strict=True)):
        raise RuntimeError(f"{name}.{field} budget {limits}, observed {actual}")


def check_timeline(row):
    starts = row["fresh"] or not row["sample"]
    if os.name == "posix":
        fields = ("process_cpu_ms", "process_system_ms", "minor_faults", "major_faults",
                  "voluntary_switches", "involuntary_switches")
        if any((k in row) != row["fresh"] or row.get(k, 0) < 0 for k in fields):
            raise RuntimeError("inconsistent process-tree usage")
        if row["fresh"] and row["process_cpu_ms"] < row["process_system_ms"]:
            raise RuntimeError("system time exceeds total CPU time")
    startup = records(row, "session-startup", int(starts))
    if starts:
        if sys.platform == "linux":
            trace = row["startup"]
            gaps = sum(trace[name] for name in (
                "launch_ms", "dispatch_ms", "first_input_ms", "completion_gap_ms"))
            if abs(gaps - trace["outside_session_ms"]) > 0.000002:
                raise RuntimeError(f"unaccounted process time {trace}")
        names = {span["name"] for span in startup[0]["intervals"]}
        required = {"identity", "prelude", "frontend-prefix", "instances"}
        if "build-library" in names and row["sample"]:
            raise RuntimeError("rebuilt the shipped library on a fresh edit")
        if "build-library" not in names:
            required.update(("map", "container", "frozen-terms", "prefix-check",
                             "validate-program", "decode-program", "decode-bodies",
                             "index-definitions", "index-signatures", "decode-env",
                             "freeze-admit", "freeze", "admit", "growth-prefix",
                             "restore-resolved", "restore-types"))
            # Account for both halves exactly once. Worker overlap is
            # scheduler dependent, so gate input work rather than timing.
            def section(name):
                sizes = [s["input_bytes"] for s in startup[0]["intervals"] if s["name"] == name]
                if len(sizes) != 1 or sizes[0] <= 0:
                    raise RuntimeError(f"unexpected {name} input sizes {sizes}")
                return sizes[0]
            if section("prepared-image") != section("container"):
                raise RuntimeError("prepared session did not use the mapped library")
            spans = startup[0]["intervals"]
            if sum(s["name"] == "map" for s in spans) != 1:
                raise RuntimeError("mapped the prepared library more than once")
            image = next(s for s in spans if s["name"] == "prepared-image")
            for name in ("identity", "frontend-prefix", "freeze-admit", "prelude"):
                jobs = [s for s in spans if s["name"] == name]
                if len(jobs) != 1 or not (
                        image["start_ns"] <= jobs[0]["start_ns"] <= jobs[0]["end_ns"] <= image["end_ns"]):
                    raise RuntimeError(f"expected one {name} job inside prepared startup")
            if section("validate-program") != 40 + section("decode-program") + section("decode-bodies"):
                raise RuntimeError("unaccounted Core program input")
            # Signature records are borrowed from the program payload.
            if section("index-signatures") >= section("decode-program"):
                raise RuntimeError("signature index exceeds its Core header")
            signatures, = records(row, "library-signatures", 1)
            if not 0 < signatures["eager"] <= signatures["decoded"] <= signatures["rows"]:
                raise RuntimeError(f"inconsistent library signature counts {signatures}")
            for name in ("library-definitions", "library-elaboration", "library-prelude", "library-uses", "library-syntax"):
                table, = records(row, name, 1)
                if not 0 <= table["decoded"] < table["rows"]:
                    raise RuntimeError(f"lost demand-driven loading {table}")
            typed, = records(row, "library-typed-functions", 1)
            # The independent elaboration oracle runs check_with_prefix
            # with Bodies::All, including every library function.
            if not 0 <= typed["decoded"] <= typed["rows"] or not typed["rows"]:
                raise RuntimeError(f"invalid typed header counts {typed}")
            if row.get("verify_incremental"):
                if typed["decoded"] != typed["rows"]:
                    raise RuntimeError(f"incomplete reference check {typed}")
            elif typed["decoded"] == typed["rows"]:
                raise RuntimeError(f"lost demand-driven typed headers {typed}")
            # This explicit edit uses primitive operations and no library
            # logic helpers. Allow a small fixed prelude for checking it.
            if (row["fresh"] and row["sample"] and row.get("modules")
                    and row.get("ranges") and row.get("edit_method")):
                budget(row, "finite-instantiation", (0, 0))
                budget(row, "library-prelude", (0,), "decoded")
                budget(row, "library-definitions", (24,), "decoded")
                # This projected closure needs no complete specialization
                # graph. Do not decode the generic library to skip its roots.
                budget(row, "library-signatures", (640,), "decoded")
                # Three full typed headers today. Indexing names and locations
                # must not deserialize all the standard methods.
                if not row.get("verify_incremental"):
                    budget(row, "library-typed-functions", (8,), "decoded")
                if signatures["decoded"] - signatures["eager"] > 32:
                    raise RuntimeError(f"excess signature demand {signatures}")
                # The test report calls Termination through the library
                # implementation it selects, whose members are one row.
                budget(row, "library-elaboration", (1,), "decoded")
                budget(row, "library-uses", (512,), "decoded")
                # Indexed syntax reads should never request a whole-file array.
                budget(row, "library-syntax", (0,), "decoded")
                budget(row, "identity-items", (4, 7), "local")
                prod, test = records(row, "identity-items")
                if prod["shared"] <= 0 or prod["shared"] != test["shared"]:
                    raise RuntimeError(f"missing shared identity index {prod} {test}")
            if names.intersection(("resolve-prefix", "types-prefix")):
                raise RuntimeError("recomputed bundled frontend with a prepared sysroot")
        if required - names or row["startup"]["covered_ms"] <= 0:
            raise RuntimeError(f"incomplete startup trace {required - names}")
    for field in ("open_ns", "runtime_ns"):
        if (field in row["cache"]) != starts:
            raise RuntimeError(f"unexpected cache startup field {field}")
    # Only the pinned first edit can pipeline the test frontend. Never
    # require a particular scheduler interleaving or a minimum wall saving.
    fork = row["fresh"] and row["sample"] and row.get("ranges") and row["jobs"] > 1
    for lane in records(row, "sibling-load", int(bool(fork))):
        span = lane["end_ns"] - lane["start_ns"]
        if not 0 <= lane["overlap_ns"] <= span:
            raise RuntimeError(f"invalid sibling frontend interval {lane}")
    # Executing a checked test should never enumerate pending standard
    # declarations to prepare a possible missing-binding diagnostic.
    records(row, "pending-declarations", 0)
    phases = row["phases_ms"]
    required = {"request", "manifest", "production-load", "test-load",
                "test-check", "children", "runner-finish", "report", "cleanup", "summary"}
    records(row, "jitter-prestart", int(starts and row["mode"] == "jitter"))
    if row["mode"] == "jitter":
        lookup, = records(row, "runner-lookup", 1)
        if lookup["toolchain_probed"]:
            raise RuntimeError("probed host tools without any AOT runner")
        template, = records(row, "jitter-template", 1)
        if template["reused"]:
            required.add("jitter-image-reuse")
        else:
            worker, = records(row, "jitter-worker", 1)
            if worker["prestarted"] != starts:
                raise RuntimeError(f"unexpected blank worker startup {worker}")
            if ((worker["orc_ns"] is not None) != starts
                    or (starts and worker["orc_ns"] < 0)
                    or not 0 <= worker["acquire_ns"] <= round(phases["jitter-image"] * 1e6)):
                raise RuntimeError(f"inconsistent worker attribution {worker}")
            required.update(("jitter-service", "jitter-image", "jitter-catalog"))
    elif "aot-reuse" not in phases:
        required.update(("aot-objects", "aot-link"))
    if required - phases.keys() or row["outside_ms"] < 0:
        raise RuntimeError(f"incomplete timing coverage {phases}")
    cache = row["cache"]
    if cache["backend"] == "gravel":
        prepare = row["fresh"] and row["sample"] and row.get("ranges")
        records(row, "cache-join", int(bool(prepare)))
        if (cache["prepared"] != (4 if prepare else 0)
                or not int(bool(cache["reads"])) <= cache["read_shards"] <= 4
                or cache["first_response_ns"] > cache["response_ns"]):
            raise RuntimeError(f"unexpected shard recovery {cache}")
        if (cache["response_ns"] + cache["decode_ns"] > cache["read_ns"]
                or (not cache["hits"] and cache["payload_bytes"])):
            raise RuntimeError(f"inconsistent cache breakdown {cache}")
    if (cache["backend"] != os.getenv("PROVERB_KV_BACKEND", "gravel") or
            cache.get("errors", 0) or cache.get("hits", 0) > cache.get("reads", 0)):
        raise RuntimeError(f"unexpected persistence path {cache}")


def check(row, workload, full):
    if not row["sample"]:
        return
    if row["fresh"]:
        cache = row["cache"]
        # The second target rechecks candidates from the first target.
        # Count those separately from the remaining cold store hits.
        n = row["functions"]
        preload_batches = 0
        if cache["backend"] == "gravel" and row["mode"] == "jitter":
            hint, = records(row, "jitter-preload", 1)
            objects, = records(row, "jitter-object", 1)
            if not (0 <= hint["requested"] <= 16 and 0 <= hint["hits"] <= objects["reused"]):
                raise RuntimeError(f"invalid native preload work {hint} {objects}")
            if n == 10000 and row.get("ranges") and not hint["requested"]:
                raise RuntimeError(f"lost native startup batch {hint}")
            preload_batches = int(hint["requested"] > 0)
        if cache["backend"] == "gravel" and not row.get("verify_incremental"):
            # Two independent processes, one checked source base per target.
            # Only the active method, test, helpers and fixed headers survive.
            for stage in records(row, "checked-components"):
                if stage["pass_threads"] != 1:
                    raise RuntimeError(f"small restored pass started extra workers {stage}")
                if (stage["omitted"] < n - 6 or stage["restored"] > 7
                        or stage["record_bytes"] > 96 * n):
                    raise RuntimeError(f"component projection grew {stage}")
            budget(row, "resident-bodies", (8, 10), "visited")
            budget(row, "typed-body", (1, 2))
            budget(row, "elaboration-ready", (8, 10), "materialized")
            budget(row, "admission-work", (5, 7), "body_jobs")
            # Both projections have the same admitted logic. Only
            # production should discharge the library integer bounds.
            if workload == "edit-method" and row.get("ranges"):
                first, second = records(row, "primitive-bound")
                if (first["reused"] or not first["recomputed"] or second["recomputed"]
                        or second["reused"] != first["recomputed"]):
                    raise RuntimeError(f"lost primitive bound reuse {first} {second}")
            # Account for eager admission rows too. A directory containing
            # just a handful of deferred rows cannot satisfy this bound.
            table, = records(row, "library-bodies", 1)
            if (not 0 <= table["decoded"] < table["rows"] or table["eager"] < 0
                    or table["eager"] + table["decoded"] > 12):
                raise RuntimeError(f"unrelated library statements decoded {table}")
            # Require a small linked closure even if an implementation
            # could reuse every one of the disconnected library roots.
            for name in ("erased-instance", "linked-instance", "verified-ir-body"):
                for work, limit in zip(records(row, name), (8, 16), strict=True):
                    if not 1 <= work["recomputed"] + work["reused"] <= limit:
                        raise RuntimeError(f"unexpected projected closure {work}")
            # Every omitted declaration here is a monomorphic free
            # function. Compare against this build's complete revision,
            # including library instances shared between the two targets.
            for base, now, projection in zip(records(full, "erased-instance"),
                                              records(row, "erased-instance"),
                                              records(row, "checked-components"), strict=True):
                saved = (base["reused"] + base["recomputed"]
                         - now["reused"] - now["recomputed"])
                # A skipped file also omits its parent mod declaration.
                if saved < projection["omitted"] - row.get("siblings", 0):
                    raise RuntimeError(f"only saved {saved} instances for {projection}")
            extra_reads = 0
            if row.get("ranges"):
                for stage in records(row, "checked-components"):
                    if (not stage["paged"] or stage["modules"] != 2
                            or stage["available_modules"] != 2 + row.get("siblings", 0)
                            or stage["module_records"] > 4 or stage["interface_lookups"] > 8):
                        raise RuntimeError(f"lost cross-module interface selection {stage}")
                for source in records(row, "snapshot-source"):
                    if (source["flattened"] or source["read_bytes"] >= source["total_bytes"] * 3 // 4
                            or source["read_bytes"] > 96 * 1024):
                        raise RuntimeError(f"read unrelated source pages {source}")
                    extra_reads += 12
            production, tests = records(row, "checked-components")
            shared = tests["shared_bytes"]
            # Only a pinned sibling can reuse an already validated leaf.
            # The physical read count must still cover all other bytes.
            if production["shared_bytes"] or not 0 <= shared <= tests["record_bytes"]:
                raise RuntimeError(f"invalid shared archive work {production} {tests}")
            if row.get("ranges"):
                if shared < 2 * 8192:
                    raise RuntimeError(f"lost sibling page reuse {tests}")
                # The initial body consults only names already in the
                # directory. The alternate body adds right and x.
                for stage in (production, tests):
                    if not 0 <= stage["name_probes"] <= 2 * (row["sample"] % 2):
                        raise RuntimeError(f"repeated full name lookup {stage}")
                if cache["pinned_bytes"] > 80 * 1024:
                    raise RuntimeError(f"excessive pinned archive reads {cache}")
            elif shared:
                raise RuntimeError(f"unexpected unpinned page reuse {tests}")
            observed = production["record_bytes"] + tests["record_bytes"] - shared
            if not observed <= cache["pinned_bytes"] <= cache["payload_bytes"]:
                raise RuntimeError(f"lost pinned archive views {observed} {cache}")
            if cache["reads"] > 48 + extra_reads or cache["read_batches"] > 2 + preload_batches:
                raise RuntimeError(f"unbounded component reads {cache}")
            return
        production, tests = records(row, "resident-bodies")
        if production["hits"] or tests["hits"] != n - 1 or tests["restart_pages"]:
            raise RuntimeError(f"unexpected sibling replay {production} {tests} {cache}")
        if cache["backend"] == "gravel":
            # A present page requires no batch prefetch. A changed row
            # alone can consult the historical store by point lookup.
            pages = (n + 2 + 127) // 128
            if (production["restart_matches"] != n - 2 or production["restart_writes"]
                    or production["restart_pages"] != pages):
                raise RuntimeError(f"unexpected restart coverage {production}")
            # Audit runs still allow no compiler batches. Charge one
            # hint lookup and only speculative keys unused by demands.
            extra = 0
            if row["mode"] == "jitter":
                extra = 1 + max(0, hint["requested"] - hint["hits"])
            if not (cache["read_batches"] == preload_batches and cache["hits"] >= pages
                    and cache["reads"] <= pages + 24 + extra):
                raise RuntimeError(f"cold replay lost page or fallback budget {cache}")
            # The many literal functions share one portable payload per
            # page, despite distinct source and signature dependencies.
            # The edited method has a unique old body. No consumer needs it.
            loaded = production["restart_loaded"]
            available = production["restart_recipes"]
            if not (0 < loaded < available <= pages + 5):
                raise RuntimeError(f"expected demand-driven payloads {production}")
            budget(row, "typed-body", (1, 2))
        return
    if workload in ("unchanged", "edit-method", "edit-body", "check-leaf"):
        budget(row, "resident-bodies", (0, 0), "restart_pages")
    if row["cache"].get("read_batches", 0) and workload == "unchanged":
        raise RuntimeError("resident replay issued speculative batches")
    n = row["functions"]
    both = (1, 1)
    zero = (0, 0)
    # Per-target upper bounds. session.py also checks each executable
    # result and exact reuse counts for the single-body workloads.
    typed, elab, core, erased, native = {
        "unchanged": (zero, zero, zero, zero, 0),
        "edit-many": ((n-2,)*2, (n-2,)*2, (n-2,)*2, (n-2,)*2, 1),
        "edit-predicates": (both, both, zero, zero, 0),
        "edit-signature": (None, (1, 2), (1, 2), (1, 2), 2),
        "edit-static": (None, both, both, zero, 0),
        "edit-generic-body": (both, both, both, (0, 2), 1),
        "edit-generic-edge": (both, both, both, both, 3),
    }.get(workload, (both, both, both, both, 1))
    # A changed call edge demands the second helper for the first time.
    # Returning to the first helper must reuse its native object.
    edge = workload in ("edit-method", "edit-body")
    if edge and row["sample"] == 1:
        native = 2
    if typed is not None:
        budget(row, "resolved-environment", zero)
        budget(row, "typed-export", typed)
        budget(row, "resident-bodies", typed, "visited")
    budget(row, "elaborated-decl", elab)
    budget(row, "checked-body", core)
    for stage in ("erased-instance", "linked-instance", "verified-ir-body"):
        budget(row, stage, erased)
    if workload in ("unchanged", "edit-method", "edit-body", "check-leaf"):
        # A retiring template must release the old snapshot before patching.
        budget(row, "published-function", (0, int(workload != "unchanged")))
    if row["mode"] == "jitter":
        if workload in ("unchanged", "edit-method", "edit-body", "check-leaf"):
            hit = int(workload == "unchanged")
            template, = records(row, "jitter-template", 1)
            if (template["reused"], template["recomputed"]) != (hit, 1-hit):
                raise RuntimeError(f"wrong template reuse {template}")
            if hit:
                budget(row, "jitter-object", (0,), "reused")
                budget(row, "jitter-plan", (0,), "reused")
        if workload in ("edit-static", "edit-method", "edit-body", "check-leaf"):
            base, = records(row, "jitter-base", 1)
            # First edit replaces a linked function. Later edits must
            # inherit all stable callers, leaving only private misses.
            if workload == "edit-static" or row["sample"] == 1:
                if base["reused"]:
                    raise RuntimeError(f"unexpected inherited bindings {base}")
            else:
                if base["reused"] < 1 or base["recomputed"]:
                    raise RuntimeError(f"lost linked base {base}")
                hits, = records(row, "jitter-object", 1)
                if hits["reused"] + hits["recomputed"] > 1 + int(edge):
                    raise RuntimeError(f"reloaded stable callers {hits}")
        for stage in ("jitter-object", "jitter-ir"):
            budget(row, stage, (native,))
    if workload in ("edit-body", "edit-method", "edit-width", "check-leaf",
                    "call-chain", "edit-caller", "unchanged"):
        budget(row, "declaration-validation", zero)
        budget(row, "finite-instantiation", zero)
        budget(row, "admission-work", core, "body_jobs")
        budget(row, "elaboration-ready", elab, "visited")
        if row["mode"] == "jitter":
            budget(row, "jitter-directory", (int(edge),))
            budget(row, "jitter-plan", (native,))
            budget(row, "jitter-qualification", (native,))
        for s in records(row, "position-work"):
            if (s["bulk_headers"] or s["packed_copy"] or
                    max(s["translated_headers"], s["translated_names"]) > 8):
                raise RuntimeError(f"unexpected position work {s}")
            # A file read again from disk must find its edit as a range does.
            if workload != "unchanged":
                work = s["source_splice"]
                if (not work or not 0 < work["copied_bytes"] <= 512 or
                        not 1 <= work["pieces"] <= 3 or work["flattened"]):
                    raise RuntimeError(f"unexpected source edit work {work}")
            if workload in ("edit-method", "edit-body", "edit-width") and s["function_regions"] != 1:
                raise RuntimeError(f"expected one shared replacement region, got {s}")


def run(compiler, workload, size, samples=2, *extra):
    cmd = [sys.executable, str(Path(__file__).with_name("session.py")), compiler,
           "--" + workload, *extra, "--functions", str(size), "--samples", str(samples),
           "--jobs", "2"]
    if sys.platform == "linux" and workload == "unchanged":
        cmd.append("--check-lazy-llvm")
    print(" ".join(cmd), flush=True)
    rows = [json.loads(line) for line in subprocess.check_output(cmd, text=True).splitlines()]
    for mode in ("aot", "jitter"):
        actual = [row["sample"] for row in rows if row["mode"] == mode]
        if actual != list(range(samples+1)):
            raise RuntimeError(f"{mode} incomplete sample sequence {actual}")
    initial = {row["mode"]: row for row in rows if not row["sample"]}
    for row in rows:
        check_timeline(row)
    if "--verify-incremental" not in extra or ("--fresh" in extra and workload == "edit-method"):
        for row in rows:
            try:
                check(row, workload, initial[row["mode"]])
            except (KeyError, RuntimeError) as error:
                raise RuntimeError(f"{workload} {row['mode']} sample {row['sample']}: {error}") from error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler")
    args = parser.parse_args()
    # argparse expands percent escapes only when rendering the help text.
    subprocess.run([sys.executable, Path(__file__).with_name("startup.py"), "--help"],
                   stdout=subprocess.DEVNULL, check=True)
    for workload in ("unchanged", "edit-many", "call-chain", "edit-caller",
                     "edit-predicates", "edit-signature", "edit-static",
                     "edit-generic-body", "edit-generic-edge"):
        run(args.compiler, workload, 32)
    for size in (100, 1024):
        run(args.compiler, "edit-method", size, 2, "--fresh")
        run(args.compiler, "edit-method", size, 2, "--fresh", "--verify-incremental")
        run(args.compiler, "edit-body", size, 2, "--fresh")
    if os.getenv("PROVERB_KV_BACKEND", "gravel") == "gravel":
        for workload in ("edit-method", "edit-body"):
            run(args.compiler, workload, 4096, 2, "--modules", "--fresh", "--ranges")
        run(args.compiler, "edit-method", 10000, 2, "--modules", "--fresh", "--ranges")
        run(args.compiler, "edit-method", 4096, 2, "--modules", "--fresh", "--ranges",
            "--siblings", "128")
    run(args.compiler, "edit-method", 1024, 2, "--modules", "--ranges")
    run(args.compiler, "edit-method", 127, 2, "--modules", "--ranges", "--verify-incremental")
    # Exercise both shared payloads and functions with distinct callee
    # identities under an independent fresh compiler comparison.
    for workload in ("edit-method", "call-chain"):
        run(args.compiler, workload, 132, 2, "--fresh", "--verify-incremental")
    run(args.compiler, "untaken", 64, 2, "24", "--callbacks")
    for workload in ("check-leaf", "edit-method", "edit-body", "edit-width"):
        run(args.compiler, workload, 127)
        flags = () if workload == "check-leaf" else ("--ranges",)
        run(args.compiler, workload, 2048, 2, *flags)
    # A distinct pass uses the slower independent compiler comparison.
    run(args.compiler, "edit-mixed", 16, 14, "--verify-incremental")
    run(args.compiler, "edit-method", 16, 2, "--verify-incremental")
    run(args.compiler, "edit-method", 127, 4, "--ranges", "--verify-incremental")


if __name__ == "__main__":
    main()
