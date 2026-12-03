"""Machine provenance, optional process counters, and append-only runtime history."""
import copy
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def read(path):
    try:
        return Path(path).read_text().strip()
    except OSError:
        return None


def probe(args):
    try:
        out = subprocess.run(args, capture_output=True, text=True, timeout=10,
                             env={**os.environ, "LC_ALL": "C"})
        return out.stdout.strip() if out.returncode == 0 else None
    except (OSError, subprocess.TimeoutExpired):
        return None


def number(value):
    try:
        return float(value)
    except (TypeError, ValueError):
        return None


def cpu_quota(root=Path("/sys/fs/cgroup"), membership=None):
    """Minimum visible cgroup-v2 ancestor quota; hidden host limits are unknowable."""
    membership = read("/proc/self/cgroup") if membership is None else membership
    entry = next((line[3:] for line in (membership or "").splitlines() if line.startswith("0::")), None)
    if entry is None:
        return {"version": None, "visible_limits": None, "effective_cores": None}
    leaf = root / entry.lstrip("/")
    if not leaf.exists():
        leaf = root  # cgroup namespace/mount already rooted at the container
    limits = []
    for directory in [leaf, *leaf.parents]:
        if directory != root and root not in directory.parents:
            break
        raw = read(directory / "cpu.max")
        if raw:
            parts = raw.split()
            if len(parts) == 2:
                quota, period = parts
                cores = None if quota == "max" else float(quota) / float(period)
                limits.append({"path": str(directory.relative_to(root)), "cpu_max": raw, "cores": cores})
    finite = [item["cores"] for item in limits if item["cores"] is not None]
    return {"version": 2, "visible_limits": limits, "effective_cores": min(finite) if finite else None}


def fingerprint(machine):
    config = copy.deepcopy(machine)
    for key in ("runner_id", "configuration_fingerprint", "observed"):
        config.pop(key, None)
    quota = config.get("execution", {}).get("cgroup_cpu_quota", {})
    if quota.get("visible_limits") is not None:
        # Job-specific cgroup directory names are identity, not configuration.
        quota["visible_limits"] = sorted({item["cpu_max"] for item in quota["visible_limits"]})
    return digest(config)


def machine_metadata(runner_id, cpu):
    raw = probe(["lscpu", "--json"])
    info = {r["field"].rstrip(":"): r["data"] for r in json.loads(raw)["lscpu"]} if raw else {}
    cpuinfo = read("/proc/cpuinfo") or ""
    blocks = [dict(line.split(":", 1) for line in block.splitlines() if ":" in line)
              for block in cpuinfo.split("\n\n") if block.strip()]
    blocks = [{k.strip(): v.strip() for k, v in b.items()} for b in blocks]
    selected = next((b for b in blocks if b.get("processor") == str(cpu)), {})
    topology = {(b["physical id"], b["core id"]) for b in blocks if "physical id" in b and "core id" in b}
    sockets = {b["physical id"] for b in blocks if "physical id" in b}
    freq = Path(f"/sys/devices/system/cpu/cpu{cpu}/cpufreq")
    def mhz(name):
        n = number(read(freq / name))
        return n / 1000 if n is not None else None
    boost = read("/sys/devices/system/cpu/cpufreq/boost")
    no_turbo = read("/sys/devices/system/cpu/intel_pstate/no_turbo")
    caches = []
    for entry in sorted(Path(f"/sys/devices/system/cpu/cpu{cpu}/cache").glob("index*")):
        caches.append({k: read(entry / k) for k in ("level", "type", "size", "shared_cpu_list", "coherency_line_size")})
    try:
        os_release = platform.freedesktop_os_release()
    except OSError:
        os_release = {}
    mem = re.search(r"^MemTotal:\s+(\d+) kB", read("/proc/meminfo") or "", re.M)
    machine = {
        "runner_id": runner_id,
        "os": {"system": platform.system(), "distribution": os_release.get("ID"),
               "version": os_release.get("VERSION_ID"), "kernel": platform.release()},
        "cpu": {"architecture": platform.machine(), "vendor": selected.get("vendor_id") or info.get("Vendor ID"),
                "model": selected.get("model name") or info.get("Model name"),
                "isa_features": sorted((selected.get("flags") or selected.get("Features") or info.get("Flags", "")).split()) or None,
                "sockets": len(sockets) or number(info.get("Socket(s)")),
                "physical_cores": len(topology) or None, "logical_cpus": os.cpu_count(),
                "selected_cpu_caches": caches or None,
                "base_mhz": mhz("base_frequency"), "max_mhz": mhz("cpuinfo_max_freq") or number(info.get("CPU max MHz")),
                "min_mhz": mhz("cpuinfo_min_freq") or number(info.get("CPU min MHz")),
                "governor": read(freq / "scaling_governor"),
                "configured_min_mhz": mhz("scaling_min_freq"), "configured_max_mhz": mhz("scaling_max_freq"),
                "boost_enabled": boost == "1" if boost in ("0", "1") else no_turbo == "0" if no_turbo in ("0", "1") else None},
        "memory_bytes": int(mem[1]) * 1024 if mem else None,
        "virtualization": {"vm": probe(["systemd-detect-virt", "--vm"]),
                           "container": probe(["systemd-detect-virt", "--container"])},
        "execution": {"allowed_cpus": sorted(os.sched_getaffinity(0)), "pinned_cpu": cpu,
                      "cgroup_cpu_quota": cpu_quota()},
        "observed": {"cpu_mhz_at_start": number(selected.get("cpu MHz")),
                     "scaling_mhz_at_start": mhz("scaling_cur_freq")},
    }
    machine["configuration_fingerprint"] = fingerprint(machine)
    return machine


def parse_perf(text):
    values = {"cycles": None, "instructions": None}
    running = {key: None for key in values}
    for line in text.splitlines():
        fields = line.split(";")
        if len(fields) < 3:
            continue
        event = fields[2].strip().split(":")[0]
        if event in values:
            values[event] = number(fields[0].strip())
            running[event] = number(fields[4].strip()) if len(fields) > 4 else None
    return values, running


def counters(tool, argv, destination):
    """Separate whole-process profiles, including warmup, harness and startup."""
    record = {"tool": tool, "scope": "whole-process-including-validation-and-harness",
              "status": "unavailable", "values": ({"cycles": None, "instructions": None} if tool == "perf"
                                                      else {"simulated_instructions": None})}
    if not shutil.which(tool):
        return {**record, "reason": f"{tool} executable not found"}
    record["version"] = probe([tool, "--version"])
    if tool == "perf":
        cmd = [tool, "stat", "--no-big-num", "-x", ";", "-e", "cycles,instructions", "-o", str(destination), "--", *argv]
    else:
        cmd = [tool, "--tool=cachegrind", "--cache-sim=no", "--branch-sim=no",
               f"--cachegrind-out-file={destination}", *argv]
        record["values"] = {"simulated_instructions": None}
    record["command"] = cmd
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=120,
                             env={**os.environ, "LC_ALL": "C"})
    except (OSError, subprocess.TimeoutExpired) as error:
        return {**record, "reason": str(error)}
    record["exit_code"] = out.returncode
    record["diagnostic"] = out.stderr[-4000:]
    raw = read(destination) or ""
    if tool == "perf":
        record["values"], record["event_running_percent"] = parse_perf(raw)
        record["diagnostic"] += raw[-4000:]
    else:
        events = re.search(r"^events: (.+)$", raw, re.M)
        summary = re.search(r"^summary: (.+)$", raw, re.M)
        if events and summary:
            values = dict(zip(events[1].split(), summary[1].split()))
            record["values"]["simulated_instructions"] = int(values["Ir"]) if "Ir" in values else None
    if out.returncode == 0 and any(v is not None for v in record["values"].values()):
        # The executable must still produce the harness's validated checksum result.
        record["validation"] = json.loads(out.stdout)
        record["status"] = "ok" if all(v is not None for v in record["values"].values()) else "partial"
    else:
        record["values"] = {k: None for k in record["values"]}
    return record


def add_ratios(jobs):
    baselines = {(j["algorithm"], j["variant"]): j for j in jobs if j["config"] == "c"}
    for job in jobs:
        base = baselines.get((job["algorithm"], job["variant"]))
        if base is None:
            job["relative_to_c"] = None
            continue
        by_round = {s["round"]: s["seconds"] / s["calls"] for s in base["samples"]}
        ratios = [(s["seconds"] / s["calls"]) / by_round[s["round"]] for s in job["samples"]]
        quartiles = statistics.quantiles(ratios, n=4, method="inclusive")
        job["relative_to_c"] = {"baseline": base["name"], "baseline_source_sha256": base.get("source_sha256"),
                                "median": statistics.median(ratios), "q1": quartiles[0], "q3": quartiles[2],
                                "round_ratios": ratios, "comparison": job["comparison"]}


def append_record(path, record):
    """Append under a local lock. Never rewrite history or silently repair corruption."""
    encoded = json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a+", encoding="utf-8") as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        stream.seek(0)
        existing = stream.read()
        if existing and not existing.endswith("\n"):
            raise ValueError("history has an incomplete final record")
        for line in existing.splitlines():
            if json.loads(line)["run_id"] == record["run_id"]:
                raise ValueError("duplicate run_id")
        stream.write(encoded)
        stream.flush()
        os.fsync(stream.fileno())


def compact_record(metadata, artifact):
    result = copy.deepcopy(metadata)
    result["artifact"] = {"path": str(artifact), "sha256": hashlib.sha256(artifact.read_bytes()).hexdigest()}
    result.pop("sources")
    result.pop("commands")
    for job in result["results"]:
        job.pop("samples")
        if job["relative_to_c"]:
            job["relative_to_c"].pop("round_ratios")
        for counter in job.get("counters", []):
            counter.pop("command", None)
    return result
