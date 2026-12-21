#!/usr/bin/env python3
"""Render filtered, explicitly separated performance series as standalone HTML."""
import argparse
from collections import defaultdict
import html
import json
from pathlib import Path
import history


def series_key(run, job):
    # Compiler revision is deliberately not part of the key: it is the x axis.
    # C/Rust toolchain changes split series so reference updates cannot look like
    # Proverb improvements. Changing a workload or harness also starts a new line.
    return history.digest({
        "runner": run["machine"]["runner_id"], "machine": run["machine"]["configuration_fingerprint"],
        "name": job["name"], "source": job.get("source_sha256"), "workload": job["workload_sha256"],
        "harness": run["harness_sha256"], "targets": run["targets"],
        "c": run["cc"], "rust": run["rustc"], "llvm": run.get("proverb_llvm"),
        "baseline": (job["relative_to_c"] or {}).get("baseline_source_sha256"),
        "measurement": run["measurement"], "build_config": job.get("build_config"),
    })


def render(records, metric):
    groups = defaultdict(list)
    for run in sorted(records, key=lambda r: (r["timestamp_utc"], r["run_id"])):
        for job in run["results"]:
            value = {"time": job["median_ns"], "ratio": (job["relative_to_c"] or {}).get("median"),
                     "compile": job.get("compile_seconds")}.get(metric)
            if value is not None:
                groups[series_key(run, job)].append((run, job, value))
    esc = lambda value: html.escape(str(value), quote=True)
    unit = {"time": "ns/call", "ratio": "× C (C = 1)", "compile": "seconds to compile"}[metric]
    parts = ['<!doctype html><meta charset="utf-8"><title>Proverb runtime history</title>',
             '<style>body{font:16px system-ui;max-width:1100px;margin:2em auto;padding:1em}table{border-collapse:collapse;width:100%}td,th{padding:.4em;text-align:left;border-bottom:1px solid #ddd}svg{width:100%;max-height:150px}small{overflow-wrap:anywhere}</style>',
             '<h1>Proverb benchmark history</h1>',
             f'<p>{esc(unit)}; lower is better. Each chart is a separate source, workload, machine configuration and reference toolchain. Points are equally spaced observations, not elapsed dates. No cross-machine trend lines.</p>']
    for key, entries in sorted(groups.items(), key=lambda kv: (kv[1][0][1]["name"], kv[0])):
        first, job, _ = entries[0]
        machine = first["machine"]
        parts.append(f'<h2>{esc(job["name"])}</h2><p>Runner: {esc(machine["runner_id"])}; {esc(job["comparison"])}</p><small>Machine: {esc(machine["configuration_fingerprint"])}; series: {key}</small>')
        high = max(v for _, _, v in entries) or 1
        points = [(20 + i * 760 / max(1, len(entries)-1), 130 - value / high * 110) for i, (_, _, value) in enumerate(entries)]
        parts.append('<svg viewBox="0 0 800 150" role="img" aria-label="Measurements within this series"><line x1="20" y1="130" x2="780" y2="130" stroke="gray"/>')
        parts.append('<polyline fill="none" stroke="#266ac3" points="' + ' '.join(f'{x:.2f},{y:.2f}' for x,y in points) + '"/>')
        for (x,y), (run, _, value) in zip(points, entries):
            parts.append(f'<circle cx="{x}" cy="{y}" r="4" fill="#266ac3"><title>{esc(run["timestamp_utc"])}: {value:.4g} {esc(unit)}</title></circle>')
        parts.append('</svg><table><tr><th>Date / run</th><th>Compiler commit</th><th>Value</th><th>IQR</th></tr>')
        for run, item, value in entries:
            spread = item if metric == "time" else item["relative_to_c"] if metric == "ratio" else None
            low_key, high_key = ("q1_ns", "q3_ns") if metric == "time" else ("q1", "q3")
            iqr = f'{spread[low_key]:.4g}–{spread[high_key]:.4g}' if spread else 'single build'
            parts.append(f'<tr><td>{esc(run["timestamp_utc"])}<br><small>{esc(run["run_id"])}</small></td><td>{esc(run["proverb_revision"][:12])}</td><td>{value:.5g}</td><td>{iqr}</td></tr>')
        parts.append('</table>')
        parts.append('<details><summary>Machine metadata</summary><pre>' + esc(json.dumps(machine, indent=2)) + '</pre></details>')
    if not groups:
        parts.append('<p>No matching observations.</p>')
    return '\n'.join(parts) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=Path, default=Path(__file__).with_name('log.jsonl'))
    parser.add_argument('--runner-id')
    parser.add_argument('--machine', help='exact configuration fingerprint')
    parser.add_argument('--program', help='workload ID')
    parser.add_argument('--metric', choices=['time', 'ratio', 'compile'], default='time')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    records = []
    for line in args.log.read_text().splitlines():
        record = json.loads(line)
        if args.runner_id and record['machine']['runner_id'] != args.runner_id:
            continue
        if args.machine and record['machine']['configuration_fingerprint'] != args.machine:
            continue
        if args.program:
            record['results'] = [j for j in record['results'] if j['algorithm'] == args.program]
        records.append(record)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(render(records, args.metric))
    print(args.output)


if __name__ == '__main__':
    main()
