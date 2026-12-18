"""Generate a relocatable site from the checked-out Proverb revision."""

import argparse
import json
import posixpath
import re
import shutil
import subprocess
from pathlib import Path
from urllib.parse import quote, urlsplit

import mistune
from jinja2 import Environment, FileSystemLoader, StrictUndefined
from markupsafe import Markup
from model import ROOT, SITE, chapters, document, examples, files, measurements, read

REPO = "https://github.com/nikhilgarg28/proverb"
MAX = "compiler/crates/elab/tests/generic-max-u32.prvb"
RUNTIME = "perf/runtime/log.jsonl"
NAV = ["Tour", "Reference", "Trust", "Performance", "Essays", "Roadmap"]


def portable_link(url):
    """Use actual files for local links so directory indexes need no server."""
    path, anchor, fragment = url.partition("#")
    if path.endswith("/") and not urlsplit(path).scheme and not path.startswith("/"):
        return path + "index.html" + anchor + fragment
    return url


def write_data(out, key, value):
    # Local documents cannot fetch adjacent JSON in a default browser profile.
    # Only generated JSON literals go into these external, same-site scripts.
    script = (
        "window."
        + key
        + " = "
        + json.dumps(value, separators=(",", ":"), allow_nan=False)
        + ";\n"
    )
    (out / "assets" / (key + ".js")).write_text(script, encoding="utf-8")


class Renderer(mistune.HTMLRenderer):
    """Keep links in the reader where possible. Otherwise cite the source revision."""

    def __init__(self, routes, blob, env):
        super().__init__(escape=True)
        self.routes, self.blob, self.env = routes, blob, env

    def link(self, text, url, title=None):
        if text in self.env.globals["rules"]:
            return super().link(
                text,
                self.env.globals["root"] + self.env.globals["rules"][text]["url"],
                title,
            )
        parts = urlsplit(url)
        if parts.scheme or parts.netloc:
            return (
                super().link(text, url, title)
                if parts.scheme in ("https", "http", "mailto")
                else text
            )
        path = (
            posixpath.normpath(
                posixpath.join(posixpath.dirname(self.source), parts.path)
            )
            if parts.path
            else self.source
        )
        if path in self.routes and not parts.fragment:
            url = self.env.globals["root"] + self.routes[path]
        else:
            url = (
                self.blob
                + quote(path)
                + ("#" + parts.fragment if parts.fragment else "")
            )
        return super().link(text, url, title)

    def image(self, text, url, title=None):
        return self.link(text or "Image", url, title)

    def block_code(self, code, info=None):
        return self.env.get_template("macros.html").module.code(
            code.rstrip(), info or "Example"
        )


def build(out, rev, runtime=RUNTIME, history_rev=None):
    env = Environment(
        loader=FileSystemLoader(SITE / "templates"),
        autoescape=True,
        undefined=StrictUndefined,
    )
    blob = f"{REPO}/blob/{rev}/"
    rfcs = [
        document(p)
        for p in files("design/rfcs/[0-9]*.md")
        if not p.endswith("0000-template.md")
    ]
    issues = [document(p) for p in files("issues/*.md") if not p.endswith("/README.md")]
    chapters_list, rules = chapters(rfcs, issues, examples())
    if not rules or not issues:
        raise ValueError("Missing specification or issue data")
    routes = {ch["path"]: ch["url"] for ch in chapters_list}
    routes.update(
        {
            "website/templates/play.html": "playground/",
            "website/templates/tour.html": "tour/",
        }
    )
    pages = {}
    search = []

    def add(url, title, tab, template="article", **data):
        if url in pages:
            raise ValueError(f"Duplicate page {url}")
        pages[url] = dict(title=title, tab=tab, template=template, **data)
        search.append([title, tab, portable_link(url or "./")])

    def article(path, url, tab):
        doc = document(path)
        routes[path] = url
        add(url, doc["title"], tab, doc=doc)
        return doc

    add("", "A systems language with proofs", "Home", "home")
    add("tour/", "A promise in the signature", "Tour", "tour")
    add("playground/", "Test a contract", "Playground", "play")
    article("design/TRUST.md", "trust/", "Trust")
    guides = [
        article(path, url, "Reference")
        for path, url in [
            ("compiler/crates/driver/README.md", "install/cli/"),
            ("std/README.md", "reference/std/"),
            ("jitter/README.md", "reference/jitter/"),
            ("compiler/crates/package/README.md", "reference/packages/"),
            ("compiler/crates/erase/README.md", "reference/erasure/"),
            ("compiler/crates/codegen/README.md", "reference/codegen/"),
            ("compiler/crates/backend_c/README.md", "reference/c/"),
            ("compiler/crates/backend_cranelift/README.md", "reference/cranelift/"),
            ("compiler/crates/backend_llvm/README.md", "reference/llvm/"),
        ]
    ]
    add("install/", "Install Proverb", "Reference", "install")
    diagnostics = [
        article(path, f"diagnostics/{Path(path).stem}/", "Reference")
        for path in files("diagnostics/[PW][0-9]*.md")
    ]
    add(
        "reference/",
        "Reference",
        "Reference",
        "reference",
        diagnostics=diagnostics,
        guides=guides,
    )
    for doc in issues + rfcs:
        url = ("issues/" if doc in issues else "rfcs/") + doc["slug"] + "/"
        routes[doc["path"]] = url
        add(url, doc["title"], "Roadmap", doc=doc)
    add("roadmap/", "Roadmap", "Roadmap", "roadmap", issues=issues, rfcs=rfcs)
    essays = [
        article(p, f"essays/{Path(p).stem}/", "Essays")
        for p in files("website/content/*.md")
    ]
    studies = [
        article(p, f"essays/{Path(p).stem}/", "Essays")
        for p in files("design/*.md")
        if Path(p).name not in {"README.md", "TRUST.md"}
    ]
    add("essays/", "Essays", "Essays", "essays", essays=essays, studies=studies)
    for ch in chapters_list:
        add(ch["url"], ch["title"], "Reference", "spec", chapter=ch)
    for r in rules.values():
        search.append([r["num"] + "  " + r["title"], r["id"], portable_link(r["url"])])

    runs, compile_runs = measurements(runtime)
    history_url = (
        f"{REPO}/blob/{history_rev}/log.jsonl" if history_rev else blob + RUNTIME
    )
    add(
        "performance/",
        "Performance",
        "Performance",
        "performance",
        runs=runs,
        compile_runs=compile_runs,
        history_url=history_url,
    )
    renderer = Renderer(routes, blob, env)
    parser = mistune.create_markdown(
        renderer=renderer, plugins=["table", "strikethrough"]
    )

    def md(text, path):
        renderer.source = path
        return Markup(parser(text))

    def rule(key):
        return rules[key]["url"]

    env.globals.update(
        repo=REPO,
        rev=rev,
        blob=blob,
        nav=NAV,
        chapters=chapters_list,
        rules=rules,
        routes=routes,
        md=md,
        read=read,
        maximum=MAX,
        rule=rule,
    )
    shutil.copytree(SITE / "assets", out / "assets", dirs_exist_ok=True)
    first = ["Home", *NAV, "Playground", "Install"]
    rank = {
        portable_link("./" if key == "Home" else key.lower() + "/"): i
        for i, key in enumerate(first)
    }
    search.sort(key=lambda row: rank.get(row[2], len(first)))
    write_data(out, "proverbSearch", search)
    write_data(out, "proverbHistory", {"runtime": runs, "compile": compile_runs})
    for url, page in pages.items():
        root = "../" * url.count("/") or "./"
        env.globals["root"] = root
        target = out / url / "index.html"
        target.parent.mkdir(exist_ok=True, parents=True)
        html = env.get_template(page["template"] + ".html").render(**page)
        html = re.sub(
            r'(<a\b[^>]*?\bhref=")([^"]*)"',
            lambda m: m[1] + portable_link(m[2]) + '"',
            html,
        )
        target.write_text(html, encoding="utf-8")
    (out / ".nojekyll").touch()
    print(
        f"{len(pages)} pages, {len(chapters_list)} chapters, {len(rules)} rules, {len(issues)} issues, "
        f"{len(runs)} runtime runs, {len(compile_runs)} compile runs with check_ms"
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--runtime", type=Path, help="log.jsonl from runtime-results")
    cli.add_argument("--history-revision", help="Commit containing --runtime")
    args = cli.parse_args()
    if bool(args.runtime) != bool(args.history_revision) or (
        args.history_revision
        and not re.fullmatch("[a-f0-9]{40}", args.history_revision)
    ):
        cli.error("Supply both --runtime and its full --history-revision SHA")
    rev = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()
    output = SITE / "dist"
    if output.exists():
        shutil.rmtree(output)
    build(
        output,
        rev,
        args.runtime.resolve() if args.runtime else RUNTIME,
        args.history_revision,
    )
