"""Run after build.py. Check the actual generated tree, including subpath hosting."""

import json
import posixpath
import re
import unittest
from html.parser import HTMLParser
from unittest.mock import patch
from urllib.parse import urlsplit

from model import SITE, chapters, files, read, sections

OUT = SITE / "dist"


def index(name):
    data = (OUT / "assets" / f"{name}.js").read_text(encoding="utf-8")
    return json.loads(data.removeprefix(f"window.{name} = ").removesuffix(";\n"))


class Page(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.ids = set()
        self.rules = set()
        self.links = set()
        self.feed(html)

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            key = values["id"]
            if key in self.ids:
                raise ValueError(f"Duplicate HTML id {key}")
            self.ids.add(key)
            if values.get("class") == "passage":
                self.rules.add(key)
        for attr in ("href", "src"):
            if attr in values:
                self.links.add(values[attr])


class Website(unittest.TestCase):
    def test_links(self):
        pages = {
            p.parent.relative_to(OUT).as_posix(): Page(p.read_text())
            for p in OUT.rglob("index.html")
        }
        self.assertIn(".", pages)
        for item in [
            "reference",
            "tour",
            "trust",
            "performance",
            "essays",
            "roadmap",
            "playground",
            "reference/jitter",
            "reference/std",
            "diagnostics/W0001",
        ]:
            self.assertIn(item, pages)
        for _, _, url in index("proverbSearch"):
            pages["."].links.add(url)
        for folder, page in pages.items():
            for url in page.links:
                parts = urlsplit(url)
                if parts.scheme:
                    self.assertIn(parts.scheme, ("https", "http", "mailto"))
                    continue
                self.assertFalse(url.startswith("/"), url)
                self.assertFalse(parts.path.endswith("/"), (folder, url))
                dest = posixpath.normpath(posixpath.join(folder, parts.path))
                self.assertFalse(dest.startswith(".."))
                if posixpath.basename(dest) == "index.html":
                    dest = posixpath.dirname(dest) or "."
                    self.assertIn(dest, pages, (folder, url))
                if dest not in pages:
                    self.assertTrue((OUT / dest).is_file(), (folder, url))
                elif parts.fragment:
                    self.assertIn(parts.fragment, pages[dest].ids, (folder, url))
        expected = {
            k
            for p in files("spec/[0-9]*.md")
            for k in re.findall(r"^r\[(.+?)\]\s*$", read(p), re.MULTILINE)
        }
        self.assertTrue(expected)
        self.assertEqual(set.union(*(p.rules for p in pages.values())), expected)

    def test_local_navigation(self):
        for title, section, url in index("proverbSearch"):
            path = urlsplit(url).path
            self.assertTrue(path.endswith("index.html"), (title, url))
        mobile = {url for _, _, url in index("proverbSearch")[:9]}
        self.assertIn("performance/index.html", mobile)
        self.assertIn("roadmap/index.html", mobile)
        self.assertIn("reference/index.html", mobile)
        self.assertIn("./index.html", mobile)
        self.assertIn(
            'src="../assets/proverbHistory.js"',
            (OUT / "performance/index.html").read_text(),
        )
        self.assertNotIn("fetch(", (OUT / "assets/site.js").read_text())

    def test_rule_in_fence(self):
        text = "# Test\n## One\n```\nr[fake.id]\n## fake\n```\nr[real.id]\nA rule."
        self.assertEqual(
            [(r, n) for _, r, n, _ in sections(text) if r], [("real.id", 7)]
        )

    def test_duplicate_fails(self):
        with (
            patch("model.files", return_value=["spec/01-test.md"]),
            patch("model.read", return_value="# Test\nr[x]\nOne\nr[x]\nTwo"),
            self.assertRaisesRegex(ValueError, "Duplicate rule"),
        ):
            chapters([], [], {})

    def test_history(self):
        history = index("proverbHistory")
        self.assertTrue(history["runtime"][0]["rows"])
        self.assertTrue(history["compile"][0]["rows"])
        self.assertTrue(
            all(
                value >= 0
                for run in history["runtime"]
                for values in run["rows"].values()
                for value in values.values()
            )
        )
