# Proverb website

From the repository root, use Python 3.12 and a Git checkout.

```sh
python3 -m venv website/.venv
. website/.venv/bin/activate
python -m pip install -r website/requirements.txt
python website/build.py
python -m unittest discover -s website -v
```

Open `website/dist/index.html` directly, or unzip the CI artifact and open its `index.html`. Keep its directory structure intact. Search, benchmark history, fonts and illustrations load locally. Source links on GitHub require a connection and pin the build revision. Push local commits before sharing those links.

Each build replaces `website/dist/`. All resources use relative paths, including when hosted under `/proverb/`. If your browser blocks local files, run `python -m http.server 8000 --directory website/dist --bind 127.0.0.1` and open <http://127.0.0.1:8000/>.

## Publishing

[Website](../.github/workflows/website.yml) builds when a pull request to `main` is ready for review, on subsequent pushes to it, on pushes to `main`, and on manual dispatch. Use manual dispatch to preview a draft. The workflow tests the generated pages and retains a `proverb-website` artifact for 14 days. The build needs only read access.

The [public site](https://nikhilgarg.net/proverb/) initially uses the root of the [gh-pages branch](https://github.com/nikhilgarg28/proverb/tree/gh-pages). To browse the published snapshot locally, [download the HTML](https://github.com/nikhilgarg28/proverb/archive/refs/heads/gh-pages.zip), extract the archive and open `index.html`.

To switch from a branch snapshot to continuous deployment from `main`, select **Settings → Pages → Source → GitHub Actions**, then set the **Actions repository variable** `PUBLISH_WEBSITE` to `true`. Run Website manually on `main` to publish immediately or wait for the next push. Pull request builds cannot deploy. Turning off the variable stops future deployments and leaves an existing site online.

## Inputs

- `spec/[0-9]*.md` supplies chapters, sections and rule identifiers. Headings and rules are numbered in source order. Duplicate chapter numbers receive letter suffixes. `content/titles.json` supplies optional display labels. Rule links use the chapter filename and named ID. The reader links to source lines and to related RFCs and issues.
- Examples come from fenced blocks, explicitly cited `litmus/` and `litmus-packages/` cases, and the Tour. The reader links core fixtures as JSON. A case describes the design expectation. The static build does not run the compiler. The separate Linux C job in [compiler CI](../.github/workflows/ci.yml) checks the Tour’s identity example, verifies the maximum program returns 42 and runs its tests. The homepage and Playground evaluate a fixed pair of integer predicates in JavaScript.
- `design/TRUST.md`, `diagnostics/`, `issues/`, `design/rfcs/` and the CLI guide supply their own pages. Reference includes standard library, package, Jitter, IR and backend guides from the respective READMEs. The Roadmap lists file-backed issues. Add an essay under `website/content/` with a level-one heading. Each Markdown file there and each design study is public in the generated site.
- `perf/log.jsonl` supplies recorded stages with numeric `check_ms`. A local build reads `perf/runtime/log.jsonl`. In the upstream workflow, a separate checkout reads the latest published `runtime-results` log. Its revision is independent of the website commit. A benchmark still running during generation appears on the next build. Use manual dispatch to refresh it sooner.

To reproduce a build with published history, run these commands from the repository root.

```sh
git fetch origin runtime-results
history=$(git rev-parse FETCH_HEAD)
git show "$history:log.jsonl" > website/.venv/runtime.jsonl
python website/build.py --runtime website/.venv/runtime.jsonl --history-revision "$history"
```

The templates, CSS, JavaScript and measuring tape artwork are under `templates/` and `assets/`. Haskoy, IBM Plex Mono and Newsreader are served locally with the SIL Open Font Licenses in `assets/fonts/`.
