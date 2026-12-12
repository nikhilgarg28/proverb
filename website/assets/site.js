"use strict";
const find = (selector, node = document) => node.querySelector(selector);
const all = (selector, node = document) =>
  Array.from(node.querySelectorAll(selector));
const root = document.body.dataset.root;
const esc = (s) =>
  s.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");

function syntax(s) {
  return esc(s).replace(
    /\/\/[^\n]*|"(?:\\.|[^"\\])*"|\b[A-Za-z_]\w*\b|\b\d+\b|-&gt;|&amp;&amp;|&amp;|&lt;=?|&gt;=?|={2,3}|\|\||@/g,
    (v, i, str) => {
      let c = v.startsWith("//")
        ? "note"
        : v.startsWith('"')
          ? "str"
          : /^(fn|let|if|else|needs|gives|use|mut|return|struct|match|enum|trait|impl|move|pub|for|as|where|self|proof|prove|type|const|assert|while|in|break|loop|mod|unsafe)$/.test(
                v,
              )
            ? "kw"
            : /^(usize|isize|[ui](8|16|32|64|128)|bool|str|f32|f64|[A-Z]\w*)$/.test(
                  v,
                )
              ? "ty"
              : /^\d/.test(v) || /^(true|false)$/.test(v)
                ? "lit"
                : /^[&=@|\-]/.test(v)
                  ? "op"
                  : str[i + v.length] === "("
                    ? "fn"
                    : "";
      return c ? `<span class="${c}">${v}</span>` : v;
    },
  );
}
function listing(s) {
  return s
    .split("\n")
    .map(
      (line, i) =>
        `<span class="lineno" aria-hidden="true" data-row="${i + 1}"></span>${syntax(line)}`,
    )
    .join("\n");
}

async function copy(text) {
  try {
    await navigator.clipboard.writeText(text);
    find("#toast").textContent = "Copied";
    setTimeout(() => (find("#toast").textContent = ""), 1600);
  } catch {
    window.prompt("Copy this text", text);
  }
}
function codeTools() {
  function color(light) {
    document.body.classList.toggle("mist", light);
    all(".codeink").forEach((b) =>
      b.setAttribute("aria-pressed", String(light)),
    );
  }
  try {
    color(localStorage.getItem("light-code") === "true");
  } catch {}
  all("pre").forEach((block) => (block.innerHTML = listing(block.textContent)));
  document.addEventListener("click", (e) => {
    if (e.target.closest(".codeink")) {
      const light = !document.body.classList.contains("mist");
      color(light);
      try {
        localStorage.setItem("light-code", light);
      } catch {}
    }
    if (e.target.closest(".grab"))
      copy(find("pre", e.target.closest(".ex,.example")).textContent);
  });
}
async function data(name) {
  const response = await fetch(root + "assets/" + name + ".json");
  if (!response.ok) throw Error(response.status);
  return response.json();
}
function search() {
  const dlg = find("#search"),
    input = find("input", dlg),
    results = find("nav", dlg);
  let index = null;
  function paint() {
    const q = input.value.trim().toLowerCase();
    results.replaceChildren();
    const list = index
      .filter((row) => row.join(" ").toLowerCase().includes(q))
      .slice(0, 45);
    for (let [name, group, url] of list) {
      const a = document.createElement("a");
      a.textContent = name;
      const tag = document.createElement("small");
      tag.textContent = group;
      a.append(tag);
      a.href = root + url;
      results.append(a);
    }
    if (!list.length) results.textContent = "No results.";
  }
  async function show() {
    dlg.showModal();
    input.value = "";
    input.focus();
    results.textContent = "Loading…";
    try {
      index ??= await data("search");
      paint();
    } catch {
      results.textContent = "Search index unavailable.";
    }
  }
  input.oninput = () => {
    if (index) paint();
  };
  input.onkeydown = (e) => {
    if (e.key === "Enter") find("a", results)?.click();
  };
  dlg.onclick = (e) => {
    if (e.target.closest("button,a")) dlg.close();
  };
  find(".find").onclick = find(".hamb").onclick = show;
  document.addEventListener("keydown", (e) => {
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "k") {
      e.preventDefault();
      show();
    }
  });
}
function contract() {
  const demo = find("#example"),
    inputs = all("input", demo),
    change = find("#change"),
    result = find(".result", demo);
  const reason = find("#reason"),
    initial = reason.textContent;
  let strong = false,
    candidate = 6;
  function update() {
    const [a, b, r] = inputs.length
      ? inputs.map((i) => i.valueAsNumber)
      : [2, 5, candidate];
    const valid = inputs.every((i) => i.validity.valid);
    const bounds = r >= a && r >= b,
      member = r === a || r === b;
    const allowed = bounds && (!strong || member);
    result.className = "result " + (allowed ? "ok" : "no");
    result.textContent = valid ? (allowed ? "✓　Allowed" : "×　Rejected") : "—";
    reason.textContent = !valid
      ? "Use whole numbers from 0 to 4294967295."
      : !bounds
        ? `${r} is smaller than ${Math.max(a, b)}. The first condition requires an upper bound.`
        : member
          ? `${r} is an upper bound and one of the inputs. It satisfies either contract.`
          : strong
            ? `${r} is an upper bound, but it isn’t an input. Only ${Math.max(a, b)} meets both conditions.`
            : initial ||
              `${r} is at least as large as both inputs. This contract permits every result from ${Math.max(a, b)} to 4294967295.`;
  }
  for (const b of all("[data-val]", demo))
    b.onclick = () => {
      candidate = Number(b.dataset.val);
      all("[data-val]", demo).forEach((x) =>
        x.setAttribute("aria-pressed", String(x === b)),
      );
      update();
    };
  demo.oninput = update;
  const block = find("pre", demo),
    signature = block.textContent;
  change.onclick = () => {
    strong = !strong;
    change.firstChild.textContent = strong
      ? "Restore the contract"
      : "Strengthen the contract";
    block.innerHTML = listing(
      strong
        ? signature.slice(0, -2) + "\n         && (r === a || r === b)))"
        : signature,
    );
    update();
  };
  update();
}

function reader() {
  const tree = find("#tree"),
    q = find("#rulesearch"),
    book = find("#reader"),
    reset = find("#treeReset");
  const links = all("a[data-id]", tree),
    items = all(".passage");
  const byId = new Map(links.map((a) => [a.dataset.id, a]));
  const branches = all("details", tree);
  let current = null,
    previous = null;
  function drawer(open) {
    book.classList.toggle("menuOpen", open);
    document.body.classList.toggle("drawer", open);
    find("#showindex").setAttribute("aria-expanded", String(open));
    for (const node of all("header,footer,.bookmain,.annotation"))
      node.inert = open;
    if (open) {
      reveal();
      find("#closeindex").focus();
    } else find("#showindex").focus({ preventScroll: true });
  }
  function reveal() {
    if (!current || previous) return;
    const a = byId.get(current.id);
    for (let el = a.parentNode; el !== tree; el = el.parentNode)
      if (el.matches("details")) el.open = true;
    const y = a.getBoundingClientRect().top - tree.getBoundingClientRect().top;
    if (y < 0 || y + 30 > tree.clientHeight)
      tree.scrollTop += y - tree.clientHeight * 0.43;
  }
  function select(el) {
    if (!el || current === el) return;
    current = el;
    find(".passage.here")?.classList.remove("here");
    el.classList.add("here");
    find("[aria-current]", tree)?.removeAttribute("aria-current");
    byId.get(el.id).setAttribute("aria-current", "location");
    find(".refnum").textContent = "Rule " + el.dataset.number;
    find(".identifier").textContent = el.id;
    find("#related").replaceChildren(
      ...Array.from(find(".meta", el).children, (x) => x.cloneNode(true)),
    );
    reveal();
  }
  function filter() {
    const text = q.value.trim().toLowerCase();
    if (text && !previous) previous = branches.map((d) => d.open);
    const matches = new Set();
    for (const a of links) {
      a.hidden = !(a.textContent + " " + a.dataset.id)
        .toLowerCase()
        .includes(text);
      if (!a.hidden)
        for (let el = a.parentNode; el !== tree; el = el.parentNode)
          matches.add(el);
    }
    branches.forEach((d, i) => {
      d.hidden = !!text && !matches.has(d);
      d.open = text ? !d.hidden : (previous?.[i] ?? d.open);
    });
    all(".plainsection", tree).forEach((a) => (a.hidden = !!text));
    tree.scrollTop = 0;
    reset.textContent = text ? "Clear" : "Collapse all";
    if (!text) {
      previous = null;
      reveal();
    }
  }
  q.oninput = filter;
  q.onkeydown = (e) => {
    if (e.key === "Enter")
      (
        links.find(
          (a) =>
            a.dataset.id === q.value.trim() ||
            find(".tno", a).textContent === q.value.trim(),
        ) || links.find((a) => !a.hidden)
      )?.click();
  };
  reset.onclick = () => {
    if (previous) {
      q.value = "";
      filter();
    } else branches.forEach((d) => (d.open = false));
  };
  find("#current").onclick = find(".chapname").onclick = () => {
    q.value = "";
    filter();
    reveal();
  };
  tree.onclick = (e) => {
    if (e.target.closest("a")) {
      if (previous) {
        q.value = "";
        filter();
      }
      if (book.classList.contains("menuOpen")) drawer(false);
    }
  };
  find("#showindex").onclick = () => drawer(true);
  find("#closeindex").onclick = find(".scrim").onclick = () => drawer(false);
  window.addEventListener("resize", () => {
    if (innerWidth > 940 && book.classList.contains("menuOpen")) drawer(false);
  });
  document.addEventListener("keydown", (e) => {
    if (find("#search").open) return;
    if (e.key === "Escape" && book.classList.contains("menuOpen"))
      drawer(false);
    if (e.key === "/" && e.target !== q && !e.ctrlKey && !e.metaKey) {
      e.preventDefault();
      if (book.classList.contains("quiet")) find("#readmode").click();
      if (innerWidth <= 940) drawer(true);
      q.focus();
    }
  });
  function preserve(action) {
    const el = current,
      top = el?.getBoundingClientRect().top;
    action();
    if (el) window.scrollBy(0, el.getBoundingClientRect().top - top);
  }
  find("#toggleEx").onchange = (e) =>
    preserve(() => book.classList.toggle("noexamples", !e.target.checked));
  find("#readmode").onclick = (e) =>
    preserve(
      () =>
        (e.target.textContent = book.classList.toggle("quiet")
          ? "Exit focus"
          : "Focus mode"),
    );
  for (const [key, n] of [
    ["smaller", -1],
    ["bigger", 1],
  ])
    find("#" + key).onclick = () =>
      preserve(
        () =>
          (book.dataset.scale = Math.max(
            0,
            Math.min(2, Number(book.dataset.scale) + n),
          )),
      );
  find("#permalink").onclick = () =>
    copy(location.href.split("#")[0] + "#" + current.id);
  find("#cite").onclick = () =>
    copy(
      `Proverb §${current.dataset.number} · ${current.id} @ ${document.body.dataset.rev.slice(0, 8)}\n${find(".source", current).href}`,
    );
  function track() {
    const target = document.getElementById(location.hash.slice(1));
    const reachedEnd =
      scrollY + innerHeight >= document.documentElement.scrollHeight - 2;
    select(
      reachedEnd
        ? target?.classList.contains("passage") &&
          target.getBoundingClientRect().top >= 0
          ? target
          : items.at(-1)
        : items.filter((el) => el.getBoundingClientRect().top < 160).at(-1) ||
            items[0],
    );
  }
  window.addEventListener("scroll", track, { passive: true });
  window.addEventListener("hashchange", track);
  document.fonts.ready.then(track);
  track();
}

function charts() {
  let records;
  for (const group of all(".history")) {
    const select = find("select", group);
    select.onchange = async () => {
      try {
        records ??= await data("history");
        const run = records[group.id][select.value];
        find(".provenance", group).textContent = [
          run.cpu,
          run.commit,
          run.rounds && run.rounds + " rounds",
        ]
          .filter(Boolean)
          .join(" · ");
        const rows =
          group.id === "runtime"
            ? Object.entries(run.rows).map(([title, row]) => [
                title,
                ...[
                  "c",
                  "rust",
                  "rust-checked",
                  "proverb-dev",
                  "proverb-release",
                ].map((k) => row[k]?.toPrecision(4) ?? "—"),
              ])
            : run.rows;
        const body = find("tbody", group);
        body.replaceChildren();
        for (const values of rows) {
          const tr = body.insertRow();
          for (const v of values) tr.insertCell().textContent = v;
        }
      } catch {
        find(".provenance", group).textContent = "Run unavailable.";
        find("tbody", group).replaceChildren();
      }
    };
  }
}
codeTools();
search();
if (find("#example")) contract();
if (find("#reader")) reader();
if (find(".history")) charts();
