#!/usr/bin/env python3
"""Build (or verify) the explainer website under `Website/`.

The site is *generated*, never hand-edited: every page comes from a Python data file in
`Website/content/`, so a theorem's statement is taken from `Documentation/theorem-index.tsv`
(the same index the gate rebuilds) rather than retyped.  That is the point: a page cannot
claim a theorem the library does not declare.

    python3 Scripts/build-website.py            # write the site
    python3 Scripts/build-website.py --check    # exit 1 if the tree is stale or a link is broken

Checks performed by `--check` (all of them also run, as warnings, during a build):

  * every `Von.<name>` named on a page exists in `Documentation/theorem-index.tsv`;
  * every internal link resolves to an emitted file (and every `<name>.html` target exists);
  * the committed HTML is byte-identical to what the content source would emit.

No third-party dependency, no build tool.  Pages are plain HTML with relative links so the
tree can be opened directly from disk (`file://`), which is also why no page fetches JSON:
diagram payloads are embedded in `data-args` attributes.
"""

from __future__ import annotations

import html
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SITE = ROOT / "Website"
CONTENT = SITE / "content"
INDEX_TSV = ROOT / "Documentation" / "theorem-index.tsv"

# --------------------------------------------------------------------------------------------------
# declaration index
# --------------------------------------------------------------------------------------------------


def load_index() -> dict[str, dict[str, str]]:
    out: dict[str, dict[str, str]] = {}
    lines = INDEX_TSV.read_text(encoding="utf-8").splitlines()
    # the file has no header row: the first line is a declaration. (Skipping it silently lost
    # `card_tc_eq_of_iso`, and a page that cited it failed to build — the check working.)
    if lines and lines[0].startswith("name\tkind\t"):
        lines = lines[1:]
    for line in lines:
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) < 4:
            continue
        name, kind, loc, stmt = parts[0], parts[1], parts[2], parts[3]
        out[name] = {"name": name, "kind": kind, "loc": loc, "stmt": stmt}
    return out


def load_content() -> dict:
    """Import every `Website/content/*.py` and merge the lists it defines."""
    import importlib.util

    # no __pycache__ beside the content: the site directory is committed output, not a module tree
    sys.dont_write_bytecode = True

    concepts: list[dict] = []
    theorems: list[dict] = []
    meta: dict = {}
    graphs: dict = {}
    for path in sorted(CONTENT.glob("*.py")):
        if path.name.startswith("_"):
            continue
        spec = importlib.util.spec_from_file_location(f"_von_site_{path.stem}", path)
        if spec is None or spec.loader is None:  # pragma: no cover
            raise SystemExit(f"cannot import {path}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        concepts.extend(getattr(mod, "CONCEPTS", []))
        theorems.extend(getattr(mod, "THEOREMS", []))
        if hasattr(mod, "META"):
            meta.update(mod.META)
        graphs.update(getattr(mod, "PROOF_GRAPHS", {}))
    return {"concepts": concepts, "theorems": theorems, "meta": meta, "graphs": graphs}


# --------------------------------------------------------------------------------------------------
# inline markup
# --------------------------------------------------------------------------------------------------
# Authoring syntax, deliberately small:
#   [[c:slug|label]]   link to a concept page      [[c:slug]]   label = concept title
#   [[t:name|label]]   link to a theorem page      [[t:name]]   label = theorem title
#   `code`             inline code                 **bold**     **strong**
#   *text*            italic (single asterisk only: an underscore in Lean names must never be eaten)
# Anything else is literal.  HTML in source is escaped first, so content files cannot inject markup.

LINK = re.compile(r"\[\[(c|t):([A-Za-z0-9_\-]+)(?:\|([^\]]+))?\]\]")


def render_inline(text: str, prefix: str, refs: dict) -> str:
    out = html.escape(text, quote=False)

    def link(m: re.Match[str]) -> str:
        kind, key, label = m.group(1), m.group(2), m.group(3)
        if kind == "c":
            target = refs["concepts"].get(key)
            if target is None:
                refs["broken"].append(f"concept:{key}")
                return f"<span class='missing'>{html.escape(label or key)}</span>"
            href = f"{prefix}concepts/{key}.html"
            title = refs["concepts"][key]["title"]
        else:
            target = refs["theorems"].get(key)
            if target is None:
                refs["broken"].append(f"theorem:{key}")
                return f"<span class='missing'>{html.escape(label or key)}</span>"
            href = f"{prefix}theorems/{key}.html"
            title = refs["theorems"][key].get("nav") or refs["theorems"][key]["title"]
        shown = label if label else title
        return f"<a class='xref' href='{href}' title='{html.escape(title)}'>{shown}</a>"

    out = LINK.sub(link, out)
    out = re.sub(r"`([^`]+)`", r"<code>\1</code>", out)
    out = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", out)
    # single-asterisk emphasis; underscores are NOT emphasis (Lean names are full of them)
    out = re.sub(r"(?<![\w*])\*([^*\s][^*\n]{0,60}?)\*(?![\w*])", r"<em>\1</em>", out)
    return out



def split_items(payload: str) -> list[str]:
    """Split a `list:`/`num:` payload on `|`, ignoring pipes inside `[[link|label]]`.

    Without the bracket tracking, a labelled cross-reference is torn in half and the raw
    `[[c:ackermann-code` markup ends up on the page as text.
    """
    out: list[str] = []
    buf: list[str] = []
    depth = 0
    i = 0
    while i < len(payload):
        if payload.startswith("[[", i):
            depth += 1
            buf.append("[[")
            i += 2
            continue
        if payload.startswith("]]", i) and depth:
            depth -= 1
            buf.append("]]")
            i += 2
            continue
        ch = payload[i]
        if ch == "|" and depth == 0:
            out.append("".join(buf))
            buf = []
        else:
            buf.append(ch)
        i += 1
    out.append("".join(buf))
    return [x.strip() for x in out if x.strip()]


def render_blocks(blocks, prefix: str, refs: dict, cls: str = "") -> str:
    """Render a list of `marker: payload` block strings."""
    if isinstance(blocks, str):
        blocks = [blocks]
    parts: list[str] = []
    i = 0
    while i < len(blocks):
        raw = blocks[i]
        i += 1
        if not isinstance(raw, str):
            parts.append(str(raw))
            continue
        marker, _, payload = raw.partition(":")
        marker = marker.strip()
        payload = payload.strip()
        if marker == "p":
            parts.append(f"<p>{render_inline(payload, prefix, refs)}</p>")
        elif marker in ("h", "h3"):
            parts.append(f"<h3 class='sub'>{render_inline(payload, prefix, refs)}</h3>")
        elif marker == "note":
            parts.append(f"<aside class='note'>{render_inline(payload, prefix, refs)}</aside>")
        elif marker == "warn":
            parts.append(f"<aside class='note warn'>{render_inline(payload, prefix, refs)}</aside>")
        elif marker == "list":
            lis = "".join(f"<li>{render_inline(x, prefix, refs)}</li>" for x in split_items(payload))
            parts.append(f"<ul class='tight'>{lis}</ul>")
        elif marker == "num":
            lis = "".join(f"<li>{render_inline(x, prefix, refs)}</li>" for x in split_items(payload))
            parts.append(f"<ol class='tight'>{lis}</ol>")
        elif marker == "f":
            parts.append(f"<div class='formula'>{render_inline(payload, prefix, refs)}</div>")
        elif marker == "code":
            # consecutive `code:` lines form one block
            lines = [payload]
            while i < len(blocks) and str(blocks[i]).startswith("code:"):
                lines.append(str(blocks[i]).split(":", 1)[1].strip())
                i += 1
            body = html.escape("\n".join(lines))
            parts.append(f"<pre class='lean'><code>{body}</code></pre>")
        elif marker == "viz":
            parts.append(f"<div class='viz-slot' data-viz-slot='{html.escape(payload)}'></div>")
        elif marker == "quote":
            parts.append(f"<blockquote>{render_inline(payload, prefix, refs)}</blockquote>")
        elif marker == "hr":
            parts.append("<hr>")
        elif marker == "":
            parts.append(f"<p>{render_inline(raw, prefix, refs)}</p>")
        else:  # unknown marker: treat the whole line as a paragraph, never swallow it
            parts.append(f"<p>{render_inline(raw, prefix, refs)}</p>")
    return f"<div class='prose {cls}'>{''.join(parts)}</div>"


# --------------------------------------------------------------------------------------------------
# page shell
# --------------------------------------------------------------------------------------------------

THEME_NAMES = {
    "sets": "Sets",
    "codes": "Codes",
    "graphs": "Graphs",
    "matrices": "Matrices",
    "ordinals": "Ordinals",
    "comb": "Counting",
}

CSS_VER = "1"


def nav_html(meta: dict, concepts: list[dict], theorems: list[dict], prefix: str, here: str) -> str:
    def item(href: str, label: str, extra: str = "") -> str:
        active = " active" if href == here else ""
        return f"<li><a class='navlink{active}' href='{prefix}{href}'{extra}>{label}</a></li>"

    blocks: list[str] = []
    blocks.append("<div class='navgroup'><div class='navtitle'>Start</div><ul>")
    blocks.append(item("index.html", "Overview"))
    blocks.append(item("start.html", "Guided tour"))
    blocks.append(item("map.html", "Concept map"))
    blocks.append(item("glossary.html", "Glossary"))
    blocks.append("</ul></div>")

    blocks.append("<div class='navgroup'><div class='navtitle'>Concepts</div><ul>")
    order = meta.get("concept_order") or [c["slug"] for c in concepts]
    by_slug = {c["slug"]: c for c in concepts}
    for slug in order:
        c = by_slug.get(slug)
        if c is None:
            continue
        blocks.append(item(f"concepts/{slug}.html", html.escape(c["nav"] if "nav" in c else c["title"])))
    blocks.append("</ul></div>")

    blocks.append("<div class='navgroup'><div class='navtitle'>Theorems</div>")
    for theme in ["sets", "codes", "graphs", "matrices", "ordinals", "comb"]:
        group = [t for t in theorems if t["theme"] == theme]
        if not group:
            continue
        blocks.append(f"<div class='navsub'>{THEME_NAMES[theme]}</div><ul>")
        for t in group:
            blocks.append(item(f"theorems/{t['name']}.html", html.escape(t["nav"] if "nav" in t else t["title"])))
        blocks.append("</ul>")
    blocks.append("</div>")

    blocks.append("<div class='navgroup'><div class='navtitle'>Reference</div><ul>")
    blocks.append(item("all-theorems.html", "All declarations"))
    blocks.append("</ul></div>")
    return "\n".join(blocks)


def page(
    *,
    meta: dict,
    concepts: list[dict],
    theorems: list[dict],
    refs: dict,
    title: str,
    theme: str,
    body: str,
    here: str,
    depth: int,
    subtitle: str = "",
    crumbs: list[tuple[str, str]] | None = None,
    footer_nav: str = "",
    body_class: str = "",
) -> str:
    prefix = "../" * depth
    nav = nav_html(meta, concepts, theorems, prefix, here)
    crumb_html = ""
    if crumbs:
        bits = []
        for label, href in crumbs:
            if href:
                bits.append(f"<a href='{prefix}{href}'>{html.escape(label)}</a>")
            else:
                bits.append(f"<span>{html.escape(label)}</span>")
        crumb_html = "<nav class='crumbs'>" + "<span class='sep'>/</span>".join(bits) + "</nav>"

    # compact search index: explained pages only, so every page stays small
    slim = [{"t": c["title"], "u": f"{prefix}concepts/{c['slug']}.html", "k": "concept"} for c in concepts]
    slim += [{"t": t["title"], "u": f"{prefix}theorems/{t['name']}.html", "k": "theorem"} for t in theorems]
    search_json = json.dumps(slim, ensure_ascii=False)

    return f"""<!doctype html>
<html lang="en" data-theme="{theme}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)} · Von</title>
<meta name="description" content="{html.escape(subtitle or meta.get('tagline',''))}">
<link rel="stylesheet" href="{prefix}assets/style.css?v={CSS_VER}">
<link rel="icon" href="{prefix}assets/favicon.svg" type="image/svg+xml">
</head>
<body class="{body_class}">
<a class="skip" href="#main">Skip to content</a>
<header class="topbar">
  <button class="navtoggle" aria-expanded="false" aria-controls="sidebar">☰ <span>Menu</span></button>
  <a class="brand" href="{prefix}index.html"><span class="brandmark">V</span> Von</a>
  <div class="search">
    <input id="q" type="search" placeholder="Search concepts and theorems…" aria-label="Search" autocomplete="off">
    <div id="qres" class="qres" hidden></div>
  </div>
  <a class="repo" href="https://github.com/examesh/von" title="Source repository">repo ↗</a>
</header>
<div class="shell">
  <aside id="sidebar" class="sidebar">
    <nav>{nav}</nav>
    <div class="navfoot">Every statement on this site is copied from <code>Documentation/theorem-index.tsv</code>; every proof is in <code>Von/</code>.</div>
  </aside>
  <main id="main" class="main">
    {crumb_html}
    {f"<p class='kicker'>{html.escape(subtitle)}</p>" if subtitle else ""}
    {body}
    {footer_nav}
  </main>
</div>
<script type="application/json" id="search-index">{search_json}</script>
<script src="{prefix}assets/diagrams.js?v={CSS_VER}"></script>
<script src="{prefix}assets/site.js?v={CSS_VER}"></script>
</body>
</html>
"""


# --------------------------------------------------------------------------------------------------
# concept pages
# --------------------------------------------------------------------------------------------------


def concept_page(c: dict, refs: dict, meta: dict, concepts: list[dict], theorems: list[dict], order: list[str]) -> str:
    prefix = "../"
    title = c["title"]
    theme = c.get("theme", "sets")
    body: list[str] = []
    body.append(f"<h1>{html.escape(title)}</h1>")
    body.append(f"<p class='lede'>{render_inline(c['lede'], prefix, refs)}</p>")
    if c.get("viz"):
        body.append(render_viz(c["viz"], c.get("viz_args", {}), prefix, refs))
    body.append(render_blocks(c["body"], prefix, refs))
    if c.get("aside"):
        body.append(render_blocks(c["aside"], prefix, refs, cls="aside"))

    # cross-references, computed from the data rather than written by hand
    used_by = [t for t in theorems if c["slug"] in t.get("concepts", [])]
    if used_by:
        items = "".join(
            f"<li><a class='xref' href='../theorems/{t['name']}.html'>{html.escape(t['title'])}</a>"
            f" <span class='mono dim'>{html.escape(t['name'])}</span></li>"
            for t in used_by
        )
        body.append(f"<section class='related'><h2>Where this concept is used</h2><ul class='linklist'>{items}</ul></section>")
    if c.get("needs"):
        items = "".join(
            f"<li><a class='xref' href='{n}.html'>{html.escape(refs['concepts'][n]['title'])}</a></li>"
            for n in c["needs"] if n in refs["concepts"]
        )
        body.append(f"<section class='related'><h2>Builds on</h2><ul class='linklist row'>{items}</ul></section>")

    footer = pager(order, c["slug"], "../", refs)
    return page(meta=meta, concepts=concepts, theorems=theorems, refs=refs, title=title, theme=theme,
                body="\n".join(body), here=f"concepts/{c['slug']}.html", depth=1,
                subtitle=c.get("kicker", "Concept"), crumbs=[("Overview", "index.html"), ("Concepts", None), (title, None)],
                footer_nav=footer)


def pager(order: list[str], slug: str, prefix: str, refs: dict) -> str:
    if slug not in order:
        return ""
    i = order.index(slug)
    prev_slug = order[i - 1] if i > 0 else None
    next_slug = order[i + 1] if i + 1 < len(order) else None
    left = right = ""
    if prev_slug:
        left = (f"<a class='pager prev' href='{prefix}concepts/{prev_slug}.html'><span>Previous</span>"
                f"{html.escape(refs['concepts'][prev_slug]['title'])}</a>")
    if next_slug:
        right = (f"<a class='pager next' href='{prefix}concepts/{next_slug}.html'><span>Next</span>"
                 f"{html.escape(refs['concepts'][next_slug]['title'])}</a>")
    return f"<nav class='pagerbar'>{left}{right}</nav>"


# --------------------------------------------------------------------------------------------------
# theorem pages
# --------------------------------------------------------------------------------------------------


def theorem_page(t: dict, refs: dict, meta: dict, concepts: list[dict], theorems: list[dict], idx: dict,
                 prev_next: tuple, graphs: dict | None = None) -> str:
    graphs = graphs or {}
    prefix = "../"
    decl = t.get("decl", f"Von.{t['name']}")
    short = decl.split(".")[-1]
    entry = idx.get(short)
    title = t["title"]
    body: list[str] = []

    if entry is None:
        refs["missing_decls"].append(decl)

    src = ""
    if entry:
        loc = html.escape(entry["loc"])
        file_part, _, line_no = loc.rpartition(":")
        src = f" <a class='src' href=\"{prefix}../{file_part}#L{line_no}\">{loc}</a>"
    body.append(f"<div class='dechead'><h1>{html.escape(title)}</h1>"
                f"<div class='declname'><code>{html.escape(decl)}</code>{src}</div></div>")
    body.append(f"<p class='lede'>{render_inline(t['says'], prefix, refs)}</p>")

    if entry:
        stmt = entry["stmt"]
        body.append("<section class='statement'><h2>The statement, as Lean has it</h2>")
        body.append(f"<pre class='lean statement'><code>{html.escape(stmt)}</code></pre>")
        if t.get("read"):
            body.append(render_blocks(t["read"], prefix, refs, cls="read"))
        body.append("</section>")

    if t.get("viz"):
        body.append(render_viz(t["viz"], t.get("viz_args", {}), prefix, refs))

    body.append(render_blocks(t.get("why", []), prefix, refs))

    proof = t.get("proof")
    if proof:
        body.append("<section class='walkthrough'><h2>Visual walkthrough of the proof</h2>")
        if proof.get("idea"):
            body.append(render_blocks(proof["idea"], prefix, refs, cls="idea"))
        graph = graphs.get(t["name"])
        if graph:
            body.append(render_viz("proofviz", {
                "nodes": graph["nodes"], "edges": graph.get("edges", []),
                "steps": graph.get("steps", []), "layout": graph.get("layout", {}),
                "caption": graph.get("caption", "Click a numbered step to move the diagram to it."),
            }, prefix, refs))
        steps = proof.get("steps", [])
        if steps:
            body.append("<ol class='stepper' data-stepper>")
            for n, s in enumerate(steps, 1):
                viz = render_viz(s["viz"], s.get("viz_args", {}), prefix, refs) if s.get("viz") else ""
                inner = render_blocks(s.get("b", []), prefix, refs)
                code = ""
                if s.get("code"):
                    code = f"<pre class='lean'><code>{html.escape(chr(10).join(s['code']))}</code></pre>"
                body.append(
                    f"<li class='step'><div class='stepnum'>{n}</div><div class='stepbody'>"
                    f"<h3>{render_inline(s['t'], prefix, refs)}</h3>{inner}{viz}{code}</div></li>"
                )
            body.append("</ol>")
        if proof.get("end"):
            body.append(render_blocks(proof["end"], prefix, refs, cls="idea"))
        body.append("</section>")

    # uses / used by — a use that has no page is still named, and linked to its source line
    uses = t.get("uses", [])
    if uses:
        bits = []
        for u in uses:
            if u in refs["theorems"]:
                bits.append(f"<li><a class='xref' href='{u}.html'>{html.escape(refs['theorems'][u]['title'])}</a>"
                            f" <span class='mono dim'>{html.escape(u)}</span></li>")
            elif u in idx:
                loc = html.escape(idx[u]["loc"])
                file_part, _, line_no = loc.rpartition(":")
                bits.append(f"<li><code>{html.escape(u)}</code>"
                            f" <a class='src' href='{prefix}../{file_part}#L{line_no}'>{loc}</a></li>")
            else:
                refs["missing_decls"].append(f"Von.{u}")
        body.append(f"<section class='related'><h2>The proof uses</h2><ul class='linklist'>{''.join(bits)}</ul></section>")

    used_by = [o for o in theorems if t["name"] in o.get("uses", [])]
    if used_by:
        items = "".join(
            f"<li><a class='xref' href='{o['name']}.html'>{html.escape(o['title'])}</a>"
            f" <span class='mono dim'>{html.escape(o['name'])}</span></li>"
            for o in used_by
        )
        body.append(f"<section class='related'><h2>Used by</h2><ul class='linklist'>{items}</ul></section>")

    if t.get("concepts"):
        items = "".join(
            f"<li><a class='xref' href='../concepts/{k}.html'>{html.escape(refs['concepts'][k]['title'])}</a></li>"
            for k in t["concepts"] if k in refs["concepts"]
        )
        body.append(f"<section class='related'><h2>Concepts in play</h2><ul class='linklist row'>{items}</ul></section>")

    if t.get("paper"):
        p = t["paper"]
        body.append(f"<p class='paperref'>Reported in <code>{html.escape(p)}</code> — see "
                    f"<a href='../../Papers/Index.md'>Papers/Index.md</a>.</p>")

    prev_t, next_t = prev_next
    left = right = ""
    if prev_t:
        left = (f"<a class='pager prev' href='{prev_t['name']}.html'><span>Previous</span>"
                f"{html.escape(prev_t['title'])}</a>")
    if next_t:
        right = (f"<a class='pager next' href='{next_t['name']}.html'><span>Next</span>"
                 f"{html.escape(next_t['title'])}</a>")
    footer = f"<nav class='pagerbar'>{left}{right}</nav>"

    return page(meta=meta, concepts=concepts, theorems=theorems, refs=refs, title=title,
                theme=t["theme"], body="\n".join(body), here=f"theorems/{t['name']}.html", depth=1,
                subtitle=t.get("kicker", "Theorem"), body_class="theorem-page",
                crumbs=[("Overview", "index.html"),
                        (THEME_NAMES[t["theme"]], f"map.html?theme={t['theme']}"),
                        (title, None)],
                footer_nav=footer)


def render_viz(kind: str, args: dict, prefix: str, refs: dict | None = None) -> str:
    payload = html.escape(json.dumps(args, ensure_ascii=False), quote=True)
    caption = render_inline(args.get("caption", ""), prefix, refs or {"concepts": {}, "theorems": {}, "broken": [], "missing_decls": []})
    return (f"<figure class='viz' data-viz='{html.escape(kind)}' data-args=\"{payload}\">"
            f"<div class='viz-canvas' aria-live='polite'></div>"
            f"<figcaption class='viz-cap'>{caption}</figcaption>"
            f"</figure>")


# --------------------------------------------------------------------------------------------------
# index / tour / map / glossary / all-theorems
# --------------------------------------------------------------------------------------------------


def landing(meta, concepts, theorems, refs, idx) -> str:
    prefix = ""
    body: list[str] = []
    body.append(f"<div class='hero'><p class='kicker'>Von · an interactive reading of a Lean library</p>")
    body.append(f"<h1>{html.escape(meta.get('hero_title', 'What survives when you change the representation?'))}</h1>")
    body.append(f"<p class='lede big'>{render_inline(meta.get('hero_lede',''), prefix, refs)}</p>")
    body.append("<div class='cta'><a class='btn primary' href='start.html'>Start the guided tour →</a>"
                "<a class='btn' href='map.html'>See the concept map</a>"
                f"<a class='btn ghost' href='all-theorems.html'>{len(idx)} declarations indexed</a></div></div>")

    body.append("<section class='cardgrid'>")
    for theme in ["sets", "codes", "graphs", "matrices", "ordinals", "comb"]:
        group = [t for t in theorems if t["theme"] == theme]
        cgroup = [c for c in concepts if c.get("theme") == theme]
        if not group and not cgroup:
            continue
        items = "".join(
            f"<li><a href='theorems/{t['name']}.html'>{html.escape(t['title'])}</a></li>" for t in group[:5]
        )
        more = f"<li class='more'><a href='map.html?theme={theme}'>+{len(group) - 5} more</a></li>" if len(group) > 5 else ""
        concepts_in = f"<span class='cardcount'>{len(cgroup)} concept{'s' if len(cgroup) != 1 else ''}</span>"
        body.append(
            f"<div class='card theme-{theme}'>"
            f"<a class='cardhead' href='map.html?theme={theme}'>{THEME_NAMES[theme]} <span class='arrow'>→</span></a>"
            f"<p class='cardsub'>{render_inline(meta.get('theme_blurbs', {}).get(theme, ''), prefix, refs)}</p>"
            f"<ul class='cardlist'>{items}{more}</ul>{concepts_in}</div>"
        )
    body.append("</section>")

    body.append("<section class='howto'><h2>How to read this site</h2>")
    body.append(render_blocks(meta.get("howto", []), prefix, refs))
    body.append("</section>")
    return page(meta=meta, concepts=concepts, theorems=theorems, refs=refs, title="Overview",
                theme="sets", body="\n".join(body), here="index.html", depth=0, body_class="landing")


def tour_page(meta, concepts, theorems, refs) -> str:
    prefix = ""
    body: list[str] = []
    body.append("<h1>A guided tour</h1>")
    body.append(f"<p class='lede'>{len(meta.get('tour', []))} stops. The first seven introduce every object the "
                "theorems use, and each later stop assumes only what came before it. If \"hereditarily finite\" "
                "already means something to you, start at stop 5; if you want the one idea the library is built "
                "around, jump to stop 6.</p>")
    stops = meta.get("tour", [])
    body.append("<ol class='tour'>")
    for n, stop in enumerate(stops, 1):
        if stop[0] == "c":
            c = refs["concepts"].get(stop[1])
            if not c:
                refs["broken"].append(f"tour:c:{stop[1]}")
                continue
            href, title, note = f"concepts/{stop[1]}.html", c["title"], stop[2] if len(stop) > 2 else ""
        else:
            t = refs["theorems"].get(stop[1])
            if not t:
                refs["broken"].append(f"tour:t:{stop[1]}")
                continue
            href, title, note = f"theorems/{stop[1]}.html", t["title"], stop[2] if len(stop) > 2 else ""
        body.append(f"<li><a href='{href}'><span class='stopnum'>{n}</span>"
                    f"<span class='stoptitle'>{html.escape(title)}</span>"
                    f"<span class='stopnote'>{render_inline(note, '', refs)}</span></a></li>")
    body.append("</ol>")
    return page(meta=meta, concepts=concepts, theorems=theorems, refs=refs, title="Guided tour",
                theme="sets", body="\n".join(body), here="start.html", depth=0,
                crumbs=[("Overview", "index.html"), ("Guided tour", None)])


def map_page(meta, concepts, theorems, refs) -> str:
    prefix = ""
    nodes = []
    for c in concepts:
        nodes.append({"id": f"c:{c['slug']}", "label": c["title"], "kind": "concept",
                      "theme": c.get("theme", "sets"), "url": f"concepts/{c['slug']}.html",
                      "needs": [f"c:{n}" for n in c.get("needs", [])]})
    for t in theorems:
        nodes.append({"id": f"t:{t['name']}", "label": t["title"], "kind": "theorem",
                      "theme": t["theme"], "url": f"theorems/{t['name']}.html",
                      "needs": [f"t:{u}" for u in t.get("uses", [])] + [f"c:{k}" for k in t.get("concepts", [])]})
    body = f"""<h1>Concept map</h1>
<p class='lede'>Every page on the site, drawn as one graph. Arrows point from a page to what it depends on.
Drag the canvas to pan, scroll to zoom, hover a node to light up its edges, click to open it.</p>
<div class='mapwrap'>
<figure class='viz' data-viz='bigmap' data-args='{{}}' style='border:none;background:transparent;margin:0'>
<div class='viz-canvas bigmap' id='bigmap'></div>
</figure>
<div class='maplegend'><span class='k concept'>concept</span><span class='k theorem'>theorem</span>
<span class='hint'>filter:</span> <span class='chips' id='mapchips'></span></div></div>
<script type="application/json" id="map-data">{json.dumps(nodes, ensure_ascii=False)}</script>"""
    return page(meta=meta, concepts=concepts, theorems=theorems, refs=refs, title="Concept map",
                theme="sets", body=body, here="map.html", depth=0, body_class="wide",
                crumbs=[("Overview", "index.html"), ("Concept map", None)])


def glossary_page(meta, concepts, theorems, refs) -> str:
    rows = []
    for c in sorted(concepts, key=lambda c: c["title"].lower()):
        rows.append(f"<dt><a href='concepts/{c['slug']}.html'>{html.escape(c['title'])}</a></dt>"
                    f"<dd>{render_inline(c.get('short', c['lede']), '', refs)}</dd>")
    body = ["<h1>Glossary</h1>",
            "<p class='lede'>One line each. Every entry links to the page that develops it.</p>",
            "<dl class='glossary'>" + "".join(rows) + "</dl>"]
    return page(meta=meta, concepts=concepts, theorems=theorems, refs=refs, title="Glossary",
                theme="sets", body="\n".join(body), here="glossary.html", depth=0)


def all_theorems_page(meta, concepts, theorems, refs, idx, content_modules) -> str:
    explained = {t.get("decl", f"Von.{t['name']}").split(".")[-1]: t for t in theorems}
    rows = []
    for name, e in sorted(idx.items()):
        loc = e["loc"]
        file_part = loc.rsplit(":", 1)[0]
        stmt = html.escape(e["stmt"][:300] + ("…" if len(e["stmt"]) > 300 else ""), quote=False)
        if name in explained:
            t = explained[name]
            name_cell = f"<a href='theorems/{t['name']}.html'>{html.escape(name)}</a><span class='badge'>explained</span>"
        else:
            name_cell = html.escape(name)
        line_no = loc.rsplit(":", 1)[1] if ":" in loc else "1"
        rows.append(f"<tr data-kind='{html.escape(e['kind'])}' class='notexplained'>"
                    f"<td class='n'>{name_cell}</td><td class='k'>{html.escape(e['kind'])}</td>"
                    f"<td class='l'><a href='../{html.escape(file_part)}#L{line_no}'>{html.escape(loc)}</a></td>"
                    f"<td class='s'>{stmt}</td></tr>")
    for t in theorems:
        rows = [r for r in rows]  # keep order, explained marked above
    body = f"""<h1>All {len(idx)} declarations</h1>
<p class='lede'>Rebuilt from <code>Documentation/theorem-index.tsv</code> on every site build, so this list and the
library cannot disagree. Rows marked <span class='badge'>explained</span> have a page here; the rest are the
lemmas a proof runs on, listed for completeness and linked to their source line.</p>
<input id='declfilter' class='declfilter' type='search' placeholder='filter by name, file or statement…'
       aria-label="Filter declarations">
<p class='hintline'><span id='declcount'>{len(idx)}</span> shown · a page explains {len(theorems)} of them ·
the other {len(idx) - len(theorems)} are the working lemmas.</p>
<div class='tablewrap'><table class='decls'><thead><tr><th>declaration</th><th>kind</th><th>source</th>
<th>statement</th></tr></thead><tbody>
{''.join(rows)}
</tbody></table></div>"""
    return page(meta=meta, concepts=concepts, theorems=theorems, refs=refs, title="All declarations",
                theme="sets", body=body, here="all-theorems.html", depth=0, body_class="wide")


# --------------------------------------------------------------------------------------------------
# checks
# --------------------------------------------------------------------------------------------------


def check_links(files: dict[str, str]) -> list[str]:
    """Every relative href/src in an emitted page must resolve to an emitted page or a repo file.

    The emitted set is checked in memory, not on disk: pages are rendered before anything is
    written, so a disk check would report every internal link as broken (it did).
    """
    problems: list[str] = []
    emitted = {str((SITE / rel).resolve()) for rel in files}
    for relpath, text in files.items():
        base = (SITE / Path(relpath)).parent
        # the search index is data, not links; a page missing from it is a separate concern
        text = re.sub(r'<script type="application/json".*?</script>', "", text, flags=re.S)
        for m in re.finditer(r"(?:href|src)=[\"']([^\"'#?]+)", text):
            target = m.group(1)
            if target.startswith(("http", "mailto:", "data:")):
                continue
            resolved = (base / target).resolve()
            if not str(resolved).startswith(str(ROOT)):
                problems.append(f"{relpath}: escapes the tree: {target}")
                continue
            if str(resolved) in emitted or resolved.exists():
                continue
            problems.append(f"{relpath}: broken link {target}")
    return problems


def build(dry_run: bool = False, check: bool = False) -> int:
    idx = load_index()
    content = load_content()
    concepts = content["concepts"]
    theorems = content["theorems"]
    meta = content["meta"]
    refs = {
        "concepts": {c["slug"]: c for c in concepts},
        "theorems": {t["name"]: t for t in theorems},
        "broken": [],
        "missing_decls": [],
    }

    # sanity: duplicate slugs would silently overwrite pages
    dup_c = {c["slug"] for c in concepts if [x["slug"] for x in concepts].count(c["slug"]) > 1}
    dup_t = {t["name"] for t in theorems if [x["name"] for x in theorems].count(t["name"]) > 1}
    if dup_c or dup_t:
        print(f"FAIL duplicate page keys: concepts={sorted(dup_c)} theorems={sorted(dup_t)}")
        return 1

    order = meta.get("concept_order") or [c["slug"] for c in concepts]
    order = [s for s in order if s in refs["concepts"]]
    missing_order = [c["slug"] for c in concepts if c["slug"] not in order]
    if missing_order:
        print(f"WARN concepts missing from concept_order (appended): {missing_order}")
        order = order + missing_order

    files: dict[str, str] = {}
    for c in concepts:
        files[f"concepts/{c['slug']}.html"] = concept_page(c, refs, meta, concepts, theorems, order)
    theme_order = [t for th in ["sets", "codes", "graphs", "matrices", "ordinals", "comb"]
                   for t in theorems if t["theme"] == th]
    for i, t in enumerate(theme_order):
        prev_t = theme_order[i - 1] if i > 0 else None
        next_t = theme_order[i + 1] if i + 1 < len(theme_order) else None
        files[f"theorems/{t['name']}.html"] = theorem_page(t, refs, meta, concepts, theorems, idx,
                                                                   (prev_t, next_t), content["graphs"])

    files["index.html"] = landing(meta, concepts, theorems, refs, idx)
    files["start.html"] = tour_page(meta, concepts, theorems, refs)
    files["map.html"] = map_page(meta, concepts, theorems, refs)
    files["glossary.html"] = glossary_page(meta, concepts, theorems, refs)
    files["all-theorems.html"] = all_theorems_page(meta, concepts, theorems, refs, idx, content)

    ok = True
    if refs["broken"]:
        ok = False
        print(f"FAIL unresolved cross-references: {sorted(set(refs['broken']))}")
    if refs["missing_decls"]:
        ok = False
        print(f"FAIL declarations not in the index: {sorted(set(refs['missing_decls']))}")

    # every `Von.<name>` written anywhere in the content source must be a real declaration.
    # Code blocks and asides are not rendered through the cross-reference parser, so this is the
    # only check that sees a `#check Von.typo` before a reader does.
    # Namespaced declarations were invisible here until `VON-C-000426`: the pattern required a lowercase first
    # component, so `Von.LevelFamily.total_eq_levelFull_iff` matched nothing at all and the check silently covered
    # only the unnamespaced part of the library.  The pattern now admits dots, and the namespace filter — namespaces
    # derived from the index itself — keeps `Von.<Module>.<Thing>` paths and Mathlib prose out of the check without a
    # hand-maintained list.
    # A cited `Von.<A>.<b>` is a declaration in namespace `A` (indexed under `A.b`) unless `A` is a *directory* of the
    # library, in which case it names a module (`Von.SetTheory.ZFFinite`) and no declaration is claimed. That test is
    # taken from the tree rather than a hand-maintained list, so it stays right as directories appear.
    module_dirs = {d.name for d in (ROOT / "Von").iterdir() if d.is_dir()}
    written: set[str] = set()
    for path in sorted(CONTENT.glob("*.py")):
        for name in re.findall(r"\bVon\.([A-Za-z][A-Za-z0-9_.']*)", path.read_text(encoding="utf-8")):
            name = name.rstrip(".")
            if "." in name and name.split(".")[0] in module_dirs:
                continue
            written.add(name)
    unknown = sorted(w for w in written if w not in idx)
    if unknown:
        ok = False
        print(f"FAIL names written as Von.* that the index does not contain: {unknown}")
    link_problems = check_links(files)
    if link_problems:
        ok = False
        for p in link_problems[:40]:
            print(f"FAIL {p}")
        if len(link_problems) > 40:
            print(f"FAIL … and {len(link_problems) - 40} more")

    # assets are authored by hand, not generated
    for asset in ["assets/style.css", "assets/site.js", "assets/diagrams.js", "assets/favicon.svg", "README.md"]:
        if not (SITE / asset).exists():
            ok = False
            print(f"FAIL missing asset Website/{asset}")

    stale = []
    if check:
        for relpath, text in files.items():
            path = SITE / relpath
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                stale.append(relpath)
        if stale:
            ok = False
            print(f"FAIL site is stale for {len(stale)} page(s): {', '.join(stale[:8])}"
                  f"{' …' if len(stale) > 8 else ''}")
    elif not dry_run:
        for relpath, text in files.items():
            path = SITE / relpath
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")

    # remove pages that no longer have content (otherwise a stale page survives forever)
    if not check and not dry_run:
        for sub in ("concepts", "theorems"):
            keep = {Path(p).name for p in files if Path(p).parent.name == sub}
            for path in (SITE / sub).glob("*.html"):
                if path.name not in keep:
                    path.unlink()
                    print(f"removed stale page {sub}/{path.name}")

    print(f"{'FAIL' if not ok else 'ok  '}  {len(theorems)} theorem pages · {len(concepts)} concept pages · "
          f"{len(idx)} declarations indexed · {len(files)} files")
    return 0 if ok else 1


def main() -> int:
    args = set(sys.argv[1:])
    if "--check" in args:
        return build(check=True)
    return build(dry_run="--dry-run" in args)


if __name__ == "__main__":
    sys.exit(main())
