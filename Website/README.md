# Website

The explainer site for the Von library: every headline theorem with a plain-English reading, an
interactive diagram, and a step-by-step walkthrough of the real proof.

Open `index.html` in a browser. There is no server, no build step to install, and no network
dependency — the pages are static HTML with relative links and inline diagram data, so `file://`
works. (If you want a local server instead: `python3 -m http.server -d Website`.)

## It is generated

    Website/content/*.py        the content: one Python list per file (CONCEPTS / THEOREMS)
    Scripts/build-website.py    renders the content into HTML
    Website/*.html              generated — do not edit by hand, a rebuild overwrites it
    Website/assets/             hand-authored CSS and JS (not generated)

    python3 Scripts/build-website.py            # regenerate
    python3 Scripts/build-website.py --check    # fail if the tree is stale or a link is broken

`--check` also verifies that every `Von.<name>` written on any page exists in
`Documentation/theorem-index.tsv`, so a page cannot cite a declaration the library does not have.
The site never retypes a statement: theorem statements are copied from the index at build time.

## Adding a page

Add a dict to the appropriate `Website/content/*.py` file and rebuild.

* A concept needs `slug, title, theme, lede, short, needs, body`; optional `viz`, `viz_args`, `aside`.
* A theorem needs `name, title, theme, says, why, concepts, uses`; optional `proof`, `viz`, `read`,
  and `decl` if the declaration's name differs from the page key.

`body`, `why`, `read` are lists of block strings: `p:` paragraph, `h:` subheading, `list: a | b | c`,
`num:`, `f:` formula, `code:` (consecutive lines join), `note:`, `warn:`, `quote:`, `hr:`.
Inline: `[[c:slug|label]]` and `[[t:name|label]]` are cross-references, `` `x` `` is code, `**x**`
bold, `_x_` italic. A `[[c:…]]` or `[[t:…]]` pointing at a page that does not exist fails the build.

## Diagram widgets

`assets/diagrams.js` registers widgets by name; a page asks for one with
`"viz": "<name>"` and passes arguments in `"viz_args"`. Available:

| widget | what it does |
| --- | --- |
| `hfset` | editable hereditarily finite set; code, rank and graph update live |
| `codebits` | two sets as bit rows; every bit is clickable; ∩ ∪ △ and ⊆ are computed |
| `tower` | the tower `0,1,2,4,16,65536` against rank |
| `edgecount` | the Zermelo stack and the von Neumann nest side by side, with `E` counted |
| `proofviz` | a layered membership graph with per-step highlights, synced to the numbered steps |
| `matrix` | the 0/1 membership matrix and its powers, with walk counts |
| `bigmap` | the whole site as a pannable graph (`map.html` only) |

Widgets take `{"caption": "..."}` plus their own keys; `proofviz` needs `nodes`, `edges`, and
`steps` (each step has `hl` for highlighted node ids, `dim` for faded ones, and a `cap`).
