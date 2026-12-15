r"""census.py — three numbers about the repository's size: Lean lines of code, theorems, papers.

QUESTION. How big is the mathematical output, in units that are not fooled by formatting?

  * **Lean lines of code** — lines in `Von/**/*.lean` (and `Research/`) that contain code, i.e. excluding blank lines and
    excluding lines that are entirely comment. A file that has been reformatted has not grown.
  * **theorems** — declarations introduced by `theorem` or `lemma`, counted in comment-stripped source. `def`s are counts of
    data, not of proved statements, and are reported separately so the two are never conflated.
  * **papers** — `Papers/VON-P-*.md`, cross-checked against the rows of `Papers/Index.md`.

METHOD, AND WHY IT IS NOT A `grep`.

Lean comments **nest**: `/- /- inner -/ still comment -/` is legal, and the module doc-comment `/ -!` and doc-comment `/--`
forms use the same delimiters. So a line-oriented `grep -v '^\s*--'` undercounts comments, and a non-nesting block-comment
strip can leave half a comment counted as code. This walks each file as a small state machine over characters, tracking

  * block-comment depth (so nested comments close correctly),
  * whether it is inside a string literal, with escape handling (so `"--"` inside a string is not a comment),

and keeps newlines so that a line which held only a comment becomes blank and is excluded. Comments are removed, not blanked
mid-line: a line with code then a trailing comment counts once, which is the intent.

Counts are reported per tree. `Von/` is the public library; `Research/` and `Papers/` are workspace. Declarations are counted
in the public library by default because that is the number that means "proved and available"; `--all` widens the scan.

Usage
    python3 Scripts/census.py              # Von/ (public library) + papers
    python3 Scripts/census.py --all        # every Lean tree + papers
    python3 Scripts/census.py --by-file    # per-file breakdown, largest first

Determinism: files are sorted before traversal; no timestamps in the output. Writes nothing.
"""
from __future__ import annotations

import argparse
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

# declaration keywords: `theorem` and `lemma` are the two that introduce a proved statement in Lean 4
PROVED_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec|scoped)[ \t]+)*"
    r"(theorem|lemma)[ \t]+([A-Za-z_\u00c0-\uffff][\w.\u00c0-\uffff']*)",
    re.MULTILINE,
)
DEF_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec|scoped)[ \t]+)*"
    r"(def|abbrev|structure|inductive|instance)[ \t]+([A-Za-z_\u00c0-\uffff][\w.\u00c0-\uffff']*)",
    re.MULTILINE,
)


DECL_ANY = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec|scoped)[ \t]+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance)[ \t]+"
    r"([A-Za-z_\u00c0-\uffff][\w.\u00c0-\uffff']*)",
    re.MULTILINE,
)
PROVED_KINDS = {"theorem", "lemma"}


def loc_by_kind(raw: str) -> dict:
    """Attribute each line of code to the declaration it belongs to.

    Attribution runs from a declaration's start to the next declaration's start, so structural lines that sit between
    declarations (`end`, `namespace`) fall to the preceding declaration. That slightly over-attributes to whoever is last
    in a file; it never miscounts the total, which stays exactly `count_text(...)[0]`.
    """
    code = strip_comments(raw)
    lines = code.splitlines()
    marks: list[tuple[int, str]] = []
    for m in DECL_ANY.finditer(code):
        marks.append((code.count("\n", 0, m.start()), m.group(1)))
    out = {"proved": 0, "data": 0, "other": 0}
    j = -1          # index of the declaration whose span we are in
    k = 0           # next mark to consider
    for i, line in enumerate(lines):
        while k < len(marks) and marks[k][0] <= i:
            j = k
            k += 1
        if not line.strip():
            continue
        if j < 0:
            out["other"] += 1
        elif marks[j][1] in PROVED_KINDS:
            out["proved"] += 1
        else:
            out["data"] += 1
    return out


def strip_comments(text: str) -> str:
    """Remove Lean comments, preserving line structure. Handles nesting and string literals."""
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0            # block-comment nesting depth
    in_str = False
    while i < n:
        c = text[i]
        if depth == 0 and in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:      # escape: copy the next char verbatim
                out.append(text[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if depth == 0:
            if c == '"':
                in_str = True
                out.append(c)
                i += 1
                continue
            if c == "-" and i + 1 < n and text[i + 1] == "-":
                while i < n and text[i] != "\n":   # line comment: drop to end of line
                    i += 1
                continue
            if c == "/" and i + 1 < n and text[i + 1] == "-":
                depth = 1
                i += 2
                continue
            out.append(c)
            i += 1
            continue
        # inside a block comment
        if c == "/" and i + 1 < n and text[i + 1] == "-":
            depth += 1
            i += 2
            continue
        if c == "-" and i + 1 < n and text[i + 1] == "/":
            depth -= 1
            i += 2
            continue
        if c == "\n":
            out.append("\n")                       # keep line numbering meaningful
        i += 1
    return "".join(out)


def count_text(raw: str) -> tuple[int, int, int]:
    """(lines of code, proved declarations, data declarations) for Lean source `raw`."""
    code = strip_comments(raw)
    loc = sum(1 for line in code.splitlines() if line.strip())
    return loc, len(PROVED_DECL.findall(code)), len(DEF_DECL.findall(code))


SELF_TEST_CASES = [
    # (name, source, expected loc, expected theorems, expected defs)
    ("line comment",              "-- a note\ntheorem a : True := trivial\n", 1, 1, 0),
    ("nested block comment",      "/- outer /- inner -/ outer -/\ntheorem b : True := trivial\n", 1, 1, 0),
    ("doc comment, multi-line",   "/-- docs\n     more docs -/\ntheorem c : True := trivial\n", 1, 1, 0),
    ("comment-only file",         "-- nothing here\n/- nor here -/\n\n", 0, 0, 0),
    ("dashes inside a string",    'def s : String := "-- not a comment"\n', 1, 0, 1),
    ("trailing comment on code",  "theorem e : True := trivial -- note\n", 1, 1, 0),
    ("lemma is a proved decl",    "public lemma f : True := trivial\n", 1, 1, 0),
    ("theorem named in a comment", "-- theorem zzz : True\ntheorem g : True := trivial\n", 1, 1, 0),
    ("indented + attributed",     "namespace X\n  @[simp] public theorem h : True := trivial\nend X\n", 3, 1, 0),
]


SPLIT_CASES = [
    # (name, source, (proved, data, other))
    ("theorem only",    "theorem a : True := trivial\n", (1, 0, 0)),
    ("def only",        "def d : Nat := 0\n", (0, 1, 0)),
    ("preamble then theorem", "import X\nnamespace Y\ntheorem a : True := trivial\n", (1, 0, 2)),
    ("theorem then def", "theorem a : True := trivial\ndef d : Nat := 0\n", (1, 1, 0)),
]


def self_test() -> int:
    bad = 0
    for name, src, loc, thm, dfn in SELF_TEST_CASES:
        got = count_text(src)
        ok = got == (loc, thm, dfn)
        bad += not ok
        print(f"  {'ok  ' if ok else 'FAIL'}  {name}: expected {(loc, thm, dfn)}, got {got}")
    for name, src, want in SPLIT_CASES:
        got = loc_by_kind(src)
        want_d = {"proved": want[0], "data": want[1], "other": want[2]}
        ok = got == want_d
        bad += not ok
        print(f"  {'ok  ' if ok else 'FAIL'}  split/{name}: expected {want_d}, got {got}")
    print(f"self-test: {'PASSED' if bad == 0 else f'{bad} FAILED'}")
    return 1 if bad else 0


def count_file(path: pathlib.Path) -> dict:
    raw = path.read_text(encoding="utf-8", errors="replace")
    loc, theorems, defs = count_text(raw)
    split = loc_by_kind(raw)
    return {
        "path": path,
        "loc": loc,
        "total_lines": len(raw.splitlines()),
        "theorems": theorems,
        "defs": defs,
        "loc_proved": split["proved"],
        "loc_data": split["data"],
        "loc_other": split["other"],
    }


def scan(tree: pathlib.Path) -> list[dict]:
    return [count_file(p) for p in sorted(tree.rglob("*.lean"))] if tree.is_dir() else []


def main() -> int:
    ap = argparse.ArgumentParser(description="count Lean code lines, proved declarations and papers")
    ap.add_argument("--all", action="store_true", help="scan every Lean tree, not just the public library")
    ap.add_argument("--by-file", action="store_true", help="per-file breakdown, largest first")
    ap.add_argument("--self-test", action="store_true",
                    help="verify the comment stripper and the declaration regexes on known cases")
    args = ap.parse_args()

    if args.self_test:
        return self_test()

    trees = [ROOT / "Von", ROOT / "Research"] if args.all else [ROOT / "Von"]
    for extra in ("Scripts",):
        if args.all:
            trees.append(ROOT / extra)

    rows: list[dict] = []
    for t in trees:
        rows.extend(scan(t))
    if not rows:
        print("census: no Lean files found", file=sys.stderr)
        return 1

    papers = sorted(p for p in (ROOT / "Papers").glob("VON-P-*.md"))
    index = ROOT / "Papers" / "Index.md"
    index_rows = sum(1 for line in index.read_text(encoding="utf-8").splitlines()
                     if re.match(r"^\|\s*[`\[]?VON-P-\d{3}", line)) if index.exists() else 0

    # cross-check against the declaration index: it excludes `private`, so a small excess is expected and is the
    # number of private theorems — reporting the reconciliation is better than reporting a number nobody can check.
    idx = ROOT / "Documentation" / "theorem-index.tsv"
    idx_thm = None
    if idx.exists():
        idx_thm = sum(1 for line in idx.read_text(encoding="utf-8").splitlines()
                      if len(line.split("\t")) > 1 and line.split("\t")[1] == "theorem")

    loc = sum(r["loc"] for r in rows)
    raw = sum(r["total_lines"] for r in rows)
    theorems = sum(r["theorems"] for r in rows)
    defs = sum(r["defs"] for r in rows)

    scope = "Von/ + Research/ + Scripts/" if args.all else "Von/ (public library)"
    print(f"census — {scope}")
    print(f"  files                     : {len(rows)}")
    print(f"  lines (raw)               : {raw}")
    print(f"  lines of code             : {loc}   (blank and comment-only lines excluded)")
    lp = sum(r["loc_proved"] for r in rows)
    ld = sum(r["loc_data"] for r in rows)
    lo = sum(r["loc_other"] for r in rows)
    print(f"    inside theorem/lemma    : {lp}   ({100.0 * lp / loc:.1f}%)")
    print(f"    inside def/structure/…  : {ld}   ({100.0 * ld / loc:.1f}%)")
    print(f"    imports, namespace, other: {lo}   ({100.0 * lo / loc:.1f}%)")
    if lp + ld + lo != loc:
        print(f"    SPLIT DOES NOT RECONCILE: {lp} + {ld} + {lo} != {loc}")
        return 1
    print(f"  comment / blank lines     : {raw - loc}")
    print(f"  theorem + lemma           : {theorems}")
    if idx_thm is not None and not args.all:
        delta = theorems - idx_thm
        note = (f"{delta} not in the index (private, or otherwise excluded)" if delta > 0
                else "consistent with the index" if delta == 0
                else f"COUNTS FEWER THAN THE INDEX BY {-delta} — investigate")
        print(f"    of which indexed         : {idx_thm}   ({note})")
    print(f"  def / abbrev / structure / inductive / instance : {defs}")
    print(f"  papers (Papers/VON-P-*.md): {len(papers)}")
    if index_rows:
        agree = "agrees" if index_rows == len(papers) else "DISAGREES"
        print(f"  Papers/Index.md rows      : {index_rows}   ({agree} with the file count)")

    if args.by_file:
        print("\n  largest files by lines of code:")
        for r in sorted(rows, key=lambda r: -r["loc"])[:15]:
            rel = r["path"].relative_to(ROOT)
            print(f"    {r['loc']:6d} loc  {r['theorems']:4d} thm  {rel}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
