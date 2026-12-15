#!/usr/bin/env python3
"""Expose audit: a `public def` whose body is unfolded from another module must be `@[expose]`.

WHY. In the `module` system a `public def` body is opaque to reduction outside its own module. So
`unfold foo`, `rw [foo]`, `simp [foo]` and `decide` on `foo` work *in the file that defines it* and
fail everywhere else, with errors that surface far from the cause (`Expected a definition with an
exposed body`, or an opaque atom in an `omega` goal). This has cost five separate builds here --
`VON-C-000485` (`LevelFamily.chainCount`, `levelLadder`), `-000496` (`refW`/`refW14`), `-000499`
(`topMargin`, `peakStep`). Every one of those failures happened while proving in an *attempt file*,
so attempt files are scanned as users alongside `Von/`.

WHAT IS CHECKED. For every `public def` in `Von/` not covered by `@[expose]`, is the name used as an
unfolding item -- `unfold N`, or `N` as a standalone entry in an `rw`/`simp`/`dsimp` bracket list --
in a file other than the one defining it?

WHAT IS DELIBERATELY NOT CHECKED. A name appearing as a *term* inside a bracket, e.g.
`rw [lemma (s := closure t)]`, is not an unfolding use and must not be reported. The bracket pattern
requires the name to be followed by `,` or `]`, so only list entries match. The first version of this
script lacked that and reported `closure t` -- a false positive of exactly the kind that makes an
instrument untrustworthy.

LIMITS, stated so a clean report is not over-read.
  - Only syntactic unfolding is detected. Reduction that happens implicitly -- `decide` on a term
    containing the def, `rfl` against an equation, reduction inside `norm_num` -- is invisible to a
    text scan. Clean means "no syntactic unfolding across modules", not "no cross-module reduction".
  - `@[expose] public section` is honoured as a region, so defs inside one count as exposed.
  - A name whose def and use are in the same file is not reported -- but that assumption was
    DISPROVED in VON-C-000501: `esymmComp2`'s own `rfl`-stated equation lemmas failed with
    "Not a definitional equality" *in the defining file*, because a `public def` body in a `module`
    file is opaque even locally. So a same-file hit would still be a real defect; this script simply
    cannot see it, because `rfl` is not a syntactic unfolding form. Treat `@[expose]` as required for
    every `public def` that any `rfl`-stated lemma mentions.

SELF-TEST. `--self-test` builds a temporary pair of files that must produce one positive (unexposed
def unfolded elsewhere) and one negative (exposed def, and a def used only as a term), so a clean run
on the repository is evidence rather than an untested zero.

EXIT. 1 if any finding or a failing self-test, 0 otherwise. Read-only on the repository.
"""
import pathlib
import re
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFINITIONS = ROOT / "Von"
USERS = [ROOT / "Von", ROOT / "Research" / "ProofAttempts"]

DEF_RE = re.compile(r"^\s*(?:@\[expose\]\s*)?public\s+(?:noncomputable\s+)?def\s+([A-Za-z_][\w'.]*)")
SECTION_RE = re.compile(r"^\s*(@\[expose\]\s*)?public\s+section\b")
END_RE = re.compile(r"^\s*end\b")


def collect(defs_root):
    """{def name: (defining file, exposed?)} for every public def under `defs_root`."""
    defs = {}
    for path in sorted(defs_root.rglob("*.lean")):
        in_expose_section = False
        pending_expose = False
        for line in path.read_text().split("\n"):
            stripped = line.lstrip()
            if stripped.startswith("@[expose]"):
                pending_expose = True
            m = SECTION_RE.match(line)
            if m:
                in_expose_section = bool(m.group(1))
                continue
            if END_RE.match(line):
                in_expose_section = False
                continue
            m = DEF_RE.match(line)
            if m:
                explicit = stripped.startswith("@[expose]")
                defs[m.group(1)] = (path, explicit or pending_expose or in_expose_section)
                pending_expose = False
    return defs


def unfolding_patterns(name):
    n = re.escape(name)
    return [
        # `unfold a b N c` — N as a bare argument
        re.compile(r"\bunfold\b[^\n]*?(?:^|\s)" + n + r"(?=[\s;,\])]|$)", re.M),
        # N as a standalone list entry inside rw/simp/dsimp brackets: `[a, ← N, b]`
        re.compile(r"\b(?:rw|simp|dsimp)\b[^\n]*[\[,]\s*(?:←\s*)?" + n + r"\s*(?=[,\]])"),
    ]


def uses_of(name, users):
    hits = []
    pats = unfolding_patterns(name)
    for path in users:
        for lp in path.rglob("*.lean"):
            for lineno, line in enumerate(lp.read_text().split("\n"), 1):
                if any(p.search(line) for p in pats):
                    hits.append((lp, lineno, line.strip()))
    return hits


def audit(defs_root, users, root_for_report):
    """Split results by severity: a use in `Von/` breaks the library invariant; a use in an attempt
    file is historical and only informational, since the attempt archive is not built."""
    defs = collect(defs_root)
    unexposed = {n: f for n, (f, ex) in defs.items() if not ex}
    findings, infos = [], []
    for name, defining_file in sorted(unexposed.items()):
        for path, lineno, line in uses_of(name, users):
            if path == defining_file:
                continue
            try:
                in_library = path.relative_to(ROOT).parts[:1] == ("Von",)
            except ValueError:
                in_library = True   # self-test tree: treat as the library
            (findings if in_library else infos).append((name, defining_file, path, lineno, line))
    return defs, unexposed, findings, infos


def self_test():
    """A temporary tree with one true positive and two negatives."""
    with tempfile.TemporaryDirectory() as td:
        base = pathlib.Path(td)
        (base / "Defs.lean").write_text(
            "public def opaqueOne : Nat := 1\n"
            "@[expose] public def exposedOne : Nat := 2\n"
            "public def usedAsTerm : Nat := 3\n")
        (base / "User.lean").write_text(
            "theorem a : opaqueOne = 1 := by rfl\n"
            "theorem b : exposedOne = 2 := by rfl\n"
            "theorem c : usedAsTerm + 1 > 0 := by omega\n"
            "theorem d : True := by\n"
            "  have h := opaqueOne\n"
            "  rw [exposedOne] \n"
            "  trivial\n")
        (base / "Unfolder.lean").write_text(
            "theorem e : opaqueOne = 1 := by unfold opaqueOne; rfl\n")
        defs, unexposed, findings, _ = audit(base, [base], base)
        names = [f[0] for f in findings]
        ok = (names.count("opaqueOne") == 1 and "exposedOne" not in names
              and "usedAsTerm" not in names)
        print(f"self-test: {len(defs)} defs, {len(unexposed)} unexposed, "
              f"findings={names} -> {'PASS' if ok else 'FAIL'}")
        return ok


def main():
    if "--self-test" in sys.argv:
        return 0 if self_test() else 1
    defs, unexposed, findings, infos = audit(DEFINITIONS, USERS, ROOT)
    print(f"expose audit: {len(defs)} public defs, {len(unexposed)} without @[expose]; "
          f"{len(findings)} library findings, {len(infos)} historical attempt-file uses")
    for name, src, path, lineno, line in infos:
        rel = path.relative_to(ROOT)
        print(f"INFO (attempt file, not built)  {rel}:{lineno}: unfolds `{name}`")
    for name, src, path, lineno, line in findings:
        try:
            rel_src, rel = src.relative_to(root), path.relative_to(root)
        except ValueError:
            rel_src, rel = src, path
        print(f"NEEDS @[expose]  {rel}:{lineno}: unfolds `{name}` (defined in {rel_src})")
        print(f"    {line[:110]}")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
