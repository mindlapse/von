#!/usr/bin/env python3
"""Verification gate for the Von public library.

Run from anywhere:  python3 Scripts/gate.py

Checks, in order:

1. `lake build` succeeds (this builds only the public library, since `defaultTargets = ["Von"]`).
2. No file under `Von/` imports the research workspace.
3. No `sorry` / `admit` token appears in code (comments and docstrings are stripped first).
4. Every declaration listed in `Scripts/AxiomAudit.lean` depends only on the permitted axioms
   `propext`, `Classical.choice`, `Quot.sound`, and the audit actually produced output.

Exit code 0 means all four hold; 1 means at least one failed, and the failures are printed.

Why a script and not a Makefile target: the checks are cheap, the failure messages matter, and
CI-style environments usually already have python3.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIB_DIRS = [ROOT / "Von"]
LIB_ROOT_FILE = ROOT / "Von.lean"


def fail(msg: str) -> None:
    print(f"FAIL  {msg}")


def ok(msg: str) -> None:
    print(f"ok    {msg}")


def lean_sources() -> list[Path]:
    files: list[Path] = []
    for d in LIB_DIRS:
        files.extend(sorted(d.rglob("*.lean")))
    if LIB_ROOT_FILE.exists():
        files.append(LIB_ROOT_FILE)
    return files


def strip_comments(src: str) -> str:
    """Remove Lean block comments (nested) and line comments, preserving line structure."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        two = src[i : i + 2]
        if depth == 0 and src.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if src.startswith("-/", i):
                depth -= 1
                i += 2
                continue
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if two == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def check_build() -> bool:
    r = subprocess.run(["lake", "build"], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        fail("lake build")
        print(r.stdout[-4000:])
        print(r.stderr[-4000:])
        return False
    ok("lake build (public library only)")
    return True


def check_no_research_import() -> bool:
    bad = []
    for f in lean_sources():
        for lineno, line in enumerate(f.read_text().splitlines(), 1):
            stripped = line.strip()
            if not stripped.startswith(("import ", "public import ")):
                continue
            if "Research." in stripped or stripped.endswith("Research"):
                bad.append(f"{f.relative_to(ROOT)}:{lineno}: {stripped}")
    if bad:
        fail("public library imports the research workspace")
        for b in bad:
            print("      " + b)
        return False
    ok("no research imports in Von/")
    return True


def check_no_sorry() -> bool:
    pattern = re.compile(r"(?<![A-Za-z0-9_.'])(sorry|admit)(?![A-Za-z0-9_'])")
    bad = []
    for f in lean_sources():
        code = strip_comments(f.read_text())
        for lineno, line in enumerate(code.splitlines(), 1):
            if pattern.search(line):
                bad.append(f"{f.relative_to(ROOT)}:{lineno}: {line.strip()}")
    if bad:
        fail("sorry/admit in the public library")
        for b in bad:
            print("      " + b)
        return False
    ok("no sorry/admit in Von/")
    return True


def check_axioms() -> bool:
    r = subprocess.run(
        ["lake", "env", "lean", "Scripts/AxiomAudit.lean"], cwd=ROOT, capture_output=True, text=True
    )
    text = r.stdout + r.stderr
    if "error" in text:
        fail("axiom audit did not elaborate")
        print(text[-3000:])
        return False
    line_re = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$")
    seen = 0
    bad = []
    for line in text.splitlines():
        m = line_re.match(line.strip())
        if not m:
            continue
        seen += 1
        name, axioms = m.group(1), [a.strip() for a in m.group(2).split(",") if a.strip()]
        extra = [a for a in axioms if a not in PERMITTED_AXIOMS]
        if extra:
            bad.append(f"{name}: {extra}")
    if seen == 0:
        fail("axiom audit produced no results (stale or empty Scripts/AxiomAudit.lean)")
        return False
    if bad:
        fail("declarations depend on non-standard axioms")
        for b in bad:
            print("      " + b)
        return False
    ok(f"axiom audit clean for {seen} declarations")
    return True



def check_paper_citations() -> bool:
    """Every `Von.<name>` cited in Papers/ must appear in the axiom audit.

    The traceability rule says each theorem in a paper names the declaration that establishes it.  That is
    only meaningful if the named declaration is also *verified*: a paper citing a name the audit does not
    cover is claiming more than the gate establishes.  This check makes the rule mechanical.
    """
    audit = ROOT / "Scripts" / "AxiomAudit.lean"
    if not audit.exists():
        fail("Scripts/AxiomAudit.lean missing")
        return False
    audited = set(re.findall(r"#print axioms Von\.(\w+)", audit.read_text()))
    papers = sorted((ROOT / "Papers").glob("VON-P-*.md"))
    if not papers:
        fail("no papers found to check")
        return False
    missing: dict[str, set[str]] = {}
    for paper in papers:
        text = paper.read_text()
        names = set(re.findall(r"Von\.([A-Za-z0-9_]+)", text))
        # module names and prose abbreviations are not declarations
        names.discard("LinearAlgebra")
        names.discard("SetTheory")
        gap = {n for n in names if n not in audited}
        if gap:
            missing[paper.name] = gap
    if missing:
        fail("papers cite declarations the axiom audit does not cover")
        for name, gap in missing.items():
            print(f"      {name}: {', '.join(sorted(gap))}")
        return False
    ok(f"all {len(papers)} papers cite only audited declarations")
    return True


def check_open_claims() -> bool:
    """Prose must not call something open that the library already proves.

    Records are written from an attempt log; the library is the ground truth.  A bound recorded as unproved for four
    iterations while its proof sat in `EdgeCountCode.lean` is the failure this check exists to prevent.
    """
    import subprocess

    # A crash, a signal or a timeout is NOT a content failure: reporting "prose claims something is open" when the
    # audit merely failed to run is the symptom-as-cause mistake this project keeps having to correct.
    try:
        proc = subprocess.run([sys.executable, str(ROOT / "Scripts" / "open-claims-audit.py")],
                              capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        fail("the openness audit did not finish within 600s — rerun it alone (concurrent audits starve it)")
        return False
    tail = [ln for ln in proc.stdout.splitlines() if ln.startswith(("FLAG", "948", "WARN"))]
    for ln in tail:
        print(f"      {ln[:160]}")
    if proc.returncode == 1:
        fail("prose claims something is open that the library proves (see FLAG lines)")
        return False
    if proc.returncode == 2 or proc.returncode < 0:
        fail(f"the openness audit could not run (exit {proc.returncode}); stderr: {(proc.stderr or '')[-240:]}")
        return False
    if proc.returncode != 0:
        fail(f"the openness audit exited {proc.returncode} unexpectedly; stderr: {(proc.stderr or '')[-240:]}")
        return False
    ok("no stale openness claims in prose")
    return True


def check_frontier_refs() -> bool:
    """Every `§F<n>` reference in the frontier must resolve to a section in the same file.

    A section reported as written but refused by the writer leaves a forward reference that no other check can see: the
    build, the axiom audit and the paper citations all pass while the frontier points at nothing (`VON-C-000310`).
    """
    import re

    text = (ROOT / "RESEARCH_FRONTIER.md").read_text(encoding="utf-8")
    defined = set(re.findall(r"^##\s*§?F(\d+)\b", text, flags=re.M))
    refs = set(re.findall(r"§F(\d+)", text))
    missing = sorted(refs - defined, key=int)
    if missing:
        fail("frontier references sections that do not exist: " + ", ".join("§F" + m for m in missing))
        return False
    ok(f"frontier cross-references resolve ({len(refs)} referenced, all present)")
    return True


def check_theorem_index() -> bool:
    """Rebuild the declaration index and fail if two declarations share a statement (`VON-C-000365`).

    A theorem re-derived under a second name is invisible to every other check: the build passes, the axiom audit
    passes, both copies are true, and the papers cite whichever one they were written against.  It is also invisible
    to a grep that filters on declaration keywords, because a signature spanning lines has the name on one line and
    the interesting type fragments on the next (`RankTower.card_le_tower_of_rank_le` was missed exactly that way and
    then re-derived from scratch).  The index joins those lines before matching, so this check can see the duplicate.
    """
    script = ROOT / "Scripts" / "TheoremIndex.py"
    if not script.exists():
        fail("Scripts/TheoremIndex.py missing")
        return False
    build = subprocess.run([sys.executable, str(script), "build"],
                           capture_output=True, text=True, timeout=300, cwd=ROOT)
    if build.returncode != 0:
        fail(f"theorem index build failed: {(build.stderr or '')[-200:]}")
        return False
    dupes = subprocess.run([sys.executable, str(script), "dupes"],
                           capture_output=True, text=True, timeout=300, cwd=ROOT)
    if dupes.returncode != 0:
        fail(f"theorem index dupes check failed: {(dupes.stderr or '')[-200:]}")
        return False
    if "0 duplicate statement group(s)" not in dupes.stdout:
        fail("the library declares the same statement under two names (run Scripts/TheoremIndex.py dupes)")
        return False
    # The stronger, pre-existing instrument: token-similarity over statements.  `TheoremIndex dupes` only catches
    # IDENTICAL text; `statement-duplicates.py` catches near-duplicates (it was written for VON-C-000115/000120 and
    # was never in the gate, which is why a re-derived theorem still got through).  Its FAIL threshold must stay 0.
    dup = ROOT / "Scripts" / "statement-duplicates.py"
    if dup.exists():
        strong = subprocess.run([sys.executable, str(dup)], capture_output=True, text=True, timeout=300, cwd=ROOT)
        if strong.returncode != 0:
            fail("near-duplicate statements at the FAIL threshold (run Scripts/statement-duplicates.py)")
            return False
        m2 = re.search(r"(\d+) strong", strong.stdout)
        if m2 and int(m2.group(1)) != 0:
            fail(f"{m2.group(1)} near-duplicate statement pair(s) at the FAIL threshold")
            return False
    m = re.search(r"indexed (\d+) declarations", build.stdout)
    count = m.group(1) if m else "?"
    ok(f"theorem index rebuilt, no duplicate statements ({count} declarations)")
    return True


def check_instruments_documented() -> bool:
    """Every script in `Scripts/` must appear in `Documentation/instruments.md` (`VON-C-000365`).

    The duplicate-build of `statement-duplicates.py` happened because there was no list to consult.  A cheap check keeps that list complete, so
    the next instrument question starts from the list rather than from a fresh guess.
    """
    doc = ROOT / "Documentation" / "instruments.md"
    if not doc.exists():
        fail("Documentation/instruments.md missing")
        return False
    text = doc.read_text(encoding="utf-8")
    scripts = sorted(p.name for p in (ROOT / "Scripts").iterdir() if p.is_file())
    missing = [s for s in scripts if s not in text]
    if missing:
        fail("Scripts/ files not described in Documentation/instruments.md: " + ", ".join(missing))
        return False
    ok(f"all {len(scripts)} instruments documented")
    return True


def check_experiments_audited() -> bool:
    """Audit a bounded batch of experiments for reproducibility.

    `experiments-audit.py` checks that a script runs, is deterministic across two runs, and emits a valid `.json` artefact — the core property of
    the experimental asset.  The full sweep is far too slow for a gate, which is why it was never run; it now audits only scripts whose source hash
    is not cached, a few per invocation, and reports how many remain.  The gate therefore makes progress every run instead of either blocking for
    minutes or silently claiming coverage.  A timeout here is a genuine finding: that experiment is too slow to be audited at all.
    """
    script = ROOT / "Scripts" / "experiments-audit.py"
    if not script.exists():
        fail("Scripts/experiments-audit.py missing")
        return False
    try:
        r = subprocess.run([sys.executable, str(script), "--max", "2"],
                           capture_output=True, text=True, timeout=240, cwd=ROOT)
    except subprocess.TimeoutExpired:
        fail("an experiment took >240s inside the audit; it needs a faster path or a documented exemption")
        return False
    if r.returncode != 0:
        detail = [l for l in r.stdout.splitlines() if l.startswith("FAIL")]
        fail("experiment audit failed: " + ("; ".join(detail[:3]) if detail else r.stdout.strip()[-160:]))
        return False
    last = [l for l in r.stdout.strip().splitlines() if l]
    ok(f"experiments: {last[-1] if last else 'nothing to audit'}")
    return True


def main() -> int:
    results = [check_build(), check_no_research_import(), check_no_sorry(), check_axioms(),
               check_paper_citations(), check_open_claims(), check_frontier_refs(),
               check_theorem_index(), check_instruments_documented(),
               check_experiments_audited()]
    print()
    if all(results):
        print("GATE PASSED")
        return 0
    print("GATE FAILED")
    return 1


if __name__ == "__main__":
    sys.exit(main())