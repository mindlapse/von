#!/usr/bin/env python3
"""Verification gate for the Von public library.

Run from anywhere:  python3 Scripts/gate.py

Checks, in order:

1. `lake build` succeeds (this builds only the public library, since `defaultTargets = ["Von"]`).
2. No file under `Von/` imports the research workspace.
3. No `sorry` / `admit` token appears in code (comments and docstrings are stripped first).
4. Every declaration listed in `Scripts/AxiomAudit.lean` depends only on the permitted axioms
   `propext`, `Classical.choice`, `Quot.sound`, and the audit actually produced output.
5. Every paper cites only declarations the axiom audit covers.
6. Prose does not call something open that the library already proves.
7. Every `§F<n>` reference in the frontier resolves to a section.
8. The declaration index rebuilds with no duplicate statements.
9. Every script in `Scripts/` is documented in `Documentation/instruments.md`.
10. A bounded batch of experiments runs, deterministically, and emits its artefact.
11. The explainer site (`Website/`) is up to date, link-clean, and cites only indexed declarations.
12. A record's prose does not assert more than the statement of the declaration it names
   (`Scripts/statement-audit.py`, heuristic and gated by ratchet).
13. Every indexed theorem is covered by `Scripts/AxiomAudit.lean` — a coverage assertion, not only a cleanliness one.

`Scripts/gate-vacuity-audit.py` is deliberately NOT a check: it mutates the working tree to prove each check can still
fail, and a gate able to corrupt the tree on interruption is worse than one that cannot. Run it deliberately.

Exit code 0 means all hold; 1 means at least one failed, and the failures are printed.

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
    # COVERAGE, not just a total. The check above says "everything audited is clean"; it says nothing about what was
    # never audited. That distinction hid 45 theorems for hundreds of iterations (`VON-C-000522`): the gate printed
    # "clean for 1243 declarations" while the index listed 1288 theorems, and neither number was ever compared to the
    # other. A count is not a coverage claim.
    index_names = {(p[0] if len(p) > 1 else ""): p[1] for p in
                   (line.split("\t") for line in (ROOT / "Documentation" / "theorem-index.tsv").read_text().splitlines() if line.strip())}
    audited_names = set(re.findall(r"#print axioms ([\w.']+)", (ROOT / "Scripts" / "AxiomAudit.lean").read_text()))
    # suffix, not last component: the index records `HF.mem` for `ZFSet.HF.mem`, so comparing final components alone
    # reports a coverage failure that is not real — the same "which name does the index actually store" mistake made
    # twice already while building this check. (`rsplit(".", i)[-1]` is always the final component; every prefix of the
    # dotted name must be enumerated instead.)
    audited_suffixes: set[str] = set()
    for a in audited_names:
        parts = a.split(".")
        for i in range(len(parts)):
            audited_suffixes.add(".".join(parts[i:]))
    unaudited = sorted(n for n, kind in index_names.items() if kind in ("theorem", "lemma") and n not in audited_suffixes)
    if unaudited:
        fail(f"{len(unaudited)} indexed theorem(s) have no `#print axioms` line — they are not axiom-checked at all")
        for n in unaudited[:10]:
            print(f"      {n}")
        return False
    ok(f"axiom audit clean for {seen} declarations, and every indexed theorem is covered")
    return True



def cited_names(text: str) -> set[str]:
    """Fully qualified (dot-carrying) `Von.<name>` citations in a paper's text.

    Extracted here, at module level, so that `Scripts/gate-selftest.py` can assert on it: the original
    version of this check captured a single identifier component, which silently truncated every namespaced
    citation to its first part and made the check vacuous for `Von.LevelFamily.*` (`VON-C-000424`).
    """
    return set(re.findall(r"Von\.([A-Za-z0-9_.]+)", text))


def audited_names(audit_text: str) -> set[str]:
    """The declaration names `Scripts/AxiomAudit.lean` covers, dots included."""
    return set(re.findall(r"#print axioms Von\.([\w.]+)", audit_text))


def citation_gap(names: set[str], audited: set[str]) -> set[str]:
    """The cited names the audit does not cover.

    A cited name is checked only when it lies in one of *Von's own* namespaces — those the audit itself
    contains as a prefix.  That keeps `Von.<Module>.<Name>` paths and Mathlib-style prose (`IsIso.symm`) out
    of the check without a hand-maintained list, which would rot.
    """
    von_namespaces = {a.split(".")[0] for a in audited if "." in a}
    checked = {n for n in names if "." not in n or n.split(".")[0] in von_namespaces}
    return {n for n in checked if n not in audited}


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
    audited = audited_names(audit.read_text())
    papers = sorted((ROOT / "Papers").glob("VON-P-*.md"))
    if not papers:
        fail("no papers found to check")
        return False
    missing: dict[str, set[str]] = {}
    for paper in papers:
        gap = citation_gap(cited_names(paper.read_text()), audited)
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


def check_website() -> bool:
    """The explainer site must be built, link-clean, and free of invented declarations.

    `Scripts/build-website.py --check` re-renders every page in memory and fails on three classes of
    defect that no other check can see: a stale committed page, a broken internal link, and a page
    citing a `Von.<name>` that the declaration index does not contain.  The last one is the reason
    this is a gate check rather than a convenience: a website is prose about the library, and prose
    drifts from the tree in both directions (`VON-C-000365`).
    """
    script = ROOT / "Scripts" / "build-website.py"
    if not script.exists():
        fail("Scripts/build-website.py missing")
        return False
    try:
        r = subprocess.run([sys.executable, str(script), "--check"],
                           capture_output=True, text=True, timeout=180, cwd=ROOT)
    except subprocess.TimeoutExpired:
        fail("the website build did not finish within 180s")
        return False
    bad = [ln for ln in (r.stdout or "").splitlines() if ln.startswith("FAIL")]
    if r.returncode != 0:
        fail("the explainer site is stale, broken or cites an unindexed declaration "
             "(run python3 Scripts/build-website.py)")
        for ln in bad[:8]:
            print(f"      {ln[:160]}")
        return False
    ok("website: link-clean, up to date, every citation indexed")
    return True


def check_selftest() -> bool:
    """The gate's own parsing must be able to fail.

    A check that passes because it cannot see its subject is worse than a failing one: nothing draws
    attention to it (`VON-C-000424`). `Scripts/gate-selftest.py` pins the citation parsing, including the
    regression that motivated it. Cheap enough to run on every invocation.
    """
    script = ROOT / "Scripts" / "gate-selftest.py"
    if not script.exists():
        fail("Scripts/gate-selftest.py missing")
        return False
    proc = subprocess.run([sys.executable, str(script)], capture_output=True, text=True)
    if proc.returncode != 0:
        fail("gate self-test failed")
        print(proc.stdout.rstrip())
        if proc.stderr.strip():
            print(proc.stderr.rstrip())
        return False
    print(proc.stdout.rstrip())
    return True



def check_auto_implicit() -> bool:
    """Every public module must disable `autoImplicit`.

    `autoImplicit` turns an unknown identifier into a free implicit variable — silently. `VON-C-000437` found a theorem whose docstring, record and
    frontier all described it as being about the code layer's height, while Lean had bound that identifier as a free variable and the theorem quantified
    over *every* height function: true, provable, and about the wrong object. No other check in this gate can see that, because the build, the audit and the
    citations are all consistent with the weaker statement.

    Disabling the option turns that class of failure into a compile error. This check keeps it disabled: a new module without the option is a module where
    the defect can happen again.
    """
    missing = []
    for f in sorted((ROOT / "Von").rglob("*.lean")):
        if "set_option autoImplicit false" not in f.read_text():
            missing.append(str(f.relative_to(ROOT)))
    if missing:
        fail(f"modules without `set_option autoImplicit false`: {missing}")
        return False
    ok(f"every public module disables autoImplicit ({len(list((ROOT / 'Von').rglob('*.lean')))} files)")
    return True


def check_expose() -> bool:
    """A `public def` unfolded from another module must be `@[expose]`.

    In the `module` system a `public def` body is opaque outside its own module, so `unfold`, `rw [f]`,
    `simp [f]` and `decide` on `f` work where `f` is defined and fail everywhere else — with errors
    that surface far from the cause. Five builds were lost to this before the check existed
    (`VON-C-000485`, `-000496`, `-000499`). `Scripts/expose-audit.py` scans for the syntactic form and
    has a `--self-test`, so a clean repository is evidence rather than an untested zero.
    """
    script = ROOT / "Scripts" / "expose-audit.py"
    if not script.exists():
        fail("Scripts/expose-audit.py missing")
        return False
    proc = subprocess.run([sys.executable, str(script)], capture_output=True, text=True)
    first = proc.stdout.split("\n")[0] if proc.stdout else ""
    if proc.returncode != 0:
        fail("a public def is unfolded from another module without @[expose]")
        print(proc.stdout.rstrip())
        return False
    ok(first)
    return True


def check_statement_audit() -> bool:
    """A record's prose must not assert more than its cited declaration's statement delivers.

    `VON-C-000521` retracted a description that had spread into three records, five frontier sections and a paper: a
    theorem about consecutive rungs of a *prefix* was written up as "the peak is at the top of the share". True theorem,
    false sentence. No other check sees this class — `open-claims-audit.py` looks for openness words, `theorem-index` for
    existence, the axiom audit for dependencies — and none compares a sentence to a statement.

    `Scripts/statement-audit.py` compares them by heuristic, so it cannot demand zero findings; it demands no *new* ones.
    The self-test is the hard part of the check: a heuristic whose rules are never exercised on a known case is an
    untested zero, which is the lesson `VON-C-000500` recorded about vacuity checks.
    """
    script = ROOT / "Scripts" / "statement-audit.py"
    if not script.exists():
        fail("Scripts/statement-audit.py missing")
        return False
    st = subprocess.run([sys.executable, str(script), "--self-test"], capture_output=True, text=True)
    if st.returncode != 0:
        fail("statement-audit self-test failed — the rules do not fire on known cases")
        print(st.stdout.rstrip())
        return False
    proc = subprocess.run([sys.executable, str(script)], capture_output=True, text=True)
    if proc.returncode != 0:
        fail("a record's prose asserts more than its declarations' statements support (see above)")
        print(proc.stdout.rstrip())
        return False
    last = [l for l in proc.stdout.split("\n") if l.startswith("statement audit:")]
    if not last:
        fail("statement audit produced no summary line")
        return False
    ok(last[-1].replace("statement audit: ", "statements vs prose: "))
    return True


def check_claim_coverage() -> bool:
    """An openness claim in the frontier must name a record, so one step can refute it.

    The dual of `check_open_claims`. That check resolves *declarations* named in prose, and the frontier's toolset tables describe
    lemmas by their *formula* instead -- so a row saying "general open" has nothing to resolve against and passes silently. That
    escape produced three recorded drifts (VON-C-000596, -000618, -000633). This check enforces only that the correspondence is
    *written down*: it does not try to decide whether the claim is true, because a check that guessed at formula-to-record
    correspondence would be noisier than the defect.
    """
    import subprocess

    try:
        proc = subprocess.run([sys.executable, str(ROOT / "Scripts" / "claim-coverage-audit.py")],
                              capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        fail("the claim-coverage audit did not finish within 600s")
        return False
    for ln in proc.stdout.splitlines():
        if ln.startswith("FLAG"):
            print(f"      {ln[:160]}")
    if proc.returncode == 1:
        fail("a frontier openness claim names no VON-C record, so it cannot be refuted (see FLAG lines)")
        return False
    if proc.returncode != 0:
        fail(f"the claim-coverage audit could not run (exit {proc.returncode}); stderr: {(proc.stderr or '')[-240:]}")
        return False
    last = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    ok(last[-1] if last else "claim coverage: every frontier openness claim names a record")
    return True


def main() -> int:
    results = [check_selftest(), check_build(), check_auto_implicit(), check_expose(), check_no_research_import(), check_no_sorry(), check_axioms(),
               check_paper_citations(), check_open_claims(), check_claim_coverage(), check_frontier_refs(),
               check_theorem_index(), check_instruments_documented(),
               check_experiments_audited(), check_statement_audit(), check_website()]
    print()
    if all(results):
        print("GATE PASSED")
        return 0
    print("GATE FAILED")
    return 1


if __name__ == "__main__":
    sys.exit(main())