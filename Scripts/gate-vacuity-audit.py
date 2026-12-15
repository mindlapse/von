#!/usr/bin/env python3
"""gate-vacuity-audit -- give every gate check a defect it must catch, and see whether it does.

WHY THIS EXISTS. `VON-C-000521` retracted a true theorem's false description and no check saw it. `VON-C-000522` found
the axiom audit covering 1243 of 1288 theorems while reporting "clean". `VON-C-000523` found `expose-audit` reporting zero
findings through a state that contained a live `@[expose]` need, because the need only arises once a def is `public` and
no def had ever been. Three iterations, three checks that were green and wrong. The pattern is not that any one check was
badly written: it is that **a green check is evidence about the state it was run on, and nothing in the repository tests
whether a check can still fail.**

WHAT THIS DOES. For each cheap, file-based check it applies a *minimal defect of the kind that check exists to catch*,
runs only that check, and records whether the check failed. A check that passes on its own defect is vacuous — or, more
often, has an unreachable condition. Then it restores the file and verifies the restoration by hash.

This is a mutation test of the verification apparatus. It answers §F301's question mechanically: *what change would make
this check vacuous, and does it notice?*

WHAT IT DOES NOT COVER, stated because a partial instrument that pretends to be total is the failure being audited:

* `check_build`, `check_experiments_audited` and `check_website` are not mutated — a mutation would cost a full build or
  a 240-experiment sweep. They are reported as NOT TESTED with the reason, not as passing.
* The mutations are minimal and syntactic. A check can catch its mutation and still miss a structural vacuity; this finds
  unreachable conditions, not insufficient ones.
* Restoration is verified by SHA-256 against the pre-mutation bytes. If any file fails to restore, the script aborts with
  the backup path rather than continuing.

USAGE.  python3 Scripts/gate-vacuity-audit.py            # audit every cheap check
        python3 Scripts/gate-vacuity-audit.py --only open_claims
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import pathlib
import shutil
import sys
import tempfile
import traceback

ROOT = pathlib.Path(__file__).resolve().parent.parent


def load_gate():
    spec = importlib.util.spec_from_file_location("von_gate", ROOT / "Scripts" / "gate.py")
    if spec is None or spec.loader is None:
        sys.exit("gate-vacuity-audit: cannot load Scripts/gate.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)  # safe: gate.py only runs main() under __main__
    return mod


# (name, file relative to ROOT, text to find, replacement, gate check function, why this is the defect)
MUTATIONS = [
    ("no_sorry", "Von/GraphTheory/CodeLevel.lean",
     "end Von",
     "public theorem gate_vacuity_probe : True := by sorry\n\nend Von",
     "check_no_sorry", "a `sorry` in the public library"),
    ("no_research_import", "Von/GraphTheory/CodeLevel.lean",
     "end Von",
     "end Von\n\nimport VonResearch",
     "check_no_research_import", "the public library importing the research workspace"),
    ("auto_implicit", "Von/SetTheory/EdgeCountCode.lean",
     "set_option autoImplicit false",
     "set_option autoImplicit true",
     "check_auto_implicit", "a public module that stopped disabling autoImplicit"),
    ("paper_citations", "Papers/VON-P-020-code-layer-plateau.md",
     "Von.codeFamily_chainCount",
     "Von.codeFamily_chainCount_gate_vacuity_probe",
     "check_paper_citations", "a paper citing a declaration that does not exist"),
    ("open_claims", "Research/Conjectures/VON-C-000520.md",
     "**Status:",
     "`Von.shareRises` is open.\n\n**Status:",
     "check_open_claims", "prose calling something open that the library proves"),
    ("frontier_refs", "RESEARCH_FRONTIER.md",
     "## §F300",
     "See §F999 for the missing section.\n\n## §F300",
     "check_frontier_refs", "a frontier cross-reference to a section that does not exist"),
    ("instruments_documented", "Scripts/gate-vacuity-probe-undocumented.py",
     None,
     '#!/usr/bin/env python3\n"""An undocumented instrument."""\n',
     "check_instruments_documented", "a script in Scripts/ with no row in Documentation/instruments.md"),
    ("axiom_coverage", "Scripts/AxiomAudit.lean",
     "#print axioms Von.ladder_top_rung_le\n",
     "",
     "check_axioms", "an indexed theorem deleted from the axiom audit (the -000522 gap)"),
    ("statement_numerals", "Research/Conjectures/VON-C-000429.md",
     "6,870 against 47,640",
     "6,871 against 47,640",
     "check_statement_audit",
     "a record stating a measurement its cited artefact does not contain (the -000521 description class, arithmetic)"),
    ("theorem_index", "Von/GraphTheory/CodeLevel.lean",
     "end Von",
     "public theorem ladder_top_rung_le_dup (h : ℕ) (hh : 2 ≤ h) :\n"
     "    esymmSub ladderWeight h h ≤ esymmSub ladderWeight (h - 1) h := ladder_top_rung_le h hh\n\nend Von",
     "check_theorem_index", "a duplicate statement in the index"),
]

NOT_TESTED = [
    ("check_build", "a mutation costs a full 18,390-job build"),
    ("check_experiments_audited", "a mutation costs a 240-experiment sweep"),
    ("check_website", "covered indirectly by check_theorem_index, which the same mutation exercises"),
    ("check_expose", "every available mutation needs a build to manifest; the trap is compile-time, not textual"),
    ("check_statement_audit's wording rules", "advisory by ratchet; the numeral rule above is mutated, the wording rules are not"),
    ("check_selftest", "tests the citation parser directly; its own mutation is the case list it already asserts on"),
]


def sha(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_one(gate, name, relpath, old, new, fn_name, why, backup_dir) -> tuple[str, str, str]:
    path = ROOT / relpath
    fn = getattr(gate, fn_name)
    created = old is None
    if created:
        path.parent.mkdir(parents=True, exist_ok=True)
        original = None
    else:
        original = path.read_bytes()
        bak = backup_dir / (str(abs(hash(relpath))) + "-" + path.name + ".bak")
        shutil.copy2(path, bak)
        text = original.decode()
        if old not in text:
            return (name, "INCONCLUSIVE", f"mutation anchor {old!r} not found in {relpath}")  # type: ignore[return-value]
        path.write_bytes(text.replace(old, new, 1).encode())
    try:
        if created:
            path.write_bytes(new.encode())
        verdict = fn()
    except Exception:
        traceback.print_exc()
        verdict = False
    finally:
        if created:
            path.unlink(missing_ok=True)
        else:
            path.write_bytes(original)
            if sha(path) != sha(bak):
                sys.exit(f"ABORT: {relpath} did not restore cleanly; backup in {backup_dir}")
    if verdict is False:
        return (name, "caught", why)
    return (name, "NOT CAUGHT", why)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default=None, help="audit a single check by name (full name, not a prefix)")
    args = ap.parse_args()

    gate = load_gate()
    selected = [m for m in MUTATIONS if args.only is None or m[0] == args.only]
    if args.only is not None and not selected:
        print(f"gate-vacuity-audit: no mutation named {args.only!r}", file=sys.stderr)
        return 2

    backup_dir = pathlib.Path(tempfile.mkdtemp(prefix="von-gate-backup-"))
    # A mutation that a check *rebuilds* leaves the generated file changed even after the source is restored:
    # `check_theorem_index` rewrites Documentation/theorem-index.tsv. Snapshot every generated file the checks write and
    # put them back at the end, or this audit would leave the repository less correct than it found it.
    generated = [ROOT / "Documentation" / "theorem-index.tsv"]
    gen_backup = {}
    for g in generated:
        if g.exists():
            gen_backup[g] = g.read_bytes()
    results = []
    try:
        for name, relpath, old, new, fn_name, why in selected:
            _, status, detail = run_one(gate, name, relpath, old, new, fn_name, why, backup_dir)
            results.append((name, status, detail))
            print(f"  {status:12s} {name:24s} {detail}")
    finally:
        for g, data in gen_backup.items():
            g.write_bytes(data)

    print()
    caught = sum(1 for _, s, _ in results if s == "caught")
    missed = [n for n, s, _ in results if s == "NOT CAUGHT"]
    print(f"gate vacuity audit: {caught}/{len(results)} checks catch a defect of their own kind")
    if missed:
        print(f"  vacuous or unreachable: {', '.join(missed)}")
    print("  not tested (see docstring for why):")
    for name, why in NOT_TESTED:
        print(f"    {name:28s} {why}")
    shutil.rmtree(backup_dir, ignore_errors=True)
    return 0 if not missed else 1


if __name__ == "__main__":
    sys.exit(main())
