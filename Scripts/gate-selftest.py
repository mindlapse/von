#!/usr/bin/env python3
"""Self-test for the gate's *parsing*, where a check can pass without being able to fail.

Run by the gate itself (`check_selftest`). Why it exists: `VON-C-000424` found the paper-citation check
capturing `Von\\.(\\w+)` — one identifier component — so every namespaced citation was truncated to its
namespace and the check was vacuous for `Von.LevelFamily.*`, which is where most of this library's results
live. It passed for months without being able to fail, and a passing gate is exactly what does *not*
attract attention.

A check that passes is only evidence if the check can fail. These assertions pin the parsing behaviour and,
more importantly, pin the *regression*: each one names the defect it would catch.

No Lean, no build — this runs in milliseconds, which is why it can sit inside the gate.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from gate import audited_names, citation_gap, cited_names  # noqa: E402


def _expect(name: str, got, want) -> bool:
    if got == want:
        return True
    print(f"      self-test FAILED: {name}: got {got!r}, expected {want!r}")
    return False


def main() -> int:
    good = True

    # 1. A namespaced citation must come back whole. Regression guard for `VON-C-000424`: the old
    #    `Von\\.(\\w+)` returned `LevelFamily` here, so the declaration was never checked.
    good &= _expect(
        "namespaced citation is not truncated",
        cited_names("see `Von.LevelFamily.total_eq_levelFull_iff` for the proof"),
        {"LevelFamily.total_eq_levelFull_iff"},
    )

    # 2. A bare citation still parses.
    good &= _expect(
        "bare citation parses",
        cited_names("`Von.edgeSum` and `Von.edgeSum_enc`"),
        {"edgeSum", "edgeSum_enc"},
    )

    # 3. Several citations on one line, mixed shapes.
    good &= _expect(
        "mixed citations",
        cited_names("`Von.a` `Von.Ns.b_c.d` `Von.e2`"),
        {"a", "Ns.b_c.d", "e2"},
    )

    # 4. Audit extraction keeps dots, including multi-level namespaces.
    good &= _expect(
        "audit extraction keeps dots",
        audited_names("#print axioms Von.LevelFamily.total_full\n#print axioms Von.edgeSum\n"),
        {"LevelFamily.total_full", "edgeSum"},
    )

    # 5. The gap is computed for a namespaced name that the audit lacks — the case the old regex missed
    #    entirely, because the truncated name `LevelFamily` was not in the audit either, but the check
    #    compared the wrong string and would have reported nothing once `LevelFamily` itself appeared.
    audited = audited_names("#print axioms Von.LevelFamily.other\n#print axioms Von.edgeSum\n")
    good &= _expect(
        "unaudited namespaced declaration is a gap",
        citation_gap({"LevelFamily.other", "LevelFamily.missing"}, audited),
        {"LevelFamily.missing"},
    )

    # 6. A name outside Von's own namespaces is not the gate's business (module paths, Mathlib prose).
    good &= _expect(
        "foreign namespaces are not checked",
        citation_gap({"SetTheory.Ackermann", "IsIso.symm", "LinearAlgebra.WalkMatrix"}, audited),
        set(),
    )

    # 7. An entirely unaudited bare name is still a gap: the check must not have traded one blind spot
    #    for another by ignoring everything undotted.
    good &= _expect(
        "unaudited bare name is a gap",
        citation_gap({"nope"}, audited),
        {"nope"},
    )

    if good:
        print("ok    gate self-test: citation parsing is checked, and each assertion names the defect it catches")
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
