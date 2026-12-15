#!/usr/bin/env python3
"""Claim-coverage audit: does every claim of openness name a record that can refute it?

The dual of `open-claims-audit.py`, and it exists because that audit has had three escapes in one direction.

`open-claims-audit.py` catches **overclaims**: prose naming a declaration that exists while claiming openness. It can only do that
where the prose names a *declaration*, because that is what it resolves. `RESEARCH_FRONTIER.md`'s toolset tables instead describe
lemmas by their **formula** -- `Σ_a mShape(λ∖a) i b = (n−i−b)·mShape λ i b`, not `mShape_sum_erase` -- so a row saying
"general open" has no identifier for that audit to resolve against, and it passes silently.

Three instances of the resulting drift:

  VON-C-000596  a record said `esymmSub_fourth_eq` was open after it was proved
  VON-C-000618  the §F352 table said four lemmas "need `m_μ`" after `mShape` landed
  VON-C-000633  the same table said lemma 2 "proved at `i=0`" and lemma 3 "open" when both were proved in general *and over a ring*,
                and lemma 5 "needs its own product-side definition" when it is expressible

**Every one of those rows was a frontier table row containing an openness word and naming no conjecture record.** That is the single
invariant this audit enforces, and it is deliberately the narrowest one that covers all three:

    an openness claim in RESEARCH_FRONTIER.md must name a VON-C record, so that one step refutes it or confirms it.

It does *not* try to decide whether the claim is true -- §18's frontier is prose and the register is prose, and a check that guessed at
correspondence between a formula and a record would be noisier than the defect it hunts. It enforces that the correspondence is
*written down*, which is what was missing.

Not scanned, on purpose: `Papers/` (papers legitimately pose open questions with no record behind them, and §15's obligations are
about citing declarations, which `open-claims-audit.py` already covers) and `Papers/Index.md` (an index, not a claim table).

A crash must not look like a flag: exit 2 is infrastructure, exit 1 is a finding.
"""
import re
import sys
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
FRONTIER = ROOT / "RESEARCH_FRONTIER.md"

# Rows that legitimately claim openness without a record (each needs a reason).
ALLOW: dict[str, str] = {
    "repeated rank ⟹ `nullity ≥ 2`": "predates the register convention; the open question has no record and is not tied to a declaration",
    "exactness open for `r ≥ 2`": "predates the register convention; a parameter-range question, not a lemma",
    "| ≥ 2 | open |": "a parameter-range status table in §F241's section, not a lemma; the openness is about a family of `n`, with no declaration to record",
}

# Strong claims of absence only. "needs" is excluded: it is used for hypotheses and dependencies
# ("needs `f ⊆ S × T`") far more often than for openness, and including it flooded the first draft.
OPEN = re.compile(
    r"\b(open|unproved|not proved|unresolved|no proof|not in Lean)\b"
    # Specific absence phrases. "needs its own" is included and bare "needs" is not: the latter is used for
    # hypotheses and dependencies far more often than for openness, and including it flooded the first draft.
    r"|\bno route\b|\bneeds its own\b|\bhas no\b|\bnot expressible\b",
    re.IGNORECASE,
)
# The frontier cites records in short form (`-000627`) as well as long (`VON-C-000627`).
RECORD = re.compile(r"(?:VON-C-|-)(\d{6})(?![\w])")
ROW = re.compile(r"^\s*\|(.+)\|\s*$")


def scan() -> tuple[int, list[str]]:
    if not FRONTIER.exists():
        return 0, []
    openness_rows = 0
    flags: list[str] = []
    for lineno, line in enumerate(FRONTIER.read_text(encoding="utf-8").splitlines(), 1):
        m = ROW.match(line)
        if not m:
            continue
        cells = [c.strip() for c in m.group(1).split("|")]
        if len(cells) < 2 or all(set(c) <= set("-: ") for c in cells):
            continue
        # a header row is not a claim
        if any(c.lower() == "lemma" for c in cells) or any(c.lower() == "state" for c in cells):
            continue
        if not OPEN.search(line):
            continue
        openness_rows += 1
        if RECORD.search(line):
            continue
        flags.append(f"RESEARCH_FRONTIER.md:{lineno}: openness claim names no VON-C record\n    {line.strip()[:170]}")
    return openness_rows, flags


def main() -> int:
    openness_rows, flags = scan()
    kept = [f for f in flags if not any(k in f for k in ALLOW)]
    for f in kept:
        print(f"FLAG  {f}")
    print(f"{openness_rows} frontier table rows claiming openness; {len(kept)} name no record that could refute them")
    return 1 if kept else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:  # noqa: BLE001 - any failure here is infrastructure, not content
        print(f"ERROR the claim-coverage audit could not run: {type(exc).__name__}: {exc}", file=sys.stderr)
        sys.exit(2)
