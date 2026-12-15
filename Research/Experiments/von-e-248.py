"""von-e-248 — is the equality case of Newton's inequality always the uniform family?

QUESTION. `newton_two_three_eq_iff` (VON-C-000538) proves that at `h = 3`, `k = 2` equality holds exactly when the three
weights are equal. Newton's inequalities are classically sharp at the uniform family; the question here is whether that is
the *only* equality case at other `(h, k)`, on a finite exhaustive population.

CLAIM TESTED. For every family of `h` positive integer weights with `2 ≤ h ≤ 5`, `k ∈ {1, 2}`, Newton's inequality holds,
and it holds with equality **iff** all weights are equal.

Newton at index `k`, length `h`, is   (e_k / C(h,k))²  ≥  (e_{k−1} / C(h,k−1)) · (e_{k+1} / C(h,k+1)).

METHOD. Exhaustive over weights in `1..MAXW` at each `h`; exact rational arithmetic (no floats — `2.002` splitting into
`002` has cost this workspace before). Also records the minimum ratio `LHS/RHS`, which measures how loose the inequality is
away from the uniform family.

Determinism: pure enumeration, no seeds, no randomness. Stdout is the summary only; the sibling JSON carries the counts.
Runtime: a few seconds at MAXW = 8, h ≤ 5.
"""
import itertools
import json
import math
import pathlib
from fractions import Fraction
from math import comb

MAXW = 8
HS = (2, 3, 4, 5)
KS = (1, 2)


def esymm(ws, r):
    return sum(math.prod(c) for c in itertools.combinations(ws, r))


def check(ws, k):
    h = len(ws)
    if not (1 <= k <= h - 1):
        return None
    ek, ek1, ek2 = esymm(ws, k), esymm(ws, k - 1), esymm(ws, k + 1)
    lhs = Fraction(ek, comb(h, k)) ** 2
    rhs = Fraction(ek1, comb(h, k - 1)) * Fraction(ek2, comb(h, k + 1))
    if rhs == 0:
        return None
    return lhs, rhs, lhs / rhs


def main():
    out = {"max_weight": MAXW, "lengths": list(HS), "indices": list(KS), "cells": []}
    total_violations = 0
    total_equality = 0
    nonuniform_equality = []
    for h in HS:
        for k in KS:
            fams = eq = viol = 0
            lo, lo_fam = None, None
            for ws in itertools.product(range(1, MAXW + 1), repeat=h):
                r = check(ws, k)
                if r is None:
                    continue
                lhs, rhs, ratio = r
                fams += 1
                if lhs < rhs:
                    viol += 1
                    continue
                if lhs == rhs:
                    eq += 1
                    if len(set(ws)) != 1:
                        nonuniform_equality.append({"h": h, "k": k, "ws": list(ws)})
                if lo is None or ratio < lo:
                    lo, lo_fam = ratio, list(ws)
            out["cells"].append({
                "h": h, "k": k, "families": fams, "equality": eq,
                "violations": viol, "min_ratio": str(lo) if lo is not None else None,
                "min_ratio_family": lo_fam,
            })
            total_violations += viol
            total_equality += eq
    out["total_families"] = sum(c["families"] for c in out["cells"])
    out["total_equality"] = total_equality
    out["total_violations"] = total_violations
    out["nonuniform_equality"] = nonuniform_equality[:20]
    out["nonuniform_equality_count"] = len(nonuniform_equality)
    out["verdict"] = ("holds everywhere; equality iff uniform"
                      if total_violations == 0 and not nonuniform_equality
                      else "COUNTEREXAMPLE OR EXTRA EQUALITY CASE")

    print(f"von-e-248: Newton equality structure, weights 1..{MAXW}, h in {HS}, k in {KS}")
    print(f"  families checked           : {out['total_families']}")
    print(f"  inequality violations      : {total_violations}")
    print(f"  equality cases             : {total_equality}")
    print(f"  non-uniform equality cases : {len(nonuniform_equality)}")
    for c in out["cells"]:
        print(f"  h={c['h']} k={c['k']}: {c['families']:6d} families, {c['equality']:4d} equality, "
              f"{c['violations']} violations, min ratio {c['min_ratio']} at {c['min_ratio_family']}")
    print(f"  VERDICT: {out['verdict']}")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
