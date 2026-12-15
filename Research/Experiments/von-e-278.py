#!/usr/bin/env python3
"""Is `sum_disjoint_pairs` non-vacuous, and are its zeros all legitimate?

Question: `Von.sum_disjoint_pairs` asserts

    Σ_{A ∈ psc p U} Σ_{B ∈ psc q (U∖A)} (A.prod w)·(B.prod w)  =  C(p+q, p) · esymmSub w (p+q) h,   U = range h

Does that ever say something, or is it true because both sides are usually zero?

Claim tested: it is non-vacuous on a positive range of `(h, p, q)`, and every zero is explained by `p + q > h` — in which case both sides
vanish for the *same* structural reason (no `(p+q)`-subset of a `h`-set, and no disjoint pair of total size `p+q`). A zero at `p + q ≤ h`
would be a defect and is counted as a failure.

`-000622`'s rule: report the split, not the pass count. A zero that cannot be distinguished from a rule that examined nothing is not
evidence of anything.

Deterministic, stdlib only. Artefact is a summary (counts, verdicts, extremal witnesses), written beside this script.
"""
import itertools
import json
import pathlib
from math import comb


def w(x: int) -> int:
    """A strictly positive weight, so no product vanishes for lack of a factor."""
    return 3 + 7 * x + x * x


def prod_w(S) -> int:
    p = 1
    for x in S:
        p *= w(x)
    return p


def psc(k: int, items):
    """k-subsets of `items`."""
    if k > len(items) or k < 0:
        return []
    return [frozenset(c) for c in itertools.combinations(items, k)]


def esymm_sub(r: int, h: int) -> int:
    return sum(prod_w(S) for S in psc(r, range(h)))


def lhs(p: int, q: int, h: int) -> int:
    U = set(range(h))
    total = 0
    for A in psc(p, sorted(U)):
        rest = U - A
        for B in psc(q, sorted(rest)):
            total += prod_w(A) * prod_w(B)
    return total


def main() -> None:
    checks = 0
    nonzero = 0
    zero = 0
    fail = 0
    failures = []
    extremal = None

    for h in range(3, 8):
        for p in range(0, 5):
            for q in range(0, 5):
                checks += 1
                l = lhs(p, q, h)
                r = comb(p + q, p) * esymm_sub(p + q, h)
                if l != r:
                    fail += 1
                    if len(failures) < 6:
                        failures.append(
                            {"h": h, "p": p, "q": q, "lhs": l, "rhs": r,
                             "p_plus_q": p + q, "p_plus_q_gt_h": p + q > h})
                    continue
                if l == 0:
                    zero += 1
                    if p + q <= h:
                        fail += 1
                        failures.append({"h": h, "p": p, "q": q, "lhs": l, "rhs": r,
                                         "unexplained_zero": True})
                else:
                    nonzero += 1
                    if extremal is None or l > extremal["lhs"]:
                        extremal = {"h": h, "p": p, "q": q, "lhs": l, "rhs": r,
                                    "identity": f"{comb(p + q, p)} * e_{p + q}"}

    out = {
        "experiment": "von-e-278",
        "question": "is sum_disjoint_pairs non-vacuous, and are its zeros legitimate?",
        "declaration": "Von.sum_disjoint_pairs",
        "weight": "w x = 3 + 7x + x^2",
        "range": {"h": [3, 7], "p": [0, 4], "q": [0, 4]},
        "checks": checks,
        "nonzero": nonzero,
        "zero": zero,
        "failures": fail,
        "zero_rule": "both sides vanish exactly when p + q > h: no (p+q)-subset of a h-set, and no disjoint pair of total size p+q",
        "unexplained_zeros": [f for f in failures if f.get("unexplained_zero")],
        "failure_samples": failures,
        "extremal_witness": extremal,
        "verdict": "PASS" if fail == 0 else "FAIL",
    }
    print(f"von-e-278  checks={checks}  nonzero={nonzero}  zero={zero}  fail={fail}")
    print(f"  zero rule: {out['zero_rule']}")
    if extremal:
        print(f"  largest: h={extremal['h']} p={extremal['p']} q={extremal['q']} "
              f"-> {extremal['lhs']} = {extremal['identity']}")
    for f in failures:
        print(f"  FAIL {f}")
    print(f"  verdict: {out['verdict']}")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
