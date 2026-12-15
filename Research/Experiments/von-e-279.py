#!/usr/bin/env python3
"""Is `sum_psc_subset` non-vacuous, and is its `s ≤ p` hypothesis load-bearing?

Question: `Von.sum_psc_subset` asserts

    Σ_{A ∈ psc p U} Σ_{S ∈ psc s A} f S (A∖S)  =  Σ_{S ∈ psc s U} Σ_{X ∈ psc (p−s) (U∖S)} f S X      (hsp : s ≤ p)

Two things to measure, and the second is the one that matters:

1. **Non-vacuity** on an asymmetric summand. If `f` were symmetric in its two arguments a swapped-index error would cancel, so
   `f S X = 1000·Σ_{x∈S}(x+1) + Σ_{x∈X}(x+1)` is used: a reindexing that exchanged `S` and `X` would show immediately.
2. **Necessity of `s ≤ p`.** `-000636` found a sibling lemma of this family that was FALSE without its cardinality hypothesis, because
   `p − s` truncates. The same mechanism is present here (`|A∖S| = p − s`), so the hypothesis is tested rather than assumed: at `s > p` the
   left side is `0` (no `s`-subset of a `p`-set) while the right side is `f S ∅` over the `s`-subsets of `U`, which is nonzero whenever `s ≤ |U|`.
   A violation is therefore **evidence the hypothesis is needed**, and is counted separately from a defect.

Deterministic, stdlib only. Artefact is a summary, written beside this script.
"""
import itertools
import json
import pathlib


def psc(k: int, items):
    if k > len(items) or k < 0:
        return []
    return [frozenset(c) for c in itertools.combinations(items, k)]


def wsum(S) -> int:
    return sum(x + 1 for x in S)


def f(S, X) -> int:
    """Deliberately asymmetric in its two arguments."""
    return 1000 * wsum(S) + wsum(X)


def lhs(U, s: int, p: int) -> int:
    total = 0
    for A in psc(p, sorted(U)):
        for S in psc(s, sorted(A)):
            total += f(S, A - S)
    return total


def rhs(U, s: int, p: int) -> int:
    total = 0
    for S in psc(s, sorted(U)):
        # Lean's `p - s` is ℕ subtraction and TRUNCATES; Python's is signed.
        # Without `max(0, …)` this harness cannot see the boundary case at all.
        for X in psc(max(0, p - s), sorted(U - S)):
            total += f(S, X)
    return total


def main() -> None:
    checks = 0
    nonzero = 0
    zero = 0
    fail = 0
    failures = []
    extremal = None
    # the s > p probe
    beyond = 0
    beyond_violations = 0
    beyond_examples = []

    for h in range(2, 7):
        U = set(range(h))
        for p in range(0, h + 2):
            for s in range(0, p + 1):
                checks += 1
                l, r = lhs(U, s, p), rhs(U, s, p)
                if l != r:
                    fail += 1
                    if len(failures) < 6:
                        failures.append({"h": h, "s": s, "p": p, "lhs": l, "rhs": r})
                    continue
                if l == 0:
                    zero += 1
                else:
                    nonzero += 1
                    if extremal is None or l > extremal["lhs"]:
                        extremal = {"h": h, "s": s, "p": p, "lhs": l,
                                    "identity": "p-subsets of U with an s-subset of each"}
            # s > p: hypothesis violated on purpose
            for s in range(p + 1, h + 1):
                beyond += 1
                if lhs(U, s, p) != rhs(U, s, p):
                    beyond_violations += 1
                    if len(beyond_examples) < 4:
                        _h, _s, _p = h, s, p
                        beyond_examples.append(
                            {"h": _h, "s": _s, "p": _p, "lhs": lhs(U, _s, _p), "rhs": rhs(U, _s, _p)})

    out = {
        "experiment": "von-e-279",
        "question": "is sum_psc_subset non-vacuous, and is s <= p load-bearing?",
        "declaration": "Von.sum_psc_subset",
        "summand": "f S X = 1000*sum(x+1 for x in S) + sum(x+1 for x in X)  [asymmetric]",
        "range": {"h": [2, 6], "p": [0, h+1], "s": [0, p]},
        "checks": checks,
        "nonzero": nonzero,
        "zero": zero,
        "failures": fail,
        "failure_samples": failures,
        "extremal_witness": extremal,
        "verdict": "PASS" if fail == 0 else "FAIL",
        "hypothesis_probe": {
            "description": "same identity evaluated at s > p, where the lemma's hypothesis fails",
            "pairs_tested": beyond,
            "violations": beyond_violations,
            "reading": ("measured with ℕ TRUNCATION EMULATED (max(0, p-s)): the identity is false at s > p, because p - s "
                        "truncates to 0 on the right while the left side is empty. Without that emulation Python's signed "
                        "subtraction makes both sides 0 and the probe reports a false 'not load-bearing'."),
            "samples": beyond_examples,
        },
    }
    print(f"von-e-279  checks={checks}  nonzero={nonzero}  zero={zero}  fail={fail}")
    if extremal:
        print(f"  largest: h={extremal['h']} s={extremal['s']} p={extremal['p']} -> {extremal['lhs']}")
    for f_ in failures:
        print(f"  FAIL {f_}")
    print(f"  hypothesis probe: s>p pairs={beyond}  violations={beyond_violations}"
          f"  -> s <= p is {'LOAD-BEARING' if beyond_violations else 'NOT load-bearing'}")
    for b in beyond_examples:
        print(f"    e.g. {b}")
    print(f"  verdict: {out['verdict']}")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
