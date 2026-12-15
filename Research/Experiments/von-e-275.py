"""von-e-275 -- does the pair reindexing hold, and in the form the library can express it?

`#927` needs the two-element analogue of `Von.sum_erase_reindex`. Lemmas 1-3 all move ONE element and use

    sum_{a in s} sum_{T in psc i (s.erase a)} f a T  =  sum_{U in psc (i+1) s} sum_{a in U} f a (U.erase a)

The pair version proposed here avoids an ordering guard by indexing pairs as 2-SUBSETS rather than as `a < c`:

    sum_{P in psc 2 s} sum_{T in psc i (s \\ P)} f P T  =  sum_{U in psc (i+2) s} sum_{P in psc 2 U} f P (U \\ P)

Both sides sum over the same objects: a 2-subset `P` and a disjoint `i`-subset `T`, grouped on the left by `P` and on the right by
`U = P ∪ T`.

**Why check before formalising.** The statement uses `Finset.sdiff` on the left and `U \\ P` on the right, and the two groupings are over
different outer index sets (`psc 2 s` vs `psc (i+2) s`). A mis-stated reindexing is easy to write and hard to see, and `-000577` records
that testing reach before formalising is cheaper than discovering it during a proof. This checks the identity itself, and reports the nonzero
split so it cannot pass by both sides vanishing.

Weights: `f P T` is a deterministic asymmetric function of both arguments, so a term error cannot cancel.
Stdlib only; exact integer arithmetic; identical stdout on two runs.
"""

import json
import pathlib
from itertools import combinations


def psc(items, k):
    return list(combinations(items, k))


def f(P, T):
    """Deterministic and asymmetric in P and T: a term mispairing cannot cancel."""
    v = 1
    for x in P:
        v = v * 5 + (x + 1) * 3
    for x in T:
        v = v * 7 + (x + 1) * 11
    return v + len(P) * 1000 + len(T)


def minus(S, X):
    return tuple(x for x in S if x not in X)


def main():
    n_min, n_max, i_max = 3, 7, 3
    checks = 0
    nonzero = 0
    failures = []
    sample = None
    for n in range(n_min, n_max + 1):
        s = tuple(range(n))
        for i in range(i_max + 1):
            lhs = 0
            for P in psc(s, 2):
                for T in psc(minus(s, P), i):
                    lhs += f(P, T)
            rhs = 0
            for U in psc(s, i + 2):
                for P in psc(U, 2):
                    rhs += f(P, minus(U, P))
            checks += 1
            if lhs != rhs:
                failures.append({"n": n, "i": i, "lhs": lhs, "rhs": rhs})
            elif lhs != 0:
                nonzero += 1
                if sample is None:
                    sample = {"n": n, "i": i, "value": lhs}
    # the i = 0 case should be trivial: psc 2 U is a singleton
    trivial_i0 = []
    for n in range(2, n_max + 1):
        s = tuple(range(n))
        lhs = sum(f(P, ()) for P in psc(s, 2))
        rhs = sum(f(U, minus(U, U)) for U in psc(s, 2))
        trivial_i0.append({"n": n, "agrees": lhs == rhs})
    out = {
        "experiment": "von-e-275",
        "question": "does the pair reindexing hold in the psc-2 (unordered-pair) form?",
        "identity": "sum_{P in psc 2 s} sum_{T in psc i (s\\P)} f P T = sum_{U in psc (i+2) s} sum_{P in psc 2 U} f P (U\\P)",
        "range": {"n": [n_min, n_max], "i": [0, i_max]},
        "checks": checks,
        "failures": failures,
        "nonzero_cases": nonzero,
        "zero_cases": checks - nonzero - len(failures),
        "nonzero_sample": sample,
        "i_zero_cases": trivial_i0,
        "verdict": "PASS" if not failures else "FAIL",
        "note": (
            "At i = 0 both sides collapse to a sum over psc 2 s with psc 2 U a singleton, so the i = 0 cases are a built-in sanity "
            "check that the statement is the right shape rather than merely true. nonzero_cases > 0 shows it is not 0 = 0."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "failures"}, indent=2))
    if failures:
        print("FAILURES:", failures[:5])


if __name__ == "__main__":
    main()
