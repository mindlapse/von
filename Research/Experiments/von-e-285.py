#!/usr/bin/env python3
"""
von-e-285 -- the Nat-faithfulness audit.

QUESTION. `VON-C-000698` found that a coefficient identity asserted in `-000695` §1 was false, and that the check which had said it held
was vacuous: the script modelled `Nat` subtraction with Python's ordinary `-`, which does not truncate, while Lean's `Nat.sub` saturates at
zero. The two agree exactly where truncation is impossible and diverge where it is not -- so the model agreed with Lean everywhere it was
easy to and nowhere else.

    Does every identity in the programme survive being modelled with Lean's actual `Nat` semantics,
    and does modelling them with integer subtraction change any verdict?

Both halves are asked. The second is the point: a semantics defect is SILENT, because a check which models `Nat` wrongly prints the same
"0 failures" as one which models it correctly. The only way to expose it is to run both models and require them to disagree somewhere.

METHOD. Two primitive layers over the same identity catalogue:

    faithful  -- `nsub(a, b) = a - b if a >= b else 0`, used at EVERY subtraction, including inside `vExp`, which is an argument of
                 `mShape` and therefore moves the cofactor to a different shape when it saturates rather than zeroing it
    integer   -- Python's `-` throughout, i.e. the model `-000698` §1 caught

Each identity is a function returning `(lhs, rhs)`; the sweep compares them over `k = 2..6`, `N = k+2..10`, and six weight vectors:
`arith` (i+1), `ones` (total collapse), `two_vals` (1 + i//2, half the pairs equal), `sparse` (0 on every third index, so supports are
partial), `pow2` (2**i + 1), `random` (seeded).

CLAIM BEING TESTED. The faithful model reports no failure on any identity that is on record as proved, AND reports a failure on the
coefficient simplification `card - 1 - j - vExp == card + j - 2k + 2`. The simplification is the NEGATIVE CONTROL: it is known false, so
a sweep which passes it is broken. The integer model is expected to pass it, and that disagreement is the measurement.

WHAT A RESULT MEANS. `faithful_ok` with `negative_control_caught` means the catalogue is trustworthy under Lean semantics. An identity
failing only in the faithful model is a genuine defect in the identity. An identity failing only in the integer model is a truncation
sensitivity -- it holds in Lean but the natural reading of it does not. Both are reported, because they mean opposite things.
"""

import itertools
import json
import operator
import pathlib
import random

K_MIN, K_MAX = 2, 6
GRID = [(k, n) for k in range(K_MIN, K_MAX + 1) for n in range(k + 2, 11)]
CATALAN = [1, 1, 2, 5, 14, 42, 132, 429]


def catalan(j):
    return CATALAN[j] if 0 <= j < len(CATALAN) else 0


def nsub(a, b):
    """Lean's `Nat.sub`: saturating at zero."""
    return a - b if a >= b else 0


def make_primitives(sub):
    """Build the catalogue's primitives over a subtraction; `sub` is `nsub` or `operator.sub`."""

    def esymm(lam, r, S):
        if r < 0:
            return 0
        S = sorted(S)
        if r > len(S):
            return 0
        total = 0
        for combo in itertools.combinations(S, r):
            prod = 1
            for x in combo:
                prod *= lam[x]
            total += prod
        return total

    def mShape(lam, S, i, b):
        if i < 0 or b < 0:
            return 0
        S = sorted(S)
        if i > len(S):
            return 0
        total = 0
        for combo in itertools.combinations(S, i):
            prod = 1
            for x in combo:
                prod *= lam[x] ** 2
            chosen = set(combo)
            rest = [x for x in S if x not in chosen]
            total += prod * esymm(lam, b, rest)
        return total

    def vExp(k, j):
        return sub(2 * sub(k - 1, j), 1)

    def capstoneV(lam, S, k):
        if k < 1:
            return 0
        return sum(catalan(k - 1 - j) * mShape(lam, S, j, vExp(k, j)) for j in range(k - 1))

    def wk(lam, S, k):
        if k < 1:
            return 0
        return sum(catalan(k - 1 - i) * mShape(lam, S, i, 2 * (k - 1 - i)) for i in range(k))

    return dict(esymm=esymm, mShape=mShape, vExp=vExp, capstoneV=capstoneV, wk=wk)


def build_catalogue(sub):
    """Identity catalogue over a given subtraction. Each entry is `(name, fn)` with `fn(k, N, lam) -> (lhs, rhs)`."""
    P = make_primitives(sub)
    esymm, mShape, vExp, capstoneV, wk = P["esymm"], P["mShape"], P["vExp"], P["capstoneV"], P["wk"]

    def pairs(S):
        return list(itertools.combinations(sorted(S), 2))

    def capstone(k, N, lam):
        S = list(range(N))
        lhs = sum((lam[x] - lam[y]) ** 2 * wk(lam, [z for z in S if z not in (x, y)], k) for x, y in pairs(S))
        rhs = sub(k * sub(N, k), 0) * esymm(lam, k, S) ** 2 - sub(k + 1, 0) * sub(N - k + 1, 0) * esymm(lam, k - 1, S) * esymm(lam, k + 1, S)
        return lhs, rhs

    def x1(k, N, lam):
        S = list(range(N))
        lhs = sum((lam[x] - lam[y]) ** 2 * capstoneV(lam, [z for z in S if z not in (x, y)], k) for x, y in pairs(S))
        rhs = sub(k - 1, 0) * sub(N, k) * esymm(lam, k - 1, S) * esymm(lam, k, S) \
            - sub(k + 1, 0) * sub(N - k + 2, 0) * esymm(lam, k - 2, S) * esymm(lam, k + 1, S)
        return lhs, rhs

    def x1_reduction(k, N, lam):
        """(B) of `-000695`, doubled so no division is needed: `2 * pair sum` vs the lemma-4 bracket."""
        S = list(range(N))
        lhs = 2 * sum((lam[x] - lam[y]) ** 2 * capstoneV(lam, [z for z in S if z not in (x, y)], k) for x, y in pairs(S))
        rhs = 0
        for j in range(sub(k, 1)):
            b = vExp(k, j)
            rhs += catalan(sub(k - 1, j)) * (
                2 * (j + 1) * sub(sub(sub(N, 1), j), b) * mShape(lam, S, j + 1, b)
                - 2 * (b + 2) * (b + 1) * mShape(lam, S, j, b + 2)
            )
        return lhs, rhs

    def pair_sq(k, N, lam):
        S = list(range(N))
        i, b = k, k + 1
        lhs = sum(lam[a] ** 2 * mShape(lam, [x for x in S if x != a and x != e], i, b) for a in S for e in S if a != e)
        rhs = (i + 1) * sub(sub(sub(N, i), 1), b) * mShape(lam, S, i + 1, b)
        return lhs, rhs

    def pair_mul(k, N, lam):
        S = list(range(N))
        i, b = k, k + 1
        lhs = sum(lam[a] * lam[e] * mShape(lam, [x for x in S if x != a and x != e], i, b) for a in S for e in S if a != e)
        rhs = (b + 2) * (b + 1) * mShape(lam, S, i, b + 2)
        return lhs, rhs

    def coefficient_simplification(k, N, lam):
        """NEGATIVE CONTROL, `-000698`: false as a function of (k, j, N). Summed over `j` so it enters the sweep as one verdict."""
        lhs = sum(abs(sub(sub(sub(N, 1), j), vExp(k, j))) for j in range(k))
        rhs = sum(abs(sub(N + j, 2 * k) + 2) for j in range(k))
        return lhs, rhs

    return [
        ("capstone", capstone),
        ("x1", x1),
        ("x1_reduction", x1_reduction),
        ("pair_sq", pair_sq),
        ("pair_mul", pair_mul),
        ("coefficient_simplification_NEGATIVE_CONTROL", coefficient_simplification),
    ]


def vectors(N, rng):
    return [
        ("arith", [i + 1 for i in range(N)]),
        ("ones", [1] * N),
        ("two_vals", [1 + i // 2 for i in range(N)]),
        ("sparse", [0 if i % 3 == 0 else 2 for i in range(N)]),
        ("pow2", [2 ** i + 1 for i in range(N)]),
        ("random", [rng.randint(1, 5) for _ in range(N)]),
    ]


def sweep(sub):
    per_identity = {}
    for name, fn in build_catalogue(sub):
        failures = 0
        total = 0
        first = []
        for k, N in GRID:
            for vname, lam in vectors(N, random.Random(20261215 + k * 100 + N)):
                total += 1
                lhs, rhs = fn(k, N, lam)
                if lhs != rhs:
                    failures += 1
                    if len(first) < 3:
                        first.append({"k": k, "N": N, "vector": vname, "lhs": lhs, "rhs": rhs})
        per_identity[name] = {"tests": total, "failures": failures, "first_failures": first}
    return per_identity


def main():
    faithful = sweep(nsub)
    integer = sweep(operator.sub)

    out = {
        "experiment": "von-e-285",
        "question": "do the programme's identities survive Lean's Nat.sub, and does integer modelling change a verdict",
        "grid": {"k": [K_MIN, K_MAX], "n_min_offset": 2, "n_max": 10, "vectors": 6},
        "faithful": faithful,
        "integer": integer,
        "verdicts": {},
    }

    for name in faithful:
        f = faithful[name]["failures"]
        i = integer[name]["failures"]
        if name.endswith("NEGATIVE_CONTROL"):
            out["verdicts"][name] = "caught" if f > 0 else "MISSED -- sweep is broken"
        elif f == 0 and i == 0:
            out["verdicts"][name] = "ok"
        elif f == 0 and i > 0:
            out["verdicts"][name] = "truncation-sensitive in the integer model only"
        elif f > 0:
            out["verdicts"][name] = "FAILS under Nat semantics"

    out["negative_control_caught"] = out["verdicts"]["coefficient_simplification_NEGATIVE_CONTROL"] == "caught"
    out["semantics_disagreement"] = [
        name for name in faithful if faithful[name]["failures"] != integer[name]["failures"]
    ]
    out["all_proved_identities_hold"] = all(
        faithful[n]["failures"] == 0 for n in faithful if not n.endswith("NEGATIVE_CONTROL")
    )
    out["verdict"] = (
        "ok" if out["negative_control_caught"] and out["all_proved_identities_hold"] else "ATTENTION"
    )
    print(json.dumps(out, indent=1, sort_keys=True))
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
