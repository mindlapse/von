#!/usr/bin/env python3
"""
von-e-284 -- the symmetric-function identity audit.

QUESTION. `VON-C-000686` refuted the coefficient formula `VON-C-000604` §3 attached to its `[x^1]` condition, and the refutation cost one
line: with `lambda = (1,...,1)` every `(lambda_a - lambda_b)^2` vanishes, so a pair sum against an `e`-expression **must** vanish too. That
one test found a formula which had been on record and which no other check caught. So the question is:

    Which other identities currently on record fail an adversarial weight vector, and does a cheap sweep find them?

SECOND QUESTION, added after the first sweep. The all-ones vector is a TOTAL collapse, so an identity that is wrong in a way which still
reads `0 = 0` there passes it. Is a PARTIAL collapse -- `two_vals`, where half the pairs have zero difference and half do not -- strictly
more discriminating?

CLAIM BEING TESTED. Every identity in the catalogue below holds for every weight vector, at every `(k, N)` in range. A failure is either a
defect in the identity or a defect in this script, and the two are distinguished by the negative controls at the end.

METHOD. Each identity is a function of the weight list returning `(lhs, rhs)`; the sweep compares them exactly over four weight vectors:

    ones     -- lambda = (1,...,1)         total collapse: every pair difference is zero
    two_vals -- lambda = (1,1,2,2,...)     HALF collapse: a second structural test, since all-ones can mask an error that yields 0 = 0
    sparse   -- lambda with zeros         where mShape truncation (i + b > |S|) actually bites
    arith    -- lambda = (2, 5, 8, ...)    distinct, no repeated differences
    pow2     -- lambda = (2^i + 1)         superincreasing, distinct subset products
    random   -- seeded, reproducible       an independent sample

The all-ones vector is deliberately first: it is the test that found `-000604`'s error, and any identity failing it is refuted outright
rather than merely unproven.

NEGATIVE CONTROLS. `x1_recorded` is the refuted `-000604` §3 form, carried deliberately so that the instrument is shown able to fail --
`VON-C-000634`: a check that can only pass is not a check. If the sweep ever reports `x1_recorded` as holding, the sweep is broken.

OUTPUT. Counts and verdicts only, to von-e-284.json: tests run, failures per identity, and the refuted list. Not a dump.
"""
import json
import pathlib
import random
from itertools import combinations
from math import comb


# ---------- the combinatorial core ----------

def catalan(j):
    return comb(2 * j, j) // (j + 1)


def psc(k, items):
    """k-element subsets of a sorted iterable, as frozensets."""
    if k < 0 or k > len(items):
        return []
    return [frozenset(c) for c in combinations(sorted(items), k)]


class Ctx:
    """A weight vector and its derived set, with the mShape/m/e machinery."""

    def __init__(self, lam):
        self.lam = lam
        self.U = frozenset(range(len(lam)))

    def pw(self, S):
        p = 1
        for x in S:
            p *= self.lam[x]
        return p

    def psq(self, S):
        p = 1
        for x in S:
            p *= self.lam[x] ** 2
        return p

    def mshape(self, S, i, b):
        return sum(self.psq(A) * sum(self.pw(B) for B in psc(b, S - A))
                   for A in psc(i, S))

    def esymm(self, r, S):
        return sum(self.pw(A) for A in psc(r, S))

    def wk(self, S, k):
        return sum(catalan(k - 1 - i) * self.mshape(S, i, 2 * (k - 1 - i)) for i in range(k))

    def vk(self, S, k):
        # `VON-C-000699` §1: `vExp = 2(k-1-i)-1` must stay >= 1, else Lean's `Nat.sub` saturates it to 0
        # and the cofactor moves to a different shape instead of vanishing. `range(k-1)` guarantees it;
        # this assertion makes a future widening of the range fail loudly rather than silently.
        assert all(2 * (k - 1 - i) - 1 >= 1 for i in range(k - 1)), "vExp reached the Nat.sub boundary"
        # range(k-1), exponent 2(k-1-i)-1 >= 1: see VON-C-000683
        return sum(catalan(k - 1 - i) * self.mshape(S, i, 2 * (k - 1 - i) - 1) for i in range(k - 1))

    def pairs(self):
        return list(combinations(sorted(self.U), 2))


# ---------- the catalogue ----------
# each entry: name -> fn(ctx, k, N) -> (lhs, rhs)

def capstone(c, k, N):
    lhs = sum((c.lam[a] - c.lam[b]) ** 2 * c.wk(c.U - frozenset([a, b]), k) for a, b in c.pairs())
    rhs = k * (N - k) * c.esymm(k, c.U) ** 2 - (k + 1) * (N - k + 1) * c.esymm(k - 1, c.U) * c.esymm(k + 1, c.U)
    return lhs, rhs


def x1(c, k, N):
    lhs = sum((c.lam[a] - c.lam[b]) ** 2 * c.vk(c.U - frozenset([a, b]), k) for a, b in c.pairs())
    rhs = (k - 1) * (N - k) * c.esymm(k - 1, c.U) * c.esymm(k, c.U) \
        - (k + 1) * (N - k + 2) * c.esymm(k - 2, c.U) * c.esymm(k + 1, c.U)
    return lhs, rhs


def x1_recorded(c, k, N):
    """VON-C-000604 §3 as recorded -- carried as a NEGATIVE CONTROL. Must fail."""
    lhs = sum((c.lam[a] - c.lam[b]) ** 2 * c.vk(c.U - frozenset([a, b]), k) for a, b in c.pairs())
    rhs = (2 * k * (N - k) - (k + 1) * (N - k + 1)) * c.esymm(k - 1, c.U) * c.esymm(k, c.U) \
        - (k + 1) * (N - k + 1) * c.esymm(k - 2, c.U) * c.esymm(k + 1, c.U)
    return lhs, rhs


def cond_one(c, k, N):
    lhs = sum(c.lam[a] ** 2 * c.wk(c.U - {a}, k) for a in c.U)
    rhs = k * c.esymm(k, c.U) ** 2 - (k + 1) * c.esymm(k - 1, c.U) * c.esymm(k + 1, c.U)
    return lhs, rhs


def cond_two(c, k, N):
    lhs = sum(c.wk(c.U - {a}, k) for a in c.U)
    rhs = sum(catalan(k - 1 - i) * (N - i - 2 * (k - 1 - i)) * c.mshape(c.U, i, 2 * (k - 1 - i))
              for i in range(k))
    return lhs, rhs


def cond_three(c, k, N):
    lhs = sum(c.lam[a] * c.wk(c.U - {a}, k) for a in c.U)
    rhs = sum(catalan(k - 1 - i) * (2 * (k - 1 - i) + 1) * c.mshape(c.U, i, 2 * (k - 1 - i) + 1)
              for i in range(k))
    return lhs, rhs


def lemma_five(c, k, N):
    p, q = k, k + 1
    lhs = c.esymm(p, c.U) * c.esymm(q, c.U)
    rhs = sum(comb(p + q - 2 * s, p - s) * c.mshape(c.U, s, p + q - 2 * s)
              for s in range(min(p, q) + 1))
    return lhs, rhs


def lemma4(c, k, N):
    """`VON-C-000609` §2: the pair lemma, in mShape terms. The crux is `esymmFinR_split` (`-000689`)."""
    i, b = k, k + 1
    lhs = sum((c.lam[a] - c.lam[e]) ** 2 * c.mshape(c.U - frozenset([a, e]), i, b) for a, e in c.pairs())
    rhs = (i + 1) * (N - i - 1 - b) * c.mshape(c.U, i + 1, b) \
        - 2 * comb(b + 2, 2) * c.mshape(c.U, i, b + 2)
    return lhs, rhs


def pair_mul(c, k, N):
    """The lambda_a*lambda_b half of lemma 4: a PAIR counted inside a larger set -- the `esymmFinR_split` shape."""
    i, b = k, k + 1
    lhs = sum(c.lam[a] * c.lam[e] * c.mshape(c.U - frozenset([a, e]), i, b) for a, e in c.pairs())
    rhs = comb(b + 2, 2) * c.mshape(c.U, i, b + 2)
    return lhs, rhs


def pair_sq(c, k, N):
    """The lambda_a^2 half of lemma 4, over ORDERED pairs -- `VON-C-000609` §2 records that the unordered form is false."""
    i, b = k, k + 1
    lhs = sum(c.lam[a] ** 2 * c.mshape(c.U - {a, e}, i, b) for a in c.U for e in c.U if a != e)
    rhs = (i + 1) * (N - i - 1 - b) * c.mshape(c.U, i + 1, b)
    return lhs, rhs


def pair_sq_unordered_NEGATIVE_CONTROL(c, k, N):
    """`VON-C-000609` §2: the lambda_a^2 statement over UNORDERED pairs is asymmetric and must fail."""
    i, b = k, k + 1
    lhs = sum(c.lam[a] ** 2 * c.mshape(c.U - frozenset([a, e]), i, b) for a, e in c.pairs())
    rhs = (i + 1) * (N - i - 1 - b) * c.mshape(c.U, i + 1, b)
    return lhs, rhs


CATALOGUE = {
    "capstone": capstone,
    "x1_fitted": x1,
    "x1_recorded_NEGATIVE_CONTROL": x1_recorded,
    "cond_one": cond_one,
    "cond_two": cond_two,
    "cond_three": cond_three,
    "lemma_five": lemma_five,
    "lemma4": lemma4,
    "pair_mul": pair_mul,
    "pair_sq": pair_sq,
    "pair_sq_unordered_NEGATIVE_CONTROL": pair_sq_unordered_NEGATIVE_CONTROL,
}


# ---------- the weight vectors ----------

def vectors(N, rng):
    """Six weight vectors, ordered from most structural to most generic.

    `ones` collapses every pair difference to zero -- the strongest test, but *too* strong: an identity that is wrong in a way which still yields
    `0 = 0` at total collapse passes it. `two_vals` is the fix: half the pairs have zero difference and half do not, so the left side is
    non-trivial while still probing the `(lambda_a - lambda_b)^2` structure that all-ones saturates. `sparse` puts zeros in the support, which is
    where `mShape`'s truncation `i + b > |S|` actually bites.
    """
    return {
        "ones": [1] * N,
        "two_vals": [1 + i // 2 for i in range(N)],
        "sparse": [0 if i % 3 else 2 for i in range(N)],
        "arith": [3 * i + 2 for i in range(N)],
        "pow2": [2 ** i + 1 for i in range(N)],
        "random": [rng.randrange(1, 50) for _ in range(N)],
    }


def main():
    rng = random.Random(20261215)          # fixed seed: identical output on two runs
    results = {name: {"tests": 0, "failures": 0, "first_failures": [], "by_vector": {}} for name in CATALOGUE}
    all_ones_failures = []

    for k in (2, 3, 4, 5, 6):
        for N in range(k + 2, 11):
            for vname, lam in vectors(N, rng).items():
                c = Ctx(lam)
                for name, fn in CATALOGUE.items():
                    results[name]["tests"] += 1
                    try:
                        lhs, rhs = fn(c, k, N)
                    except Exception as exc:                      # noqa: BLE001
                        results[name]["failures"] += 1
                        if len(results[name]["first_failures"]) < 3:
                            results[name]["first_failures"].append(
                                {"k": k, "N": N, "vector": vname, "error": repr(exc)[:120]})
                        continue
                    if lhs != rhs:
                        results[name]["failures"] += 1
                        bv = results[name]["by_vector"]
                        bv[vname] = bv.get(vname, 0) + 1
                        if vname == "ones":
                            all_ones_failures.append({"identity": name, "k": k, "N": N})
                        if len(results[name]["first_failures"]) < 3:
                            results[name]["first_failures"].append(
                                {"k": k, "N": N, "vector": vname, "lhs": str(lhs), "rhs": str(rhs)})

    # the negative control must fail; everything else in the catalogue must hold
    controls = ["x1_recorded_NEGATIVE_CONTROL", "pair_sq_unordered_NEGATIVE_CONTROL"]
    control_ok = all(results[z]["failures"] > 0 for z in controls)
    survivors = [n for n, r in results.items() if n not in controls and r["failures"] == 0]

    summary = {
        "experiment": "von-e-284",
        "question": "which recorded symmetric-function identities fail an adversarial weight vector",
        "k_range": [2, 6],
        "N_range": "k+2 .. 10",
        "weight_vectors": ["ones", "two_vals", "sparse", "arith", "pow2", "random"],
        "total_tests": sum(r["tests"] for r in results.values()),
        "per_identity": {n: {"tests": r["tests"], "failures": r["failures"],
                             "failures_by_vector": r["by_vector"],
                             "first_failures": r["first_failures"]}
                         for n, r in results.items()},
        "which_vector_discriminates": {n: r["by_vector"] for n, r in results.items() if r["failures"]},
        "identities_holding_at_every_test": survivors,
        "identities_failing": [n for n, r in results.items() if r["failures"] > 0],
        "all_ones_failures": all_ones_failures[:20],
        "negative_control_failed_as_required": control_ok,
        "verdict": ("instrument sound: the refuted `-000604` form fails and every other identity holds"
                    if control_ok and set(survivors) == set(CATALOGUE) - set(controls)
                    else "instrument suspect: see per_identity"),
    }

    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")

    print("von-e-284 -- adversarial identity audit")
    print(f"  {summary['total_tests']} tests over {len(CATALOGUE)} identities, k=2..6, N=k+2..10, 6 weight vectors")
    print()
    for name in sorted(CATALOGUE):
        r = results[name]
        mark = "HOLDS " if r["failures"] == 0 else "FAILS "
        print(f"  {mark} {name:32s} {r['failures']:4d} / {r['tests']:4d} failures")
        if r["failures"] and r["first_failures"]:
            f = r["first_failures"][0]
            if "lhs" in f:
                print(f"         e.g. k={f['k']} N={f['N']} {f['vector']}: lhs={f['lhs']} rhs={f['rhs']}")
    print()
    print(f"  all-ones failures: {len(all_ones_failures)}  "
          f"(identities: {sorted(set(f['identity'] for f in all_ones_failures))})")
    print()
    print("  which vector discriminates (failing identities only):")
    for n, bv in summary["which_vector_discriminates"].items():
        parts = ", ".join(f"{v}={bv[v]}" for v in sorted(bv, key=lambda z: -bv[z]))
        print(f"    {n:32s} {parts}")
    print(f"  negative control failed as required: {control_ok}")
    print(f"  verdict: {summary['verdict']}")
    print(f"  wrote {out}")


if __name__ == "__main__":
    main()
