#!/usr/bin/env python3
"""von-e-267 — condition (i) reduces to a coefficient identity, with no induction needed.

BACKGROUND. `VON-C-000605` isolated three conditions equivalent to the pair-grouping identity; the key one is

    (i)   Σ_a λ_a² · w_k(λ∖{a})  =  k·e_k² − (k+1)·e_{k−1}e_{k+1} ,

a singleton-complement sum whose right side is independent of `n`. `-000605` §4 proposed proving it by variable
addition, which would need two companion conditions. **That is unnecessary.**

CLAIM TESTED. Substituting `w_k = Σ_i Catalan(k−1−i) m_{2^i 1^{2(k−1−i)}}` and applying the elementary counting identity

    Σ_a λ_a² · m_{2^i 1^b}(λ∖{a})  =  (i+1) · m_{2^{i+1} 1^b}(λ)

— each monomial of `m_{2^{i+1}1^b}` is counted exactly once for each of its `i+1` squared indices — condition (i) becomes a
statement purely about monomial symmetric functions:

    (i')  Σ_{j=1}^{k} j · Catalan(k−j) · m_{2^j 1^{2(k−j)}}(λ)  =  k·e_k² − (k+1)·e_{k−1}e_{k+1} .

Both claims are tested here.

WHY IT MATTERS. (i') is a finite coefficient comparison between two symmetric functions **both supported on partitions with every
part ≤ 2**, so it needs no induction, no variable addition and no companion families. It replaces `-000605`'s proposed induction
with an expansion of `k e_k² − (k+1)e_{k−1}e_{k+1}` in the monomial basis. The `Catalan` coefficients survive the substitution as
`j·Catalan(k−j)` — the `j` factor is new and comes from the counting identity.

EXPECTED. Both hold. The coefficient of `m_{2^j 1^{2(k−j)}}` is `j·Catalan(k−j)`; at `j = k` that is `k`, and at `j = 1` it is
`Catalan(k−1)`.

METHOD. Exact integer arithmetic, random integer weights, stdlib only. Deterministic (fixed seed).

RUNTIME. A few seconds.

ARTEFACT. Per-`k` verdicts for both claims, and the coefficient table.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random

SEED = 606
POINTS = 6


def m_2a1b(comp, a, b):
    """monomial symmetric m_{2^a 1^b}: each distinct monomial exactly once."""
    m = len(comp)
    if a < 0 or b < 0 or a + b > m:
        return 0
    tot = 0
    for A in itertools.combinations(range(m), a):
        rest = [i for i in range(m) if i not in A]
        for B in itertools.combinations(rest, b):
            pr = 1
            for i in A:
                pr *= comp[i] ** 2
            for i in B:
                pr *= comp[i]
            tot += pr
    return tot


def esym(v, j):
    if j < 0 or j > len(v):
        return 0
    tot = 0
    for c in itertools.combinations(v, j):
        pr = 1
        for x in c:
            pr *= x
        tot += pr
    return tot


def catalan(m):
    c = 1
    for i in range(m):
        c = c * 2 * (2 * i + 1) // (i + 2)
    return c


def main() -> int:
    rng = random.Random(SEED)

    # claim 1: the counting identity
    counting = []
    for (i, b) in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]:
        n = i + b + 3
        ok = True
        for _ in range(POINTS):
            lam = [rng.randint(1, 12) for _ in range(n)]
            lhs = sum(lam[a] ** 2 * m_2a1b([lam[t] for t in range(n) if t != a], i, b) for a in range(n))
            ok &= (lhs == (i + 1) * m_2a1b(lam, i + 1, b))
        counting.append({"i": i, "b": b, "n": n, "holds": ok})

    # claim 2: condition (i) in the monomial basis
    cond = []
    for k in range(2, 9):
        n = 2 * k + 1
        ok = True
        for _ in range(POINTS):
            lam = [rng.randint(1, 10) for _ in range(n)]
            lhs = sum(j * catalan(k - j) * m_2a1b(lam, j, 2 * (k - j)) for j in range(1, k + 1))
            rhs = k * esym(lam, k) ** 2 - (k + 1) * esym(lam, k - 1) * esym(lam, k + 1)
            ok &= (lhs == rhs)
        cond.append({"k": k, "holds": ok})

    coeffs = {str(k): [{"j": j, "coefficient": j * catalan(k - j)} for j in range(1, k + 1)] for k in range(2, 8)}

    c1 = all(c["holds"] for c in counting)
    c2 = all(c["holds"] for c in cond)
    artefact = {
        "experiment": "von-e-267",
        "question": "does condition (i) reduce to a monomial-basis coefficient identity with no induction?",
        "counting_identity": "sum_a lam_a^2 * m_{2^i 1^b}(lam minus a) = (i+1) * m_{2^{i+1} 1^b}(lam)",
        "reduced_form": "sum_{j=1..k} j * Catalan(k-j) * m_{2^j 1^{2(k-j)}} = k e_k^2 - (k+1) e_{k-1} e_{k+1}",
        "counting_identity_cases": counting,
        "condition_i_cases": cond,
        "coefficient_table": coeffs,
        "why_it_matters": ("both sides are supported on partitions with all parts <= 2, so (i') is a finite coefficient comparison; "
                           "no variable addition, no companion families, replacing -000605 section 4's proposed induction"),
        "determinism": f"seed {SEED}, {POINTS} points per case",
        "verdict": ("CONFIRMED: the counting identity holds and condition (i) is a pure monomial-basis coefficient identity, "
                    "k = 2..8 — -000605 section 4's induction is unnecessary for (i)"
                    if (c1 and c2) else "one of the two claims FAILS"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print("von-e-267: condition (i) reduces to a coefficient identity")
    print("  counting identity sum_a lam_a^2 m_{2^i1^b}(lam-a) = (i+1) m_{2^{i+1}1^b}(lam):")
    for c in counting:
        print(f"    i={c['i']} b={c['b']} n={c['n']}: {c['holds']}")
    print("  condition (i):  sum_j j*Catalan(k-j)*m = k e_k^2 - (k+1)e_{k-1}e_{k+1}")
    for c in cond:
        print(f"    k={c['k']}: {c['holds']}")
    print(f"  coefficients j*Catalan(k-j): "
          f"{ {k: [t['coefficient'] for t in v] for k, v in list(coeffs.items())[:4]} }")
    print(f"  verdict: {artefact['verdict'][:110]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
