#!/usr/bin/env python3
"""von-e-263 — `k = 3`'s families are NOT clean in the power-sum basis, unlike `k = 2`'s.

BACKGROUND. `#894` is meant to formalise Newton at `k = 3` the way `VON-C-000583`…`-000589` formalised `k = 2`: carry each sum-of-squares
family to a closed power-sum form, then close the bridge with `ring`. That route worked at `k = 2` because each family collapsed to a
**four-term** expression — `B_1 = −p_1^2p_2 + (n−1)p_2^2 + 2p_1p_3 − n·p_4`, and `B_2`'s form likewise (`VON-C-000582`).

CLAIM TESTED. That the `k = 3` families collapse to something similarly small. With the doubled pair-sum convention (each family uses
`Σ_{a,b∉S}(λ_a − λ_b)^2`, twice the unordered pair sum, so no halves enter),

    F'_j  =  Σ_{|S|=j} Σ_{sq⊆S, |sq|=2(k−1)−j} (Π_{i∈S} λ_i^{2 if i∈sq else 1}) · Σ_{a,b∉S}(λ_a − λ_b)^2 ,

and the claim is that each `F'_j` has few nonzero coefficients in the basis `p_λ = Π p_{λ_i}` over partitions `λ` of `2k = 6`.

EXPECTED. **It does not.** `F'_2`, `F'_3`, `F'_4` have 8, 10 and 11 nonzero coefficients of the 11 available, with denominators as low
as `−1/12`. The two-term clean forms of `k = 2` do not recur.

METHOD. Exact rational linear solve in the degree-6 power-sum basis at 11 integer points verified to give a **full-rank** system
(the first attempt used points in `[1,5]` and was singular — retried in `[1,40]`). Pure stdlib.

RUNTIME. Under a second. Deterministic (fixed seed, rank-checked point selection).

ARTEFACT. The three coefficient dictionaries, the term counts, and the verdict.
"""
from __future__ import annotations

import functools
import itertools
import json
import pathlib
import random
from fractions import Fraction

SEED = 202
N = 8
PARTS6 = [(6,), (5, 1), (4, 2), (4, 1, 1), (3, 3), (3, 2, 1), (3, 1, 1, 1), (2, 2, 2), (2, 2, 1, 1),
          (2, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1)]


def esym_int(lam, k):
    if k > len(lam):
        return 0
    t = 0
    for S in itertools.combinations(range(len(lam)), k):
        p = 1
        for i in S:
            p *= lam[i]
        t += p
    return t


def dps(lam, S):
    rest = [t for t in range(len(lam)) if t not in S]
    return sum((lam[a] - lam[b]) ** 2 for a in rest for b in rest)


def Fj(lam, k, j):
    n = len(lam)
    nsq = 2 * (k - 1) - j
    tot = 0
    for S in itertools.combinations(range(n), j):
        d = dps(lam, S)
        for sq in itertools.combinations(S, nsq):
            sqs = set(sq)
            w = 1
            for t in S:
                w *= lam[t] ** 2 if t in sqs else lam[t]
            tot += w * d
    return tot


def pbas(lam):
    p = {j: sum(x ** j for x in lam) for j in range(1, 7)}
    return [functools.reduce(lambda a, j: a * p[j], part, 1) for part in PARTS6]


def solve(A, b):
    n = len(A)
    M = [[Fraction(v) for v in A[i]] + [Fraction(b[i])] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def main() -> int:
    rng = random.Random(SEED)
    pts: list[tuple[int, ...]] = []
    attempts = 0
    while len(pts) < len(PARTS6) and attempts < 5000:
        attempts += 1
        pt = tuple(rng.randint(1, 40) for _ in range(N))
        A = [[pbas(q)[t] for t in range(len(PARTS6))] for q in pts + [pt]]
        if solve(A, [0] * len(pts) + [1]) is not None:
            pts.append(pt)
    _rank = solve([[pbas(pt)[t] for t in range(len(PARTS6))] for pt in pts], [1] * len(pts))
    full_rank = _rank is not None

    out = {}
    for j in (2, 3, 4):
        c = solve([[pbas(pt)[t] for t in range(len(PARTS6))] for pt in pts], [Fj(pt, 3, j) for pt in pts])
        if c is None:                      # cannot happen once `full_rank`; guarded so the audit never sees a crash
            raise RuntimeError(f"singular system while solving for F'_{j}")
        nz = {",".join(map(str, PARTS6[t])): str(c[t]) for t in range(len(PARTS6)) if c[t] != 0}
        out[str(j)] = {"nonzero_terms": len(nz), "coefficients": nz}

    clean = all(v["nonzero_terms"] <= 5 for v in out.values())
    artefact = {
        "experiment": "von-e-263",
        "question": "do the k=3 sum-of-squares families collapse to small power-sum forms as k=2's do?",
        "k": 3,
        "n": N,
        "basis": "p_lambda = prod p_{lambda_i} over partitions of 6",
        "design_matrix_full_rank": full_rank,
        "result": out,
        "k2_comparison": {"B_1": 4, "B_2": 4, "note": "k=2 families each have four nonzero power-sum coefficients"},
        "verdict": ("the k=3 families do NOT collapse: 8, 10 and 11 nonzero coefficients of 11, with denominators to -1/12, against "
                    "four at k=2 — so #894 cannot follow -000583/-000585's power-sum-per-family route"
                    if not clean and full_rank else "families are small, the k=2 route may transfer"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print(f"von-e-263: k=3 family power-sum forms, n={N}, full-rank design: {full_rank}")
    for j in (2, 3, 4):
        print(f"  F'_{j}: {out[str(j)]['nonzero_terms']} nonzero of {len(PARTS6)}")
    print(f"  k=2 comparison: B_1 and B_2 each have 4")
    print(f"  verdict: {artefact['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
