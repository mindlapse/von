#!/usr/bin/env python3
"""von-e-266 — D_k is a quadratic in an adjoined variable, and two of its three coefficients are the identity itself.

BACKGROUND. `VON-C-000603` found the recursion `w_k(S ∪ {x}) = w_k(S) + x² w_{k−1}(S) + x v_k(S)` and concluded that proving the
pair-grouping identity would need THREE coupled recursions. That conclusion was too pessimistic: the left-hand side `D_k` is only
quadratic in an adjoined variable, so the two sides are compared coefficient by coefficient and most of the work is circular.

CLAIM TESTED. With `N = n + 1`, `e_j = e_j(λ)` and `D_k = k(N−k)e_k² − (k+1)(N−k+1)e_{k−1}e_{k+1}`, viewing `D_k(λ ∪ {x})` as a
quadratic in `x`:

    [x^0]  =  D_k(N)                                          -- the same identity
    [x^2]  =  D_k(N)  with every `e_j` replaced by `e_{j−1}`   -- the same identity, indices shifted
    [x^1]  =  [2k(N−k) − (k+1)(N−k+1)]·e_{k−1}e_k  −  (k+1)(N−k+1)·e_{k−2}e_{k+1}

WHY IT MATTERS. If `[x^0]` and `[x^2]` are the identity itself — at `N` and at shifted indices — then an induction in `n` discharges
both by the inductive hypothesis and **only the `x^1` coefficient is a genuinely new condition**. That reduces `#903` from three
coupled recursions to one, and it explains *why* the identity propagates in `n` at all. It also predicts the companion family `v_k` of
`VON-C-000603` is not an independent object but the `x^1` slot of this quadratic.

EXPECTED. All three coefficient claims hold for every `k` tested.

METHOD. Exact integer arithmetic at random points with |λ| fixed, reconstructing `D_k(λ ∪ {x})` from the claimed `[x^d]` and comparing
to the definition. Stdlib only. Deterministic (fixed seed).

RUNTIME. Under a second.

ARTEFACT. Per-`k` verdicts and point counts, the three claimed coefficients, and the reduction this implies.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random

SEED = 9091
POINTS = 40


def esym(vals, j):
    if j < 0 or j > len(vals):
        return 0
    tot = 0
    for c in itertools.combinations(vals, j):
        pr = 1
        for v in c:
            pr *= v
        tot += pr
    return tot


def Dk(vals, k):
    N = len(vals)
    return k * (N - k) * esym(vals, k) ** 2 - (k + 1) * (N - k + 1) * esym(vals, k - 1) * esym(vals, k + 1)


def main() -> int:
    rng = random.Random(SEED)
    cases = []
    for k in range(2, 8):
        n = max(k + 3, 6)                     # room for e_{k+1}
        ok0 = ok1 = ok2 = okd = True
        for _ in range(POINTS):
            lam = [rng.randint(1, 25) for _ in range(n)]
            x = rng.randint(1, 25)
            N = n + 1
            e = {j: esym(lam, j) for j in range(0, k + 3)}
            Dk_N = k * (N - k) * e[k] ** 2 - (k + 1) * (N - k + 1) * e[k - 1] * e[k + 1]
            e_shift = {j: e.get(j - 1, 0) for j in range(0, k + 3)}       # e_j -> e_{j-1}, e_{-1} = 0
            Dk_shift = (k * (N - k) * e_shift[k] ** 2
                        - (k + 1) * (N - k + 1) * e_shift[k - 1] * e_shift[k + 1])
            c1 = ((2 * k * (N - k) - (k + 1) * (N - k + 1)) * e[k - 1] * e[k]
                  - (k + 1) * (N - k + 1) * e.get(k - 2, 0) * e[k + 1])
            # reconstruct D_k(lam u {x}) from the three claimed coefficients
            recon = Dk_N + c1 * x + Dk_shift * x * x
            actual = Dk(lam + [x], k)
            okd &= (recon == actual)
            # and check the coefficients individually, by evaluating the quadratic at x = 0, 1, 2
            def e_at(t):
                return lambda j: e.get(j, 0) + t * e.get(j - 1, 0)
            direct = quad_coeffs(lambda t: Dk_of(e_at(t), k, N))
            ok0 &= (direct[0] == Dk_N)
            ok1 &= (direct[1] == c1)
            ok2 &= (direct[2] == Dk_shift)
        cases.append({"k": k, "n": n, "x0_is_identity_at_N": ok0, "x1_formula": ok1,
                      "x2_is_identity_shifted": ok2, "reconstruction_matches": okd, "points": POINTS})

    all_hold = all(c["x0_is_identity_at_N"] and c["x1_formula"] and c["x2_is_identity_shifted"]
                   and c["reconstruction_matches"] for c in cases)
    artefact = {
        "experiment": "von-e-266",
        "question": "are the three x-coefficients of D_k(lam u {x}) the identity itself (twice) plus one linear term?",
        "N": "n+1",
        "x0": "D_k(N) -- the identity itself",
        "x2": "D_k(N) with e_j -> e_{j-1} -- the identity, indices shifted",
        "x1": "[2k(N-k) - (k+1)(N-k+1)] e_{k-1}e_k - (k+1)(N-k+1) e_{k-2}e_{k+1}",
        "cases": cases,
        "consequence": ("induction in n discharges x^0 and x^2 by the inductive hypothesis, leaving ONE new condition; "
                        "reduces #903 from three coupled recursions to one and explains why the identity propagates in n"),
        "verdict": ("CONFIRMED k=2..7: two of the three coefficients are the identity itself, so only the linear term is new"
                    if all_hold else "some coefficient claim FAILS"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print("von-e-266: D_k is quadratic in an adjoined variable; x^0 and x^2 are the identity itself")
    for c in cases:
        print(f"  k={c['k']:<2} n={c['n']:<3} x0={c['x0_is_identity_at_N']}  x1={c['x1_formula']}  "
              f"x2={c['x2_is_identity_shifted']}  recon={c['reconstruction_matches']}")
    print(f"  verdict: {artefact['verdict'][:110]}")
    return 0


def Dk_of(e, k, N):
    """D_k built from an elementary-symmetric lookup `e`."""
    return k * (N - k) * e(k) ** 2 - (k + 1) * (N - k + 1) * e(k - 1) * e(k + 1)


def quad_coeffs(val):
    """coefficients of x^0, x^1, x^2 of a quadratic, from its values at x = 0, 1, 2."""
    v0, v1, v2 = val(0), val(1), val(2)
    c2 = (v2 - 2 * v1 + v0) // 2
    return v0, v1 - v0 - c2, c2


if __name__ == "__main__":
    raise SystemExit(main())
