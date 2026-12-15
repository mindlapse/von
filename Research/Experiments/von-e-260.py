#!/usr/bin/env python3
"""von-e-260 — Newton's inequality at k = 3 also decomposes into a sum of squares, with THREE families.

BACKGROUND. `VON-C-000580` proved Newton at `k = 2` by a two-family sum of squares, and `VON-C-000590` verified that proof in Lean.
The obvious successor question is whether that method is special to `k = 2`. Newton at `k = 3` is
`3(n−3)e_3^2 ≥ 4(n−2)e_2e_4` (from `(e_3/C(n,3))^2 ≥ (e_2/C(n,2))(e_4/C(n,4))` after clearing binomials), and the answer is that it
also decomposes — into three families rather than two.

CLAIM TESTED. With `P_S = Σ_{i<j, i,j∉S}(λ_i − λ_j)^2` and `n` weights,

    3(n−3)e_3^2 − 4(n−2)e_2.e_4
      =  Σ_{|S|=2} (λ_i^2 λ_j^2)·P_S                            "Fb"
       + Σ_{|S|=3} λ_mid^2 λ_a λ_b · P_S                        "Fd"  (summed over which element is squared)
       + 2·Σ_{|S|=4} (λ_i λ_j λ_k λ_l)·P_S                      "Fe"

Every term is a nonnegative `λ`-product times a square, so this proves Newton at `k = 3` for positive reals. **Note the coefficients
`(1, 1, 2)` and that the `λ_i^4` and `λ_i^3λ_j` families — natural candidates by analogy with `k = 2` — have coefficient `0`.**

METHOD. Exact integer polynomial arithmetic in pure Python (the project interpreter has no sympy): expand both sides as dicts of
exponent-tuple → coefficient and check the residual is the empty polynomial.

THE PATTERN. `k = 2`: free-index counts 1, 2; weight degree 2. `k = 3`: free-index counts 2, 3, 4; weight degree 4. In both, the
weight degree is `2(k−1)` and there are `k` families, with free-index counts running `k−1 … 2k−2`.

RUNTIME. Seconds. Deterministic.

ARTEFACT. Residual term count per `n`, and the pattern statement.
"""
from __future__ import annotations

import itertools
import json
import pathlib

NS = [5, 6, 7]


def pmul(a, b):
    out = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            out[k] = out.get(k, 0) + va * vb
    return {k: v for k, v in out.items() if v != 0}


def padd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
        if out[k] == 0:
            del out[k]
    return out


def pscale(a, c):
    if c == 0:
        return {}
    return {k: v * c for k, v in a.items() if v * c}


def psub(a, b):
    return padd(a, pscale(b, -1))


def mono(n, exps):
    k = [0] * n
    for i, e in exps:
        k[i] += e
    return {tuple(k): 1}


def esym(n, k):
    out = {}
    for S in itertools.combinations(range(n), k):
        out = padd(out, mono(n, [(i, 1) for i in S]))
    return out


def psq(n, S):
    """P_S = sum over pairs outside S of (lam_i - lam_j)^2"""
    rest = [t for t in range(n) if t not in S]
    out = {}
    for a, b in itertools.combinations(rest, 2):
        d = padd(mono(n, [(a, 1)]), pscale(mono(n, [(b, 1)]), -1))
        out = padd(out, pmul(d, d))
    return out


def Fb(n):
    out = {}
    for i, j in itertools.combinations(range(n), 2):
        out = padd(out, pmul(mono(n, [(i, 2), (j, 2)]), psq(n, {i, j})))
    return out


def Fd(n):
    out = {}
    for S in itertools.combinations(range(n), 3):
        for mid in S:
            oth = [t for t in S if t != mid]
            w = mono(n, [(mid, 2), (oth[0], 1), (oth[1], 1)])
            out = padd(out, pmul(w, psq(n, set(S))))
    return out


def Fe(n):
    out = {}
    for S in itertools.combinations(range(n), 4):
        out = padd(out, pmul(mono(n, [(t, 1) for t in S]), psq(n, set(S))))
    return out


def main() -> int:
    result = {}
    all_zero = True
    for n in NS:
        e2, e3, e4 = esym(n, 2), esym(n, 3), esym(n, 4)
        lhs = psub(pscale(pmul(e3, e3), 3 * (n - 3)), pscale(pmul(e2, e4), 4 * (n - 2)))
        rhs = padd(padd(Fb(n), Fd(n)), pscale(Fe(n), 2))
        resid = psub(lhs, rhs)
        all_zero &= not resid
        result[str(n)] = {
            "lhs_terms": len(lhs),
            "rhs_terms": len(rhs),
            "residual_terms": len(resid),
            "residual_zero": not resid,
        }

    artefact = {
        "experiment": "von-e-260",
        "claim": "Newton at k=3 is a sum of squares in three families with coefficients (1,1,2)",
        "identity": "3(n-3)e3^2 - 4(n-2)e2e4 = Fb + Fd + 2*Fe",
        "families": {
            "Fb": "sum over |S|=2 of (prod_{i in S} lam_i^2) * P_S",
            "Fd": "sum over |S|=3 and mid in S of lam_mid^2 * prod(others) * P_S",
            "Fe": "sum over |S|=4 of (prod_{i in S} lam_i) * P_S",
            "P_S": "sum over pairs outside S of (lam_i - lam_j)^2",
        },
        "coefficients": {"Fb": 1, "Fd": 1, "Fe": 2, "lam_i^4": 0, "lam_i^3 lam_j": 0},
        "pattern_across_k": {
            "k=2": {"families": 2, "free_index_counts": [1, 2], "weight_degree": 2, "coefficients": [1, 1]},
            "k=3": {"families": 3, "free_index_counts": [2, 3, 4], "weight_degree": 4, "coefficients": [1, 1, 2]},
            "rule": "weight degree 2(k-1); k families; free-index counts k-1 .. 2k-2",
        },
        "n_tested": NS,
        "result": result,
        "verdict": ("Newton at k=3 decomposes into three sums of squares with coefficients (1,1,2) at every n tested, so the "
                    "two-family method of -000580 is not special to k=2 — it is the k=2 instance of a k-family decomposition"
                    if all_zero else "FAILS"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print(f"von-e-260: Newton k=3 as a sum of squares, n in {NS}")
    for n in NS:
        v = result[str(n)]
        print(f"  n={n}: lhs {v['lhs_terms']} terms, rhs {v['rhs_terms']} terms, "
              f"residual {v['residual_terms']} -> zero? {v['residual_zero']}")
    print(f"  coefficients: Fb=1, Fd=1, Fe=2  (lam_i^4 and lam_i^3lam_j: 0)")
    print(f"  verdict: {artefact['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
