#!/usr/bin/env python3
"""von-e-258 — The power-sum reduction of #890: B_1 and B_2 in terms of p_1..p_4.

BACKGROUND. `VON-C-000580` proves Newton's inequality at k = 2 — the content of `#849` — by the two-family sum of squares

    2(n−2)e_2^2 − 3(n−1)e_1e_3  =  B_1 + B_2 ,
    B_1 = Σ_i λ_i²·Σ_{j<k, j,k≠i}(λ_j−λ_k)² ,   B_2 = Σ_{i<j} λ_iλ_j·Σ_{a<b, a,b∉{i,j}}(λ_a−λ_b)² .

`#890` is its formalisation. `VON-C-000581` proved `sum_sum_sq_sub`, which collapses each inner pair sum over an erased index;
the remaining work is to carry B_1 and B_2 into power sums, where the final identity is a `ring` step. This experiment supplies
the exact closed forms that step needs, so the Lean proof has specified targets rather than a search.

CLAIM TESTED. That, as symmetric quartics in power sums p_j = Σ λ_i^j,

    B_1 =                 − p_1²p_2 + (n−1)p_2² + 2p_1p_3 − n·p_4
    B_2 = −½p_1⁴ + ((n+3)/2)p_1²p_2 − (n/2)p_2² − (n+1)p_1p_3 + n·p_4
    B_1+B_2 = −½p_1⁴ + ((n+1)/2)p_1²p_2 + ((n−2)/2)p_2² − (n−1)p_1p_3
            = 2(n−2)e_2² − 3(n−1)e_1e_3 .

METHOD. B_1, B_2 are symmetric quartics, so each is a unique combination of the five basis elements (p_1⁴, p_1²p_2, p_2², p_1p_3, p_4).
Interpolate the coefficients by solving the 5×5 system over the rationals (exact Gaussian elimination) at five integer points, then
compare with the closed forms above; finally check the combined identity at further random points. Pure stdlib: the project
interpreter has no sympy.

RUNTIME. Seconds. Exact rational arithmetic, fixed points, deterministic.

ARTEFACT. Interpolated vs closed-form coefficients per n, and the combined-identity residual at the check points.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random
from fractions import Fraction


def powers(lam):
    return (sum(lam), sum(x ** 2 for x in lam), sum(x ** 3 for x in lam), sum(x ** 4 for x in lam))


def basis(p1, p2, p3, p4):
    return [p1 ** 4, p1 ** 2 * p2, p2 ** 2, p1 * p3, p4]


def b1(lam):
    n = len(lam)
    tot = 0
    for i in range(n):
        others = [lam[j] for j in range(n) if j != i]
        t = (n - 1) * sum(x ** 2 for x in others) - sum(others) ** 2
        tot += lam[i] ** 2 * t
    return tot


def b2(lam):
    n = len(lam)
    tot = 0
    for i, j in itertools.combinations(range(n), 2):
        rest = [lam[t] for t in range(n) if t not in (i, j)]
        u = (n - 2) * sum(x ** 2 for x in rest) - sum(rest) ** 2
        tot += lam[i] * lam[j] * u
    return tot


def solve5(rows, rhs):
    """exact 5x5 solve"""
    m = [[Fraction(v) for v in r] + [Fraction(b)] for r, b in zip(rows, rhs)]
    for c in range(5):
        piv = next(r for r in range(c, 5) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        pv = m[c][c]
        m[c] = [v / pv for v in m[c]]
        for r in range(5):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [a - f * b for a, b in zip(m[r], m[c])]
    return [m[r][5] for r in range(5)]


CLOSED = {
    "b1": lambda n: [Fraction(0), Fraction(-1), Fraction(n - 1), Fraction(2), Fraction(-n)],
    "b2": lambda n: [Fraction(-1, 2), Fraction(n + 3, 2), Fraction(-n, 2), Fraction(-(n + 1)), Fraction(n)],
    "sum": lambda n: [Fraction(-1, 2), Fraction(n + 1, 2), Fraction(n - 2, 2), Fraction(-(n - 1)), Fraction(0)],
}


def main() -> int:
    out = {}
    all_ok = True
    for n in [4, 5, 6, 7]:
        rng = random.Random(1000 + n)
        pts = [tuple(rng.randint(1, 9) for _ in range(n)) for _ in range(5)]
        rows = [basis(*powers(p)) for p in pts]
        got1 = solve5(rows, [b1(p) for p in pts])
        got2 = solve5(rows, [b2(p) for p in pts])
        gots = [a + b for a, b in zip(got1, got2)]
        ok1 = got1 == CLOSED["b1"](n)
        ok2 = got2 == CLOSED["b2"](n)
        oks = gots == CLOSED["sum"](n)

        # combined identity against 2(n-2)e2^2 - 3(n-1)e1e3 at fresh points
        resid = 0
        for _ in range(200):
            lam = [rng.randint(0, 30) for _ in range(n)]
            p1, p2, p3, p4 = powers(lam)
            e1 = p1
            e2 = Fraction(p1 ** 2 - p2, 2)
            e3 = Fraction(p1 ** 3 - 3 * p1 * p2 + 2 * p3, 6)
            d = 2 * (n - 2) * e2 ** 2 - 3 * (n - 1) * e1 * e3
            resid = max(resid, abs(d - (b1(lam) + b2(lam))))
        all_ok &= ok1 and ok2 and oks and resid == 0
        out[str(n)] = {
            "b1_interpolated": [str(v) for v in got1],
            "b1_matches": ok1,
            "b2_interpolated": [str(v) for v in got2],
            "b2_matches": ok2,
            "sum_matches": oks,
            "identity_max_residual": str(resid),
        }

    artefact = {
        "experiment": "von-e-258",
        "claim": "B_1, B_2 and their sum in the power-sum basis (p1^4, p1^2 p2, p2^2, p1 p3, p4)",
        "closed_forms": {
            "B_1": "-p1^2 p2 + (n-1) p2^2 + 2 p1 p3 - n p4",
            "B_2": "-1/2 p1^4 + (n+3)/2 p1^2 p2 - n/2 p2^2 - (n+1) p1 p3 + n p4",
            "B_1+B_2": "-1/2 p1^4 + (n+1)/2 p1^2 p2 + (n-2)/2 p2^2 - (n-1) p1 p3",
        },
        "result": out,
        "verdict": ("closed forms confirmed for every n tested, and B_1 + B_2 equals 2(n-2)e_2^2 - 3(n-1)e_1e_3 exactly"
                    if all_ok else "MISMATCH"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print("von-e-258: power-sum reduction of #890 (exact rationals)")
    for n in [4, 5, 6, 7]:
        v = out[str(n)]
        print(f"  n={n}: B1 ok={v['b1_matches']}  B2 ok={v['b2_matches']}  sum ok={v['sum_matches']}  "
              f"identity residual={v['identity_max_residual']}")
        print(f"        B1 = {v['b1_interpolated']}")
        print(f"        B2 = {v['b2_interpolated']}")
    print(f"  verdict: {artefact['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
