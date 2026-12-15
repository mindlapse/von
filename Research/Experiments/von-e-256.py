#!/usr/bin/env python3
"""von-e-256 — The sum-of-squares form of Newton's inequality at k = 2, and what it gives #849.

BACKGROUND. `VON-C-000579` established that `#849` — `2(h−2)e_2^2 ≥ 3(h−1)e_1e_3` for the ladder weights — is exactly Newton's
inequality at `k = 2` for `e_k` of positive reals, i.e. statement (A), a classical theorem, rather than the preservation lemma (B)
the arc had been proving. `VON-C-000573` §1 rules out differentiating (the normalised coefficient sequence is invariant), so the
route to (A) has to be algebraic.

CLAIM TESTED. That for `n ≥ 3` and reals `λ_1..λ_n`,

    2(n−2)·e_2² − 3(n−1)·e_1·e_3

        =  Σ_i λ_i² · Σ_{j<k, j,k≠i} (λ_j − λ_k)²
         + Σ_{i<j} λ_iλ_j · Σ_{a<b, a,b∉{i,j}} (λ_a − λ_b)²                                (*)

Both right-hand terms are sums of squares with non-negative coefficients when `λ ≥ 0`, so (*) proves Newton at `k = 2` for positive
reals, and hence `#849` at every height at once.

METHOD. Exact integer polynomial arithmetic in pure Python (the project interpreter has no sympy): expand both sides as dicts of
exponent-tuple → integer coefficient. The residual being the empty polynomial is the identity. Then extract the coefficient of each
monomial-symmetric quartic type — `m_4`, `m_31`, `m_22`, `m_211`, `m_1111` — and check it against a closed form
`m_22 = 2n−4`, `m_211 = n−5`, `m_1111 = −12`, `m_4 = m_31 = 0`. Each coefficient is a polynomial in `n` of degree ≤ 2, so
agreement at `n = 4,5,6,7` determines it for every `n ≥ 4`; `n = 3` is checked separately because its complement pairs vanish.

EXPECTED. Residual zero at every `n`, and the five closed forms hold.

RUNTIME. Seconds. Exact integer arithmetic, deterministic.

ALSO RECORDED. That the ONE-FAMILY form fails: the natural guess from `n = 3`, `2(n−2)e_2² − 3(n−1)e_1e_3 = c·B_1`, has no solution.
`one_family_fit` reports, at `n = 4` and `λ = (1,2,3,4)`, the exact ratio `D/B_1` — the number `VON-C-000580` §4 cites — together
with the number of surviving residual terms for every `n` tested. That is the measurement behind "the smallest case misleads".

ARTEFACT. Residual-is-zero per `n`, the coefficient table, and the verdict.
"""
from __future__ import annotations

import itertools
import json
import pathlib

NS = [3, 4, 5, 6, 7]
TYPES = {"m4": (4,), "m31": (3, 1), "m22": (2, 2), "m211": (2, 1, 1), "m1111": (1, 1, 1, 1)}


def pzero(nvars):
    return {}


def pconst(c, nvars):
    return {(0,) * nvars: c} if c else {}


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


def pmul(a, b):
    out = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            out[k] = out.get(k, 0) + va * vb
    return {k: v for k, v in out.items() if v != 0}


def psub(a, b):
    return padd(a, pscale(b, -1))


def mono(nvars, exps):
    k = [0] * nvars
    for i, e in exps:
        k[i] += e
    return {tuple(k): 1}


def esymm(nvars, k):
    out = {}
    for S in itertools.combinations(range(nvars), k):
        out = padd(out, mono(nvars, [(i, 1) for i in S]))
    return out


def square(nvars, i, j):
    """(λ_i − λ_j)²"""
    d = padd(mono(nvars, [(i, 1)]), pscale(mono(nvars, [(j, 1)]), -1))
    return pmul(d, d)


def right_side(nvars):
    b1 = {}
    for i in range(nvars):
        rest = [t for t in range(nvars) if t != i]
        inner = {}
        for j, k in itertools.combinations(rest, 2):
            inner = padd(inner, square(nvars, j, k))
        b1 = padd(b1, pmul(mono(nvars, [(i, 2)]), inner))
    b2 = {}
    for i, j in itertools.combinations(range(nvars), 2):
        rest = [t for t in range(nvars) if t not in (i, j)]
        inner = {}
        for a, b in itertools.combinations(rest, 2):
            inner = padd(inner, square(nvars, a, b))
        b2 = padd(b2, pmul(mono(nvars, [(i, 1), (j, 1)]), inner))
    return padd(b1, b2)


def mcoeff(poly, nvars, mono_exps):
    # a monomial with more distinct variables than we have does not occur
    if sum(1 for e in mono_exps if e) > nvars:
        return 0
    k = [0] * nvars
    for i, e in enumerate(mono_exps):
        k[i] = e
    return poly.get(tuple(k), 0)


def main() -> int:
    table = {}
    all_zero = True
    for n in NS:
        e1, e2, e3 = esymm(n, 1), esymm(n, 2), esymm(n, 3)
        lhs = psub(pscale(pmul(e2, e2), 2 * (n - 2)), pscale(pmul(e1, e3), 3 * (n - 1)))
        rhs = right_side(n)
        resid = psub(lhs, rhs)
        all_zero &= not resid
        table[str(n)] = {
            "residual_terms": len(resid),
            "residual_zero": not resid,
            "left": {t: mcoeff(lhs, n, m) for t, m in TYPES.items()},
            "right": {t: mcoeff(rhs, n, m) for t, m in TYPES.items()},
        }

    closed = {"m4": lambda n: 0, "m31": lambda n: 0, "m22": lambda n: 2 * n - 4,
              "m211": lambda n: n - 5, "m1111": lambda n: -12}
    closed_ok = all(
        table[str(n)]["left"][t] == (closed[t](n) if sum(1 for e in TYPES[t] if e) <= n else 0) for n in NS for t in TYPES
    )
    agree = all(table[str(n)]["left"] == table[str(n)]["right"] for n in NS)

    # the one-family form: does 2(n-2)e2^2 - 3(n-1)e1e3 = c * B1 have a solution?
    one_family = {}
    for n in [4, 5]:
        lam_names = symbols_free = None
        # evaluate at the integer point lam = (1,2,...,n) using the poly dicts directly
        def peval(poly, pt):
            tot = 0
            for k, v in poly.items():
                m = 1
                for e, x in zip(k, pt):
                    m *= x ** e
                tot += v * m
            return tot
        pt = tuple(range(1, n + 1))
        e1, e2, e3 = esymm(n, 1), esymm(n, 2), esymm(n, 3)
        lhs = psub(pscale(pmul(e2, e2), 2 * (n - 2)), pscale(pmul(e1, e3), 3 * (n - 1)))
        b1only = {}
        for i in range(n):
            rest = [t for t in range(n) if t != i]
            inner = {}
            for j, k in itertools.combinations(rest, 2):
                inner = padd(inner, square(n, j, k))
            b1only = padd(b1only, pmul(mono(n, [(i, 2)]), inner))
        num, den = peval(lhs, pt), peval(b1only, pt)
        from math import gcd
        g = gcd(num, den)
        one_family[str(n)] = {
            "point": list(pt),
            "D_value": num,
            "B1_value": den,
            "ratio_D_over_B1": f"{num // g}/{den // g}",
            "one_family_suffices": num == den,
            "residual_terms_at_c_equals_1": len(psub(lhs, b1only)),
        }

    out = {
        "experiment": "von-e-256",
        "one_family_fit": one_family,
        "claim": "2(n-2)e2^2 - 3(n-1)e1e3 = B1 + B2  (identity of quartics, all n)",
        "n_tested": NS,
        "table": table,
        "closed_forms": {"m4": "0", "m31": "0", "m22": "2n-4", "m211": "n-5", "m1111": "-12"},
        "closed_forms_hold": closed_ok,
        "coefficients_agree": agree,
        "residual_zero_everywhere": all_zero,
        "verdict": ("the identity holds exactly at every n tested, and every monomial-symmetric coefficient matches a polynomial "
                    "in n of degree <= 2, so n=4..7 determines it for all n >= 4; n=3 verified directly"
                    if (all_zero and closed_ok and agree) else "FAILS"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")

    print(f"von-e-256: Newton k=2 as a sum of squares, n in {NS}")
    print(f"  residual zero at every n : {all_zero}")
    print(f"  left == right in m-basis : {agree}")
    print(f"  {'type':7s} " + " ".join(f"n={n:<3d}" for n in NS) + "  closed form")
    for t in TYPES:
        print(f"  {t:7s} " + " ".join(f"{table[str(n)]['left'][t]:<5d}" for n in NS) + f"  {out['closed_forms'][t]}")
    print(f"  verdict: {out['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
