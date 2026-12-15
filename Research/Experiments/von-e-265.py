#!/usr/bin/env python3
"""von-e-265 — the variable-addition recursion for the pair-grouping weight `w_k`.

BACKGROUND. `VON-C-000599` gives Newton's inequality as `D_k = Σ_{a<b}(λ_a−λ_b)^2 · w_k(complement)` with
`w_k = Σ_i Catalan(k−1−i) m_{2^i 1^{2(k−1−i)}}`. `VON-C-000602` refuted the generating-function factorisation, so the remaining route
to a proof (`#903`) is induction on the number of variables.

CLAIM TESTED. For an induction to work, `w_k` must have a closed behaviour when one variable is adjoined. The claim is

    w_k(S ∪ {x})  =  w_k(S)  +  x^2 · w_{k−1}(S)  +  x · v_k(S) ,

with the companion family `v_k = Σ_i Catalan(k−1−i) · m_{2^i 1^{2k−3−2i}}(S)` — the same Catalan coefficients, odd degree, one index
short. Note `v_k` is *forced*: `m_{2^i 1^b}(S ∪ {x})` splits into parts avoiding `x` (giving `w_k(S)`), parts using `x` squared
(giving `x^2 · w_{k−1}(S)`, because `i → i−1` shifts the Catalan index by one), and parts using `x` linearly — which have **odd**
degree and therefore cannot be any `w_j` at all, hence a new family.

WHY IT MATTERS. If the recursion holds, induction on `n` is mechanical in shape but couples `k` to `k−1` **and** drags in `v_k`, so it
is a double induction on `(n, k)` carrying two families rather than one. That is a plan rather than a slogan, and it is the difference
between `#903` being attemptable and being guesswork.

EXPECTED. The recursion holds with the stated `v_k`, and at `k = 2` it degenerates to the classical complete-homogeneous recursion
`h_2(S ∪ {x}) = h_2(S) + x·h_1(S) + x^2`, since `w_2 = h_2` and `v_2 = e_1 = h_1` (`VON-C-000602`).

METHOD. Exact integer arithmetic, no symbolic algebra: both sides are polynomials of bounded degree, so agreement at many random
integer points is decisive in practice. Stdlib only (the project `python3` has no sympy; the symbolic cross-check was done separately
in the research session and agrees). Deterministic (fixed seed).

RUNTIME. Under a second.

ARTEFACT. Per-`k` verdicts and point counts, the `v_k` coefficient table, and the `k = 2` degeneracy check.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random

SEED = 4242
POINTS = 60


def m_2a1b(comp, a, b):
    """monomial symmetric function m_{2^a 1^b}: each distinct monomial exactly once."""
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


def catalan(m):
    c = 1
    for i in range(m):
        c = c * 2 * (2 * i + 1) // (i + 2)
    return c


def w_k(comp, k):
    if k < 1:
        return 1                       # w_1 is the empty monomial
    d = 2 * (k - 1)
    return sum(catalan(k - 1 - i) * m_2a1b(comp, i, d - 2 * i) for i in range(k) if d - 2 * i >= 0)


def v_k(comp, k):
    d = 2 * k - 3
    return sum(catalan(k - 1 - i) * m_2a1b(comp, i, d - 2 * i) for i in range(k) if d - 2 * i >= 0)


def main() -> int:
    rng = random.Random(SEED)

    cases = []
    for k in range(2, 8):
        r = 5                                  # |S| is fixed; the recursion is uniform in |S|
        ok = True
        for _ in range(POINTS):
            S = [rng.randint(1, 30) for _ in range(r)]
            x = rng.randint(1, 30)
            lhs = w_k(S + [x], k)
            rhs = w_k(S, k) + x * x * w_k(S, k - 1) + x * v_k(S, k)
            ok &= (lhs == rhs)
        cases.append({"k": k, "recursion_holds": ok, "points": POINTS, "set_size": r})

    coeff_table = {}
    for k in range(2, 6):
        d = 2 * k - 3
        coeff_table[str(k)] = [{"i": i, "catalan": catalan(k - 1 - i), "squared": 2 * i, "linear": d - 2 * i}
                               for i in range(k) if d - 2 * i >= 0]

    S = [2, 3, 5, 7]
    h1 = sum(S)
    h2 = sum(a * b for a, b in itertools.combinations_with_replacement(S, 2))
    k2_degenerates = (w_k(S, 2) == h2) and (v_k(S, 2) == h1)

    all_hold = all(c["recursion_holds"] for c in cases)
    artefact = {
        "experiment": "von-e-265",
        "question": "does w_k satisfy w_k(S u {x}) = w_k(S) + x^2 w_{k-1}(S) + x v_k(S)?",
        "recursion": "w_k(S u {x}) = w_k(S) + x^2 * w_{k-1}(S) + x * v_k(S)",
        "companion": "v_k = sum_i Catalan(k-1-i) * m_{2^i 1^{2k-3-2i}}",
        "cases": cases,
        "v_coefficients": coeff_table,
        "k2_is_classical_h_recursion": k2_degenerates,
        "why_v_k_is_forced": ("m_{2^i1^b}(S u {x}) splits into parts avoiding x (giving w_k(S)), parts using x squared "
                             "(i -> i-1 shifts the Catalan index, giving x^2 w_{k-1}(S)), and parts using x linearly, which have "
                             "odd degree and cannot be any w_j -- hence a new family v_k"),
        "determinism": f"seed {SEED}, {POINTS} points per k",
        "verdict": ("CONFIRMED k=2..7: the recursion holds, so induction on n is a double induction on (n,k) carrying w and v; "
                    "at k=2 it is the classical complete-homogeneous recursion"
                    if all_hold else "the recursion FAILS for some k"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print("von-e-265: variable-addition recursion for w_k")
    for c in cases:
        print(f"  k={c['k']}: holds={c['recursion_holds']}  ({c['points']} points, |S|={c['set_size']})")
    print(f"  k=2 degenerates to h_2(S u {{x}}) = h_2(S) + x h_1(S) + x^2: {k2_degenerates}")
    print(f"  v_k coefficients (catalan, #squared, #linear): "
          f"{ {k: [(t['catalan'], t['squared'], t['linear']) for t in v] for k, v in coeff_table.items()} }")
    print(f"  verdict: {artefact['verdict'][:100]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
