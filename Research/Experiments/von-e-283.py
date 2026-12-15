#!/usr/bin/env python3
"""
von-e-283 -- The `k = 3` uniqueness system, computed exactly before any Lean is written.

QUESTION. `von-e-282` measured that the certificate's coefficients are FORCED (full rank, unique solution = Catalan) at `k = 2, 3, 4`. `k = 2` is
now a theorem (`Von.capstoneWeight_two_coeffs_unique`, `VON-C-000663`). This is the `k = 3` case, worked out as `VON-C-000666` §6 required:
**decide what the three equations are, on paper, before writing Lean.**

CLAIM UNDER TEST. At `k = 3, n = 6` the identity is

    D_3  =  Σ_{P ∈ psc 2 (range 6)} (w_a - w_b)^2 * (2*mShape w S_P 0 4 + mShape w S_P 1 2 + mShape w S_P 2 0),   S_P = range 6 \\ P

NOT the plain three-term sum: the leading term carries `catalan 2 = 2`. **The script prints the identity check as well as the table, because a
comparison of the wrong sum is indistinguishable from an identity failure in a table of numbers** (`VON-C-000657`).

WHAT IS COMPUTED.
  * `D_3` and the three partial sums `Q_0, Q_1, Q_2` at three weight vectors, and the check `D_3 == 2*Q_0 + Q_1 + Q_2`;
  * the 3x3 determinant of `[[Q_i(w_j)]]` for four candidate weight triples, so the cheapest one can be chosen rather than assumed;
  * the unique solution `(c_0, c_1, c_2)` at the chosen triple, and the adjugate rows a `linear_combination` fallback would need.

Stdlib only, exact integer / Fraction arithmetic, deterministic. Artefact written beside this script.
"""
import json
import pathlib
from fractions import Fraction
from itertools import combinations


def make(w):
    def pw(S):
        p = 1
        for x in S:
            p *= w(x)
        return p

    def psq(S):
        p = 1
        for x in S:
            p *= w(x) ** 2
        return p

    def psc(r, items):
        return [] if r > len(items) or r < 0 else [frozenset(c) for c in combinations(sorted(items), r)]

    def mshape(U, i, b):
        return sum(psq(S) * sum(pw(T) for T in psc(b, U - S)) for S in psc(i, U))

    def esymm(r, U):
        return sum(pw(A) for A in psc(r, U))

    return pw, mshape, esymm, psc


def data(w, k=3, n=6):
    pw, mshape, esymm, psc = make(w)
    U = frozenset(range(n))
    Q = [0, 0, 0]
    for P in psc(2, U):
        S = U - P
        g = sum(w(x) for x in P) ** 2 - 4 * pw(P)
        for i in range(3):
            Q[i] += g * mshape(S, i, 2 * (k - 1 - i))
    D = k * (n - k) * esymm(k, U) ** 2 - (k + 1) * (n - k + 1) * esymm(k - 1, U) * esymm(k + 1, U)
    return D, Q


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def minor(m, i, j):
    return [[m[r][c] for c in range(3) if c != j] for r in range(3) if r != i]


CANDIDATES = [
    ("x+1, 2x+1, x^2+1", [lambda x: x + 1, lambda x: 2 * x + 1, lambda x: x * x + 1]),
    ("x+1, x^2+1, x^3+1", [lambda x: x + 1, lambda x: x * x + 1, lambda x: x ** 3 + 1]),
    ("x+1, 2x+1, 3x+1", [lambda x: x + 1, lambda x: 2 * x + 1, lambda x: 3 * x + 1]),
    ("x+1, x^2+1, 2^x+1", [lambda x: x + 1, lambda x: x * x + 1, lambda x: 2 ** x + 1]),
]


def main():
    det_rows = []
    for nm, ws in CANDIDATES:
        rows = [[Fraction(v) for v in data(w)[1]] for w in ws]
        det_rows.append({"weights": nm, "det": str(det3(rows)), "nonzero": det3(rows) != 0})

    chosen_name, chosen = "x+1, 2x+1, 3x+1", [lambda x: x + 1, lambda x: 2 * x + 1, lambda x: 3 * x + 1]
    A, b, table, checks = [], [], [], 0
    ok = 0
    for nm, w in zip(["x+1", "2x+1", "3x+1"], chosen):
        D, Q = data(w)
        A.append(Q)
        b.append(D)
        match = (D == 2 * Q[0] + Q[1] + Q[2])
        checks += 1
        ok += match
        table.append({"weight": nm, "D3": D, "Q0": Q[0], "Q1": Q[1], "Q2": Q[2],
                      "2Q0_plus_Q1_plus_Q2": 2 * Q[0] + Q[1] + Q[2], "identity_holds": match})

    det = det3(A)
    cof = [[(-1) ** (i + j) * det2(minor(A, i, j)) for j in range(3)] for i in range(3)]
    sol = []
    for i in range(3):
        num = sum(cof[j][i] * b[j] for j in range(3))
        sol.append(str(Fraction(num, det)))
    multipliers = [[cof[j][i] for j in range(3)] for i in range(3)]

    out = {
        "experiment": "von-e-283",
        "question": "what are the k=3 uniqueness equations, and what do they force?",
        "k": 3, "n": 6,
        "identity": "D_3 = 2*Q_0 + Q_1 + Q_2  (leading coefficient catalan(2) = 2)",
        "identity_checks": checks,
        "identity_holds": ok,
        "identity_all_hold": ok == checks,
        "table": table,
        "determinant_candidates": det_rows,
        "chosen_weights": chosen_name,
        "det": str(det),
        "det_nonzero": det != 0,
        "solution": sol,
        "solution_expected": ["2", "1", "1"],
        "solution_matches_catalan": sol == ["2", "1", "1"],
        "linear_combination_multipliers": multipliers,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")

    print("von-e-283  k=3 uniqueness system, exact arithmetic")
    print(" identity checks: %d/%d hold   (D_3 == 2*Q_0 + Q_1 + Q_2)" % (ok, checks))
    print(" k  weight    D_3        Q_0       Q_1        Q_2       2Q0+Q1+Q2  ok")
    for r in table:
        print("    %-6s %10d %9d %10d %10d %10d  %s"
              % (r["weight"], r["D3"], r["Q0"], r["Q1"], r["Q2"], r["2Q0_plus_Q1_plus_Q2"], r["identity_holds"]))
    print(" determinant by weight triple:")
    for r in det_rows:
        print("    %-20s %s" % (r["weights"], r["det"]))
    print(" chosen: %s   det nonzero: %s" % (chosen_name, det != 0))
    print(" solution (c0,c1,c2) = %s   matches catalan [2,1,1]: %s" % (sol, sol == ["2", "1", "1"]))
    print(" wrote %s" % pathlib.Path(__file__).with_suffix(".json").name)


if __name__ == "__main__":
    main()
