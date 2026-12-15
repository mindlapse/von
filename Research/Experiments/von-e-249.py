"""von-e-249 — is Newton at `k = n−1` Newton at `k = 1` on the cofactors, for every `n`?

QUESTION. `VON-C-000537` proved Newton at `(h=3, k=2)` by the substitution `x = ab`, `y = bc`, `z = ca`: at three weights
`e_2` is the `e_1` of the pairwise products, so the `k = 2` inequality *is* the `k = 1` inequality of the derived family.
That worked at `h = 3` because three weights have exactly three products.

The generalisation to test: at `n` weights the **cofactors** `d_i = Π_{j≠i} w_j` satisfy

    e_{n−1}(w)      = e_1(d)
    e_{n−2}(w)·e_n(w) = e_2(d)

so Newton at `k = n−1` for `w` is **Newton at `k = 1` for `d`**, for *every* `n` — not just `n = 3`. If both identities
hold, then the elementary Cauchy–Schwarz argument (`VON-C-000536`) settles the last Newton inequality at every length, not
one case of it.

METHOD. Exhaustive over weights in `1..MAXW`, `h ∈ {3,4,5}`. For each family:
  1. check `e_{n−1} = e_1(d)` and `e_{n−2}·e_n = e_2(d)` exactly (integer arithmetic);
  2. check Newton at `k = n−1` directly in exact rationals;
  3. check the equivalence with `k = 1` Newton on `d` (they must agree family by family);
  4. count equality cases and confirm every one is uniform.

Determinism: pure enumeration, no randomness. Sibling JSON carries counts only.
Runtime: a few seconds at MAXW = 6, h ≤ 5.
"""
import itertools
import json
import math
import pathlib
from fractions import Fraction
from math import comb

MAXW = 6
HS = (3, 4, 5)


def esymm(ws, r):
    if r < 0 or r > len(ws):
        return 0
    return sum(math.prod(c) for c in itertools.combinations(ws, r))


def newton_holds(ws, k, strict_compare):
    """Newton at index k: (e_k/C(n,k))^2 vs (e_{k-1}/C(n,k-1))*(e_{k+1}/C(n,k+1))."""
    n = len(ws)
    lhs = Fraction(esymm(ws, k), comb(n, k)) ** 2
    rhs = Fraction(esymm(ws, k - 1), comb(n, k - 1)) * Fraction(esymm(ws, k + 1), comb(n, k + 1))
    return strict_compare(lhs, rhs), lhs, rhs


def main():
    ident_fail = 0
    newton_viol = 0
    equiv_mismatch = 0
    eq_total = 0
    eq_nonuniform = 0
    fams = 0
    cells = []
    for h in HS:
        cell_viol = cell_fail = cell_eq = 0
        for ws in itertools.product(range(1, MAXW + 1), repeat=h):
            fams += 1
            # cofactors d_i = product of the others
            d = [math.prod(ws[:i] + ws[i + 1:]) for i in range(h)]
            e_nm1 = esymm(ws, h - 1)
            e_nm2 = esymm(ws, h - 2)
            e_n = esymm(ws, h)
            # (1) the two cofactor identities
            if e_nm1 != esymm(d, 1) or e_nm2 * e_n != esymm(d, 2):
                ident_fail += 1
                cell_fail += 1
                continue
            # (2) Newton at k = n-1, directly
            ok_top, l_top, r_top = newton_holds(ws, h - 1, lambda a, b: a >= b)
            if not ok_top:
                newton_viol += 1
                cell_viol += 1
            # (3) Newton at k = 1 on the cofactors — must agree family by family
            ok_c, l_c, r_c = newton_holds(d, 1, lambda a, b: a >= b)
            if ok_c != ok_top or l_top * r_c != r_top * l_c:
                equiv_mismatch += 1
            if l_top == r_top:
                cell_eq += 1
                if len(set(ws)) != 1:
                    eq_nonuniform += 1
        eq_total += cell_eq
        cells.append({"h": h, "families": MAXW ** h, "violations": cell_viol,
                      "identity_failures": cell_fail, "equality": cell_eq})

    out = {
        "max_weight": MAXW, "lengths": list(HS), "families": fams, "cells": cells,
        "identity_failures": ident_fail,
        "newton_violations_at_k_eq_n_minus_1": newton_viol,
        "equivalence_mismatches": equiv_mismatch,
        "equality_cases": eq_total,
        "equality_nonuniform": eq_nonuniform,
    }
    out["verdict"] = ("cofactor identities hold and k=n-1 Newton holds everywhere; "
                      "equal to k=1 Newton on cofactors family by family"
                      if ident_fail == 0 and newton_viol == 0 and equiv_mismatch == 0
                      else "IDENTITY OR EQUIVALENCE FAILS")

    print(f"von-e-249: Newton at k=n-1 vs k=1 on cofactors, weights 1..{MAXW}, h in {HS}")
    print(f"  families checked                       : {fams}")
    print(f"  cofactor identity failures             : {ident_fail}")
    print(f"  Newton(k=n-1) violations               : {newton_viol}")
    print(f"  equivalence mismatches (k=n-1 vs k=1(d)): {equiv_mismatch}")
    print(f"  equality cases / non-uniform           : {eq_total} / {eq_nonuniform}")
    for c in cells:
        print(f"  h={c['h']}: {c['families']:5d} families, {c['violations']} violations, "
              f"{c['identity_failures']} identity failures, {c['equality']} equality")
    print(f"  VERDICT: {out['verdict']}")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
