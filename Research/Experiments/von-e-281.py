#!/usr/bin/env python3
"""Is the capstone (`-000611`) true in `esymmSub`/`mShape` vocabulary, and at which `n`?

The capstone is

    k(n−k)e_k² − (k+1)(n−k+1)e_{k−1}e_{k+1}  =  Σ_{a<b} (λ_a − λ_b)² · w_k(λ ∖ {a,b})

with `w_k(S) = Σ_{i=0}^{k−1} Catalan(k−1−i) · m_{2^i 1^{2(k−1−i)}}(S)`. `-000609`'s toolset is now **5 of 5** (`-000645`), so this is the
last thing between the paper's §2 and the library — and before any formalisation begins the statement must be checked in the notation the
proof will use, exactly as `von-e-276`/`von-e-280` did for lemmas 4 and 5 (`-000643`).

**What is computed, from the definitions, with no reference to `-000611`'s derivation**:

    e_r(U)      = Σ_{A ⊆ U, |A|=r} ∏_{a∈A} λ(a)
    mshape(U,i,b) = Σ_{S ⊆ U, |S|=i} (∏_{x∈S} λ(x)²) · Σ_{T ⊆ U∖S, |T|=b} ∏_{y∈T} λ(y)
    Catalan(j)  = C(2j,j)/(j+1)

**Three failure modes this catches**: a wrong Catalan offset in `w_k`, a wrong exponent shape (`2^i 1^{2(k−1−i)}` rather than something else), and
a `k`/`n` role confusion in the leading coefficient.

`n = k+2` is checked separately because `-000611` records it as the strongest single instance — at `n = k+2` the complement of each pair has
exactly `k` elements, so `w_k` is evaluated where its support condition `i + 2(k−1−i) ≤ k` actually bites.
**`i + 2(k−1−i) ≤ k` simplifies to `i ≥ k−2`, so exactly two terms survive — the last two — for every `k`.**
**An earlier version of this script computed the surviving count with `2(k−1−i) ≤ comp_size`, which omits the `i` pairs and so gives the wrong
condition `i ≥ ⌈(k−2)/2⌉`. It reported 2, 2, 3, 3, 4, 4 for `k = 2..7`; the correct condition gives 2, 2, 2, 2, 2, 2, and direct `mshape`
evaluation confirms exactly two nonzero terms for every `k = 2..7` (`VON-C-000657`).** The counts are printed rather than asserted — which is
what made the discrepancy visible — but **printing a count computed from a wrong condition only makes the wrong condition visible, not the
truth.** A test that only ran `n ≫ k` would never exercise that boundary at all.

Weights are `λ(x) = 2 + 3x`: positive, distinct, so no product vanishes and no symmetry hides an index error.
Deterministic, stdlib only. Artefact written beside this script.
"""
import itertools
import json
import pathlib
from math import comb


def w(x: int) -> int:
    return 2 + 3 * x


def prod_w(S) -> int:
    p = 1
    for x in S:
        p *= w(x)
    return p


def prod_sq(S) -> int:
    p = 1
    for x in S:
        p *= w(x) ** 2
    return p


def psc(k: int, items):
    if k > len(items) or k < 0:
        return []
    return [frozenset(c) for c in itertools.combinations(sorted(items), k)]


def esymm(r: int, U) -> int:
    return sum(prod_w(A) for A in psc(r, U))


def mshape(U, i: int, b: int) -> int:
    total = 0
    for S in psc(i, U):
        total += prod_sq(S) * sum(prod_w(T) for T in psc(b, U - S))
    return total


def catalan(j: int) -> int:
    return comb(2 * j, j) // (j + 1)


def wk(U, k: int) -> int:
    return sum(catalan(k - 1 - i) * mshape(U, i, 2 * (k - 1 - i)) for i in range(0, k))


def main() -> None:
    checks = 0
    fail = 0
    failures = []
    nonzero = 0
    boundary_checks = 0
    boundary_nonzero = 0
    extremal = None
    wk_terms_used = {}

    for k in range(2, 6):
        for n in range(k, k + 5):          # k ≤ n, including the boundary n = k+2 and below/above
            U = frozenset(range(n))
            checks += 1
            lhs = k * (n - k) * esymm(k, U) ** 2 - (k + 1) * (n - k + 1) * esymm(k - 1, U) * esymm(k + 1, U)
            rhs = 0
            for a, b in itertools.combinations(sorted(U), 2):
                comp = U - {a, b}
                rhs += (w(a) - w(b)) ** 2 * wk(comp, k)
            if lhs != rhs:
                fail += 1
                if len(failures) < 6:
                    failures.append({"k": k, "n": n, "lhs": lhs, "rhs": rhs})
                continue
            if lhs == 0:
                # e_{k+1} = 0 at n = k, so both sides vanish there. A zero at n > k means the
                # test exercised nothing and is counted as a failure.
                if n > k:
                    fail += 1
                    if len(failures) < 6:
                        failures.append({"k": k, "n": n, "lhs": lhs, "rhs": rhs, "unexplained_zero": True})
                continue
            if lhs != 0:
                nonzero += 1
                if extremal is None or abs(lhs) > abs(extremal["lhs"]):
                    extremal = {"k": k, "n": n, "lhs": lhs}
            if n == k + 2:
                boundary_checks += 1
                if lhs != 0:
                    boundary_nonzero += 1
                # how many Catalan terms actually survive in w_k at this boundary?
                # COMPUTED FROM THE DATA, not restated from a formula: a count derived
                # from the support condition only shows the condition is self-consistent
                # (VON-C-000657).
                comp_size = n - 2
                used_pred = sum(1 for i in range(0, k) if i + 2 * (k - 1 - i) <= comp_size)
                probe = frozenset(range(comp_size))
                used_actual = sum(1 for i in range(0, k) if mshape(probe, i, 2 * (k - 1 - i)) != 0)
                if used_actual != used_pred:
                    fail += 1
                    if len(failures) < 6:
                        failures.append({"k": k, "n": n, "surviving_pred": used_pred,
                                         "surviving_actual": used_actual,
                                         "condition_disagrees_with_data": True})
                wk_terms_used[f"k={k}"] = used_actual

    out = {
        "experiment": "von-e-281",
        "question": "is -000611's capstone true in esymmSub/mShape vocabulary?",
        "claim": "k(n-k)e_k^2 - (k+1)(n-k+1)e_{k-1}e_{k+1} = sum_{a<b} (l_a-l_b)^2 * w_k(l minus {a,b})",
        "wk_definition": "w_k(S) = sum_{i=0}^{k-1} Catalan(k-1-i) * mshape(S, i, 2(k-1-i))",
        "weights": "lambda(x) = 2 + 3x",
        "range": {"k": [2, 5], "n": ["k", "k+4"]},
        "checks": checks,
        "nonzero": nonzero,
        "failures": fail,
        "zero_rule": "e_{k+1} = 0 at n = k, so both sides vanish only there; a zero at n > k is counted as a failure",
        "failure_samples": failures,
        "boundary_n_eq_k_plus_2": {"checks": boundary_checks, "nonzero": boundary_nonzero,
                                   "surviving_wk_terms": wk_terms_used,
                                   "note": "at n = k+2 the complement has k elements, so only the i with 2(k-1-i) <= k survive"},
        "extremal_witness": extremal,
        "verdict": "PASS" if fail == 0 else "FAIL",
    }
    print(f"von-e-281  checks={checks}  nonzero={nonzero}  fail={fail}")
    if extremal:
        print(f"  largest: k={extremal['k']} n={extremal['n']} -> {extremal['lhs']}")
    print(f"  boundary n=k+2: {boundary_checks} checks, {boundary_nonzero} nonzero, "
          f"surviving w_k terms {wk_terms_used}")
    for f_ in failures:
        print(f"  FAIL {f_}")
    print(f"  verdict: {out['verdict']}")
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
