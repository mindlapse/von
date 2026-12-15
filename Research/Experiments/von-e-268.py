#!/usr/bin/env python3
"""von-e-268 — condition (i) PROVED: three elementary steps, no induction.

BACKGROUND. `VON-C-000605` isolated three conditions equivalent to the pair-grouping identity; the key one, condition (i), is

    (i)   Σ_a λ_a² · w_k(λ∖{a})  =  k·e_k² − (k+1)·e_{k−1}e_{k+1}

with `w_k = Σ_i Catalan(k−1−i)·m_{2^i 1^{2(k−1−i)}}`. `VON-C-000606` reduced it to a coefficient comparison but left the comparison
unproved. This experiment verifies the three steps that close it.

THE PROOF, in full.

  Step 1 (counting, `VON-C-000606`).  Σ_a λ_a²·m_{2^i 1^b}(λ∖{a}) = (i+1)·m_{2^{i+1}1^b}(λ).
      A monomial with `i+1` squared indices is produced once per squared index.

  Step 2 (monomial expansion of the two `e`-products).  Writing a pair `(A,B)` of index sets, the monomial of `e_k²` has exponent 2 on
  `A∩B` and 1 on `A△B`; given the squared set (size `s`) and symmetric difference (size `2k−2s`), the free choice is `A∖B` of size
  `k−s`, giving `C(2k−2s, k−s)` pairs. With `m = k−s`:

      e_k²            = Σ_{m=0}^{k} C(2m, m)   · m_{2^{k−m} 1^{2m}}
      e_{k−1}e_{k+1}  = Σ_{m=0}^{k} C(2m, m−1) · m_{2^{k−m} 1^{2m}}        (C(2m,−1) := 0)

  Step 3 (the binomial identity).

      k·C(2m,m) − (k+1)·C(2m,m−1)  =  C(2m,m)·[k − (k+1)m/(m+1)]
                                    =  C(2m,m)·(k−m)/(m+1)
                                    =  (k−m)·Catalan(m) .

  Combining:  k·e_k² − (k+1)·e_{k−1}e_{k+1} = Σ_{m=0}^{k} (k−m)·Catalan(m)·m_{2^{k−m}1^{2m}}
                                            = Σ_{j=1}^{k} j·Catalan(k−j)·m_{2^j 1^{2(k−j)}}      [j = k−m]

  and by Step 1 that is exactly `Σ_a λ_a²·w_k(λ∖{a})`. **So (i) holds, and its right side is a sum of non-negative terms, hence
  `k·e_k² ≥ (k+1)·e_{k−1}e_{k+1}` for non-negative weights.**

WHY IT MATTERS. This is a complete, elementary proof of one of the three conditions, with no induction, no companion families and no
analysis. The `Catalan` numbers appear as the value of `k·C(2m,m) − (k+1)·C(2m,m−1)`, which is *why* they are there rather than a
mystery of the fit. **The inequality obtained is weaker than Newton's** (Newton carries the `(n−k)` and `(n−k+1)` factors) and must not
be described as Newton's inequality.

EXPECTED. All three steps hold.

METHOD. Exact integer arithmetic, random weights, stdlib only. Deterministic (fixed seed).

RUNTIME. Under a second.

ARTEFACT. Per-step verdicts and the binomial identity check.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random
from math import comb

SEED = 268
POINTS = 6


def m_2a1b(comp, a, b):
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

    step1, step2a, step2b = True, True, True
    for k in range(1, 8):
        n = 2 * k + 1
        for _ in range(POINTS):
            lam = [rng.randint(1, 8) for _ in range(n)]
            # step 2a
            s = sum(comb(2 * m, m) * m_2a1b(lam, k - m, 2 * m) for m in range(0, k + 1))
            step2a &= (s == esym(lam, k) ** 2)
            # step 2b
            s2 = sum((comb(2 * m, m - 1) if m >= 1 else 0) * m_2a1b(lam, k - m, 2 * m)
                     for m in range(0, k + 1))
            step2b &= (s2 == esym(lam, k - 1) * esym(lam, k + 1))
            # step 1, on the shapes that occur
            for m in range(0, k + 1):
                i, b = k - m, 2 * m
                if i + b + 1 <= n:
                    lhs = sum(lam[a] ** 2 * m_2a1b([lam[t] for t in range(n) if t != a], i, b)
                              for a in range(n))
                    step1 &= (lhs == (i + 1) * m_2a1b(lam, i + 1, b))

    step3 = all(k * comb(2 * m, m) - (k + 1) * (comb(2 * m, m - 1) if m >= 1 else 0) == (k - m) * catalan(m)
                for k in range(1, 11) for m in range(0, k + 1))

    # the assembled statement of condition (i)
    cond_i = True
    for k in range(2, 8):
        n = 2 * k + 1
        for _ in range(POINTS):
            lam = [rng.randint(1, 8) for _ in range(n)]
            w_sum = sum(lam[a] ** 2 * sum(catalan(k - 1 - i) * m_2a1b(
                [lam[t] for t in range(n) if t != a], i, 2 * (k - 1 - i))
                for i in range(0, k) if 2 * (k - 1 - i) >= 0) for a in range(n))
            cond_i &= (w_sum == k * esym(lam, k) ** 2 - (k + 1) * esym(lam, k - 1) * esym(lam, k + 1))

    all_ok = step1 and step2a and step2b and step3 and cond_i
    artefact = {
        "experiment": "von-e-268",
        "question": "is condition (i) provable by the three elementary steps, with no induction?",
        "step1_counting": "sum_a lam_a^2 m_{2^i 1^b}(lam minus a) = (i+1) m_{2^{i+1} 1^b}(lam)",
        "step2_expansions": ["e_k^2 = sum_m C(2m,m) m_{2^{k-m} 1^{2m}}",
                            "e_{k-1}e_{k+1} = sum_m C(2m,m-1) m_{2^{k-m} 1^{2m}}"],
        "step3_binomial": "k C(2m,m) - (k+1) C(2m,m-1) = (k-m) Catalan(m)",
        "verdicts": {"step1": step1, "step2_e_k_sq": step2a, "step2_e_prod": step2b,
                     "step3": step3, "condition_i_assembled": cond_i},
        "conclusion": ("PROVED: condition (i) follows from three elementary steps, so sum_a lam_a^2 w_k(complement of a) = "
                      "k e_k^2 - (k+1) e_{k-1} e_{k+1} for all k; the right side is a sum of non-negative terms, giving "
                      "k e_k^2 >= (k+1) e_{k-1} e_{k+1} for non-negative weights -- WEAKER than Newton, which also carries "
                      "the (n-k) and (n-k+1) factors"),
        "determinism": f"seed {SEED}, {POINTS} points per k",
        "verdict": ("CONDITION (i) PROVED" if all_ok else "some step FAILS"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print("von-e-268: condition (i), three elementary steps")
    print(f"  step 1 (counting identity):              {step1}")
    print(f"  step 2a (e_k^2 expansion):               {step2a}")
    print(f"  step 2b (e_{{k-1}}e_{{k+1}} expansion):        {step2b}")
    print(f"  step 3 (binomial identity):              {step3}")
    print(f"  condition (i) assembled:                 {cond_i}")
    print(f"  verdict: {artefact['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
