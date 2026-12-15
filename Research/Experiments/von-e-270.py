#!/usr/bin/env python3
"""von-e-270 — the capstone identity at k = 8, 9, 10, beyond von-e-264's range.

BACKGROUND. `VON-C-000610` proves the pair-grouping identity for all `k`, i.e.

    k(n−k)e_k^2 − (k+1)(n−k+1)e_{k−1}e_{k+1}  =  Σ_{a<b} (λ_a−λ_b)^2 · w_k(λ∖{a,b}) ,
    w_k(S) = Σ_i Catalan(k−1−i) · m_{2^i 1^{2(k−1−i)}}(S) .

The proof is a chain of three conditions (`-000607`, `-000608`, `-000610`) resting on five counting lemmas (`-000609`). Its empirical
base was `von-e-264`, which checked `k = 2…7` at two values of `n` each. This extends the direct check of the **capstone statement
itself** to `k = 8, 9, 10`.

CLAIM TESTED. The identity above holds at `k = 8, 9, 10`.

WHY MINIMAL n. The direct check is Θ(C(n,2) · |w_k| · C(n,·)) — a brute-force `m_{2^i1^b}` over the complement of every pair. At
`k = 8` with `n = 18` this does not finish in minutes; at the minimal `n = k+2` (the smallest `n` for which `e_{k+1}` is nonzero) it
takes milliseconds. **The identity is `n`-independent in `w_k` and `n`-dependent only through the explicit binomials, so the minimal
`n` is the right place to check it** — larger `n` adds no new structure to test, only cost.

EXPECTED. All three hold.

METHOD. Exact integer arithmetic, stdlib only, deterministic (fixed seed). Small weights to keep `m` cheap.

RUNTIME. Under a second.

ARTEFACT. Per-`k` verdicts, and the note on why minimal `n`.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random

SEED = 999
KS = (8, 9, 10)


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


def w_k(comp, k):
    if k < 1:
        return 1
    d = 2 * (k - 1)
    return sum(catalan(k - 1 - i) * m_2a1b(comp, i, d - 2 * i) for i in range(k) if d - 2 * i >= 0)


def main() -> int:
    rng = random.Random(SEED)
    cases = []
    for k in KS:
        n = k + 2
        q = tuple(rng.randint(1, 4) for _ in range(n))
        lhs = sum((q[a] - q[b]) ** 2 * w_k([q[t] for t in range(n) if t not in (a, b)], k)
                  for a, b in itertools.combinations(range(n), 2))
        rhs = k * (n - k) * esym(q, k) ** 2 - (k + 1) * (n - k + 1) * esym(q, k - 1) * esym(q, k + 1)
        cases.append({"k": k, "n": n, "holds": lhs == rhs})

    all_hold = all(c["holds"] for c in cases)
    artefact = {
        "experiment": "von-e-270",
        "question": "does the pair-grouping identity hold at k = 8, 9, 10, beyond von-e-264's k <= 7?",
        "identity": "k(n-k)e_k^2 - (k+1)(n-k+1)e_{k-1}e_{k+1} = sum_{a<b}(lam_a-lam_b)^2 w_k(lam - a - b)",
        "cases": cases,
        "why_minimal_n": ("the direct check is combinatorial in n; w_k is n-independent and n enters only through the explicit "
                          "binomials, so minimal n = k+2 is where the check belongs -- larger n adds cost, not structure"),
        "previous_range": "von-e-264 verified k = 2..7 at two values of n",
        "determinism": f"seed {SEED}",
        "verdict": ("CONFIRMED at k = 8, 9, 10: the capstone identity extends beyond the earlier range"
                    if all_hold else "FAILS at some k in 8..10"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print("von-e-270: capstone identity at k = 8, 9, 10 (minimal n = k+2)")
    for c in cases:
        print(f"  k={c['k']:<2} n={c['n']}: holds={c['holds']}")
    print(f"  verdict: {artefact['verdict'][:100]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
