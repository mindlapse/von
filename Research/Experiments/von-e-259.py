#!/usr/bin/env python3
"""von-e-259 — Step 3 of #890 decomposed: the pair sum over ALL pairs, minus the diagonal.

BACKGROUND. `VON-C-000582` gave `B_2`'s power-sum form and `VON-C-000583` named the obstacle to proving it: `B_2` sums over
unordered pairs and the inner sum runs over `s.erase i`, so a `j ≠ i` diagonal correction would have to be tracked through the
whole expansion. This experiment verifies the decomposition that removes it — compute the sum over ALL pairs and subtract the
diagonal afterwards, so neither piece contains an `erase`.

CLAIM TESTED. With `f(i,j) = (x i)(x j)·((n−2)(p_2 − (x i)² − (x j)²) − (p_1 − x i − x j)²)` and `n = |s|`,

    (A)  Σ_i Σ_{j∈s} f(i,j)  =  −p_1⁴ + (n+2)p_1²p_2 − 2p_2² − 2(n−1)p_1p_3
    (B)  Σ_i f(i,i)          =  (n−2)p_2² − p_1²p_2 + 4p_1p_3 − 2n·p_4
    (C)  (A) − (B)           =  −p_1⁴ + (n+3)p_1²p_2 − n·p_2² − 2(n+1)p_1p_3 + 2n·p_4  =  2·B_2

(C) is exactly `2·B_2`, which is the factor-2 form `#890` needs over ℤ since `B_2` begins `−½p_1⁴`.

METHOD. Exact integer arithmetic at random integer points, for several `n`. Pure stdlib.

RUNTIME. Under a second. Deterministic (fixed seed).

ARTEFACT. Mismatch counts for (A), (B) and (A)−(B) per `n`, and one worked point.
"""
from __future__ import annotations

import json
import pathlib
import random

SEED = 3
NS = [4, 5, 6, 7]
PTS = 300


def main() -> int:
    rng = random.Random(SEED)
    result = {}
    all_ok = True
    worked = None
    for n in NS:
        bad_a = bad_b = bad_c = 0
        for _ in range(PTS):
            lam = [rng.randint(0, 25) for _ in range(n)]
            p1 = sum(lam)
            p2 = sum(v * v for v in lam)
            p3 = sum(v ** 3 for v in lam)
            p4 = sum(v ** 4 for v in lam)

            def f(i, j):
                return lam[i] * lam[j] * (
                    (n - 2) * (p2 - lam[i] ** 2 - lam[j] ** 2) - (p1 - lam[i] - lam[j]) ** 2
                )

            a = sum(f(i, j) for i in range(n) for j in range(n))
            b = sum(f(i, i) for i in range(n))
            ta = -p1 ** 4 + (n + 2) * p1 ** 2 * p2 - 2 * p2 ** 2 - 2 * (n - 1) * p1 * p3
            tb = (n - 2) * p2 ** 2 - p1 ** 2 * p2 + 4 * p1 * p3 - 2 * n * p4
            tc = -p1 ** 4 + (n + 3) * p1 ** 2 * p2 - n * p2 ** 2 - 2 * (n + 1) * p1 * p3 + 2 * n * p4
            if a != ta:
                bad_a += 1
            if b != tb:
                bad_b += 1
            if a - b != tc:
                bad_c += 1
            if worked is None:
                worked = {"n": n, "lambda": lam, "A": a, "B": b, "A_minus_B": a - b}
        all_ok &= (bad_a == 0 and bad_b == 0 and bad_c == 0)
        result[str(n)] = {
            "points": PTS,
            "A_mismatches": bad_a,
            "B_mismatches": bad_b,
            "A_minus_B_mismatches": bad_c,
        }

    artefact = {
        "experiment": "von-e-259",
        "claim": "2*B_2 = (sum over all ordered pairs) - (diagonal), each piece free of Finset.erase",
        "closed_forms": {
            "A_all_pairs": "-p1^4 + (n+2) p1^2 p2 - 2 p2^2 - 2(n-1) p1 p3",
            "B_diagonal": "(n-2) p2^2 - p1^2 p2 + 4 p1 p3 - 2n p4",
            "A_minus_B_is_2B2": "-p1^4 + (n+3) p1^2 p2 - n p2^2 - 2(n+1) p1 p3 + 2n p4",
        },
        "parameters": {"seed": SEED, "points_per_n": PTS, "n": NS},
        "result": result,
        "worked_point": worked,
        "verdict": ("all three closed forms confirmed at every point and every n; the erase is confined to nothing at all — "
                    "2*B_2 is (all ordered pairs) minus (diagonal)" if all_ok else "MISMATCH"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print(f"von-e-259: decomposition of 2*B_2, seed {SEED}, exact integers, {PTS} points per n")
    for n in NS:
        v = result[str(n)]
        print(f"  n={n}: A bad={v['A_mismatches']}  B bad={v['B_mismatches']}  (A-B) bad={v['A_minus_B_mismatches']}")
    print(f"  worked point: {worked}")
    print(f"  verdict: {artefact['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
