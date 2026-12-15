#!/usr/bin/env python3
"""von-e-269 — the pair lemma that condition (iii) needs.

BACKGROUND. `VON-C-000607` and `-000608` proved conditions (i) and (ii) with singleton lemmas. Condition (iii),

    (iii)   G_k − 2·Σ_a λ_a·w_k(λ∖{a})  =  [x¹](D_k) ,      G_k = Σ_{a<b}(λ_a−λ_b)²·v_k(complement) ,

is the one that carries a pair sum, so it needs the pair analogue.

CLAIM TESTED. Expanding `(λ_a−λ_b)² = λ_a² − 2λ_aλ_b + λ_b²` and using symmetry, plus two counting lemmas:

    Σ_{a<b} λ_aλ_b · m_{2^i1^b}(λ∖{a,b})  =  C(b+2, 2) · m_{2^i 1^{b+2}}(λ)
    Σ_{a≠b} λ_a²   · m_{2^i1^b}(λ∖{a,b})  =  (i+1)(n−i−1−b) · m_{2^{i+1} 1^b}(λ)

the combined object is

    Σ_{a<b} (λ_a−λ_b)² · m_{2^i1^b}(λ∖{a,b})  =  (i+1)(n−i−1−b)·m_{2^{i+1}1^b}(λ)  −  2·C(b+2,2)·m_{2^i1^{b+2}}(λ) .

WHY IT MATTERS. This puts condition (iii) in the same shape as (i) and (ii): a finite comparison of monomial-basis coefficients against an
`e`-product expansion. With `b = 2k−3−2i` (because `v_k` has odd degree `2k−3`) every term has degree `2k−1`, matching
`[x¹](D_k) = [2k(N−k) − (k+1)(N−k+1)]e_{k−1}e_k − (k+1)(N−k+1)e_{k−2}e_{k+1}`.

A NOTE ON THE INTERMEDIATE. The `λ_a²` version **as an unordered-pair identity is false**: only one end of each pair carries the
square, so `Σ_{a<b}λ_a²·f` is asymmetric. Its correct form is over ordered pairs `a ≠ b` (equivalently half of that on unordered pairs),
and the symmetry is restored only when the `−2λ_aλ_b` term is added. **Recording the combined form rather than the intermediate is what
makes the statement true** — the intermediate is not a lemma, it is half of one.

EXPECTED. The combined identity holds; the `λ_aλ_b` identity holds; the asymmetric `λ_a²` identity does NOT hold as an unordered-pair
statement (this is recorded deliberately, as a check on the shape).

METHOD. Exact integer arithmetic, random weights, stdlib only. Deterministic (fixed seed).

RUNTIME. Under a second.

ARTEFACT. Per-case verdicts for all three statements.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random
from math import comb

SEED = 269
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


def main() -> int:
    rng = random.Random(SEED)
    cases = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (0, 2), (2, 1)]

    lam_lam_ok = lam2_unordered_fails = combined_ok = True
    detail = []
    for (i, b) in cases:
        n = i + b + 4
        ok1 = ok2 = ok3 = True
        for _ in range(POINTS):
            lam = [rng.randint(1, 15) for _ in range(n)]
            pairs = list(itertools.combinations(range(n), 2))
            comp = lambda a, c: [lam[t] for t in range(n) if t not in (a, c)]

            # 1: lam_a lam_b
            s = sum(lam[a] * lam[c] * m_2a1b(comp(a, c), i, b) for a, c in pairs)
            ok1 &= (s == comb(b + 2, 2) * m_2a1b(lam, i, b + 2))

            # 2: the asymmetric lam_a^2 statement, over unordered pairs
            s2 = sum(lam[a] ** 2 * m_2a1b(comp(a, c), i, b) for a, c in pairs)
            ok2 &= (2 * s2 == (i + 1) * (n - i - 1 - b) * m_2a1b(lam, i + 1, b))

            # 3: the combined identity
            s3 = sum((lam[a] - lam[c]) ** 2 * m_2a1b(comp(a, c), i, b) for a, c in pairs)
            ok3 &= (s3 == (i + 1) * (n - i - 1 - b) * m_2a1b(lam, i + 1, b)
                    - 2 * comb(b + 2, 2) * m_2a1b(lam, i, b + 2))
        lam_lam_ok &= ok1
        lam2_unordered_fails &= (not ok2)      # expected to fail: recorded deliberately
        combined_ok &= ok3
        detail.append({"i": i, "b": b, "n": n, "lam_lam": ok1, "lam2_unordered": ok2, "combined": ok3})

    artefact = {
        "experiment": "von-e-269",
        "question": "what is the pair analogue of the singleton lemma, as needed by condition (iii)?",
        "lam_lam_lemma": "sum_{a<b} lam_a lam_b m_{2^i1^b}(lam-a-b) = C(b+2,2) m_{2^i 1^{b+2}}",
        "combined_lemma": ("sum_{a<b} (lam_a-lam_b)^2 m_{2^i1^b}(lam-a-b) = (i+1)(n-i-1-b) m_{2^{i+1}1^b} "
                          "- 2 C(b+2,2) m_{2^i 1^{b+2}}"),
        "asymmetric_warning": ("the lam_a^2 statement over UNORDERED pairs is false -- only one end of each pair carries the square; "
                              "its correct form is over ordered pairs a != b, and symmetry is restored only by the -2 lam_a lam_b term"),
        "cases": detail,
        "lam_lam_holds": lam_lam_ok,
        "lam2_unordered_fails_as_expected": lam2_unordered_fails,
        "combined_holds": combined_ok,
        "determinism": f"seed {SEED}, {POINTS} points per case",
        "verdict": ("CONFIRMED: the combined pair lemma holds and the asymmetric intermediate is correctly recorded as false"
                    if (lam_lam_ok and combined_ok and lam2_unordered_fails)
                    else "unexpected outcome on one of the three statements"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print("von-e-269: the pair lemma for condition (iii)")
    for d in detail:
        print(f"  i={d['i']} b={d['b']} n={d['n']}: lam_lam={d['lam_lam']}  "
              f"lam2_unordered={d['lam2_unordered']} (expect False)  combined={d['combined']}")
    print(f"  verdict: {artefact['verdict'][:110]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
