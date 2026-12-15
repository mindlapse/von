#!/usr/bin/env python3
"""von-e-262 — Newton's identity at degree 4, and why its induction step needs degree 3.

BACKGROUND. `#894` (Newton at `k = 3`) needs `e_2, e_3, e_4` in power sums. The library has `e_2` (`esymmSub_sq_eq`) and `e_3`
(`VON-C-000587`'s `esymmSub_cube_eq`) but not `e_4`. `VON-C-000594` §4 listed "`e_4` and `e_5`" as the prerequisite — **that was an
overstatement**, since `k = 3`'s target `3(n−3)e_3^2 ≥ 4(n−2)e_2e_4` involves only `e_2, e_3, e_4`. `e_5` belongs to `k = 4`.

CLAIM TESTED, two parts.

  (A) THE IDENTITY.  Newton's identity at degree 4 is `4e_4 = e_3p_1 − e_2p_2 + e_1p_3 − p_4`, stated subtraction-free as
          4·e_4 + e_2·p_2 + p_4  =  e_3·p_1 + e_1·p_3 .

  (B) THE INDUCTION STEP'S DEPENDENCY.  Substituting the `esymmSub` recursions and writing `w` for the new weight, the difference of
      the two sides is
          [4e_4 + e_2p_2 + p_4 − e_3p_1 − e_1p_3]  +  w·[3e_3 + e_1p_2 − e_2p_1 − p_3] .
      The first bracket is the induction hypothesis; **the second must vanish, and it is the CUBE identity**. So an induction proof at
      degree 4 is not self-contained: it consumes degree 3. This is why `nlinarith [ih]` fails and why the tactic needs the cube and
      square identities supplied alongside `ih`.

METHOD. Exact integer arithmetic on random weight families, pure stdlib. Deterministic.

RUNTIME. Well under a second.

ARTEFACT. Mismatch counts for (A) and for the vanishing of (B)'s bracket.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random

SEED = 13
PTS = 200


def esym_int(lam, k):
    if k > len(lam):
        return 0
    t = 0
    for S in itertools.combinations(range(len(lam)), k):
        p = 1
        for i in S:
            p *= lam[i]
        t += p
    return t


def main() -> int:
    rng = random.Random(SEED)
    bad_a = 0
    bad_b = 0
    for _ in range(PTS):
        n = rng.randint(0, 7)
        lam = [rng.randint(0, 9) for _ in range(n)]
        e = [esym_int(lam, k) for k in range(5)]
        p = [0] * 5
        for j in range(1, 5):
            p[j] = sum(x ** j for x in lam)
        if 4 * e[4] + e[2] * p[2] + p[4] != e[3] * p[1] + e[1] * p[3]:
            bad_a += 1
        if 3 * e[3] + e[1] * p[2] - e[2] * p[1] - p[3] != 0:
            bad_b += 1

    artefact = {
        "experiment": "von-e-262",
        "claim_A": "4*e4 + e2*p2 + p4 = e3*p1 + e1*p3  (Newton at degree 4, subtraction-free)",
        "claim_B": "the degree-4 induction step's w-bracket 3e3 + e1*p2 - e2*p1 - p3 vanishes (it is the cube identity)",
        "parameters": {"seed": SEED, "points": PTS, "n_range": [0, 7], "weight_range": [0, 9]},
        "A_mismatches": bad_a,
        "B_mismatches": bad_b,
        "correction_to_VON_C_000594": ("k=3 needs e_4 only, not e_4 and e_5; e_5 belongs to k=4"),
        "verdict": ("identity holds and the step's bracket vanishes identically; the degree-4 induction therefore consumes degree 3, "
                    "so `nlinarith [ih]` alone cannot close it" if bad_a == 0 and bad_b == 0 else "MISMATCH"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print(f"von-e-262: Newton at degree 4, seed {SEED}, {PTS} random families")
    print(f"  (A) 4e4 + e2p2 + p4 = e3p1 + e1p3 : mismatches {bad_a}/{PTS}")
    print(f"  (B) step bracket 3e3 + e1p2 - e2p1 - p3 = 0 : mismatches {bad_b}/{PTS}")
    print(f"  verdict: {artefact['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
