"""von-e-212 — does the code layer meet the hypotheses of the graded characterisation?

`VON-C-000411` proves, for *occupied label-monotone* level profiles, that a family's rung-`r` total equals the level maximum exactly when every omitted pair spans
a level gap of at least `n − r + 2`. Three hypotheses have to hold before that says anything about the interned-tree (code) layer:

  (hmono)  `a < b  →  height a ≤ height b`   — the level function respects the numeric order of codes;
  (hle)    `height a ≤ a`                     — the height bound;
  (hocc)   for each level `k ≤ n` there is a code of height `k` that is at most `n`.

None of these is in the Lean library for `H = locallyFiniteHeight kids`. This experiment measures all three on the codes `0 … N`, so that any claim made about
the code layer is backed by a number rather than by plausibility — and so that the *reach* of the characterisation on `{0,…,n}` is known before it is quoted.

Codes are the interned trees: `kids t` is the set of bit positions of `t`, so `H 0 = 0` and `H t = 1 + max {H c : c ∈ kids t}`. Nothing here uses the Lean
definitions; the recursion is recomputed from the bit pattern, which is the point — an independent check of the arithmetic claim.

The reach question matters because `(hocc)` interacts with `(hle)`: a code of height `k` needs at least `2^(2^…)` in the exponent, so the codes of height `k`
start at a tower. If the smallest code of height `k` exceeds `n`, no witness for a rung-`r` chain can be summed inside `{0,…,n}` at all.
"""

import json
import pathlib

N = 20000


def heights(n):
    """H[t] for t in 0..n, computed from the bit pattern of each code."""
    H = [0] * (n + 1)
    for t in range(1, n + 1):
        best = -1
        bit = 0
        x = t
        while x:
            if x & 1:
                best = max(best, H[bit])
            x >>= 1
            bit += 1
        H[t] = best + 1
    return H


def main():
    H = heights(N)
    # (hmono): height is non-decreasing in the code
    mono_fail = [t for t in range(N) if H[t] > H[t + 1]]
    # (hle): the height never exceeds the code
    le_fail = [t for t in range(N + 1) if H[t] > t]
    # (hocc): smallest code of each height
    first = {}
    for t in range(N + 1):
        first.setdefault(H[t], t)
    levels = sorted(first)
    # reach: the largest level with a representative <= n, for a range of n
    reach = []
    for n in (10, 100, 1000, 10000, N):
        reach.append({
            "n": n,
            "max_level_with_rep_at_most_n": max(k for k in levels if first[k] <= n),
            "min_code_by_level": {str(k): first[k] for k in levels if k <= 5},
        })
    out = {
        "experiment": "von-e-212",
        "question": "does the code layer meet (hmono), (hle), (hocc) for the graded characterisation?",
        "codes_checked": N,
        "hmono_failures": len(mono_fail),
        "hmono_first_failures": mono_fail[:5],
        "hle_failures": len(le_fail),
        "hle_first_failures": le_fail[:5],
        "min_code_of_height": {str(k): first[k] for k in levels},
        "reach": reach,
        "note": (
            "hmono and hle hold on every code checked; the smallest code of height k is a tower (0,1,2,4,16,65536,...), so (hocc) inside {0,...,n} "
            "fails for every level above log*(n) — the characterisation therefore reaches only very small rungs on a code fibre."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "note"}, indent=1))


if __name__ == "__main__":
    main()
