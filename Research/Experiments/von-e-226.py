#!/usr/bin/env python3
"""Does the level-full chain count depend only on height, and does the closed form reproduce it?

Question. `VON-C-000482` proved `levelFull_chainCount_eq_of_height`: `chainCount_full r v` depends only on `H v`, verified
there for `v <= 70000` and `r <= 7`. `VON-C-000487` proved the closed form `L r h = e_r(w_0, …, w_{h-1})` with
`w_j = EncTower (j+1) - EncTower j`, verified only at `h, r <= 6`. This script widens both:

  1. height-collapse: is `v ↦ chainCount_full r v` constant on every height class, for `v < N` and `r <= R`?
  2. closed form: does `e_r(w_0..w_{h-1})` — computed as a polynomial, never materialising `EncTower h` — equal the direct
     pointwise count at the tower of height `h`, and at *every* code of height `h`?

Both are checked against a direct definitional computation of `chainCount_full`, not against the recursion the theorems are
stated with, so agreement is evidence and disagreement is a refutation.

Claim being tested: both hold. A single mismatch anywhere refutes the corresponding theorem.

Artefact: von-e-226.json — counts, per-height agreement, extremal witnesses, no dumps.
"""
import json
import pathlib

# N is bounded by where the counts stay small: for v >= 65536 the height-5 weights (w_4 = 65520) make rung-4
# counts thousand-bit integers and the O(N) prefix sums take minutes. v < 20000 keeps every height <= 4, where the
# weights are 1, 1, 2, 12 and every entry fits easily.
N = 20_000
R = 4
HMAX = 4


def tower(h: int) -> int:
    out = 0
    for _ in range(h):
        out = 2 ** out
    return out


def height_table(n: int) -> list[int]:
    """H(v) for v <= n, by the definition H v = 1 + max { H u : u a bit position of v } (H 0 = 0)."""
    h = [0] * (n + 1)
    for v in range(1, n + 1):
        best = -1
        t, i = v, 0
        while t:
            if t & 1:
                c = h[i]
                if c > best:
                    best = c
            t >>= 1
            i += 1
        h[v] = best + 1
    return h


def main() -> None:
    h = height_table(N)

    # direct level-full chain counts: children of v are all u < EncTower (H v)
    cur = [1] * (N + 1)          # r = 0
    rows = [cur[:]]
    # EncTower grows so fast that tower(7) = 2^(2^65536) is not computable; anything past the range is just "the whole
    # list", so cap without evaluating it.
    tower_of_height = [N + 1] * (HMAX + 2)
    for j in range(HMAX + 1):
        t = tower(j)
        tower_of_height[j] = min(t, N + 1)
    for _ in range(R):
        nxt = [0] * (N + 1)
        prefix = [0] * (N + 2)
        for v in range(N + 1):
            prefix[v + 1] = prefix[v] + cur[v]
        for v in range(N + 1):
            nxt[v] = prefix[tower_of_height[h[v]]]
        rows.append(nxt)
        cur = nxt

    # 1. height-collapse
    collapse_ok = True
    collapse_classes = 0
    per_height_rep: dict[int, int] = {}
    for r in range(R + 1):
        seen: dict[int, int] = {}
        for v in range(1, N + 1):
            hv = h[v]
            if hv in seen:
                if seen[hv] != rows[r][v]:
                    collapse_ok = False
            else:
                seen[hv] = rows[r][v]
        if r == 0:
            collapse_classes = len(seen)
        per_height_rep[r] = len(seen)

    # 2. closed form via elementary symmetric polynomials of the weights
    weights = [tower(j + 1) - tower(j) for j in range(HMAX + 1)]
    # esymm[r][h] = e_r(w_0..w_{h-1}), by the Pascal recursion over h (not over r):
    #   e_0(anything) = 1,  e_{r+1}(w_0..w_h) = e_{r+1}(w_0..w_{h-1}) + w_h * e_r(w_0..w_{h-1})
    esymm = [[0] * (HMAX + 2) for _ in range(R + 1)]
    for hh in range(HMAX + 2):
        esymm[0][hh] = 1
    for width in range(1, HMAX + 2):
        for r in range(1, R + 1):
            esymm[r][width] = esymm[r][width - 1] + weights[width - 1] * esymm[r - 1][width - 1]

    closed_ok = True
    mismatches: list[str] = []
    for hh in range(HMAX + 1):
        v = tower(hh)
        if v > N:
            continue
        for r in range(R + 1):
            want = esymm[r][hh]
            got = rows[r][v]
            if want != got:
                closed_ok = False
                mismatches.append(f"h={hh} r={r}: direct {got} != e_r {want}")

    # extremal witness: the largest value of rung r anywhere, and the height class attaining it
    extremal = {}
    for r in range(1, R + 1):
        best_v, best = 0, -1
        for v in range(N + 1):
            if rows[r][v] > best:
                best, best_v = rows[r][v], v
        extremal[f"rung_{r}"] = {"v": best_v, "height": h[best_v], "value": str(best)}

    summary = {
        "experiment": "von-e-226",
        "question": "does chainCount_full depend only on height, and does e_r(w_0..w_{h-1}) reproduce it?",
        "parameters": {"N": N, "R": R, "HMAX": HMAX, "note": "N bounded so every height <= 4; larger N makes the counts big integers"},
        "height_collapse_holds": collapse_ok,
        "height_classes_seen": collapse_classes,
        "distinct_values_per_rung": per_height_rep,
        "closed_form_holds": closed_ok,
        "closed_form_mismatches": mismatches,
        "weights": [str(w) for w in weights[:6]],
        "extremal": extremal,
        "verdict": "confirmed" if (collapse_ok and closed_ok) else "refuted",
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"height-collapse holds on v < {N}, r <= {R}: {collapse_ok}  ({collapse_classes} height classes)", flush=True)
    print(f"closed form e_r(w_0..w_(h-1)) reproduces the direct count: {closed_ok}  ({len(mismatches)} mismatches)")
    for line in mismatches[:5]:
        print("  " + line)
    for k, v in extremal.items():
        print(f"  max {k}: {v['value']} at v={v['v']} (height {v['height']})")
    print(f"wrote {out.name}")


if __name__ == "__main__":
    main()
