"""von-e-224 — where does the deficit share peak, and does the peak tend to 1?

`von-e-223` (`VON-C-000467`) measured that the deficit share is **not** monotone in the rung: it rises to a maximum and then drops, at `h = 2, 3, 4`. That raised two
questions, which are this experiment.

Q1  is the maximum always at rung `h - 1`, or was that three small cases?
Q2  what is the peak value, and is it increasing in `h`?
Q3  does rung 1's share reach `1/2`, as `VON-C-000462` bounds it?

Both quantities come from closed forms, so `h = 5` needs no enumeration:

    share(r, h) = 1 - 2^(M-1) * T_{r-1}(M) / census_r(h),     M = EncTower h
    census_r(h) = sum_{j <= h} Lc[r][j] * (EncTower (j+1) - EncTower j)
    Lc[r+1][h]  = sum_{i < h} (EncTower (i+1) - EncTower i) * Lc[r][i],   Lc[0][h] = 1
    T_n(EncTower h) = 2^(EncTower (h-1) - 1) * T_{n-1}(EncTower (h-1)),   T_0(EncTower h) = EncTower h

where `census_r` and `Lc` are `VON-C-000465`'s `sum_levelFull_chainCount` and `T` is `VON-C-000466`'s tower step.

**The two ranges.** `h <= 5` is computed exactly: the block `EncTower (h+1) <= 65536` and every quantity above is an exact integer.

`h = 6` cannot be computed exactly, because `census_6` contains `EncTower 7 = 2^(2^65536)`, an integer with about 10^19700 digits. Its block's census is dominated
by its own top block, and that gives an exact limit:

    census_r(6) = Lc[r][6] * (E - EncTower 6) + B,   E = EncTower 7,  B = sum_{j<6} Lc[r][j] * w_j
    2^(EncTower 6 - 1) / E = 1/2  exactly,  and B / (Lc[r][6] * E) < 10^(-19000)

so `share(r, 6) -> 1 - T_{r-1}(EncTower 6) / (2 * Lc[r][6])`. The `h = 6` row is labelled a limit; the `h <= 5` rows are exact. They are not mixed.

Deterministic, exact Python integers (big-int printing enabled). No randomness, no floating point except in the printed ratios.
"""

import json
import pathlib
import sys
from fractions import Fraction

sys.set_int_max_str_digits(0)


def tower(h: int) -> int:
    """EncTower h: 0, 1, 2, 4, 16, 65536, 2^65536, ... (never build beyond index 6)."""
    out = 0
    for _ in range(h):
        out = 2 ** out
    return out


def main() -> int:
    enc = [tower(h) for h in range(7)]   # indices 0..6; enc[6] = 2^65536
    rmax = 8
    hmax = 6

    # Lc[r][h] = level-full chain count of r+1 nodes at a node of height h
    Lc = [[0] * (hmax + 1) for _ in range(rmax + 1)]
    for h in range(hmax + 1):
        Lc[0][h] = 1
    for r in range(rmax):
        for h in range(1, hmax + 1):
            Lc[r + 1][h] = sum((enc[i + 1] - enc[i]) * Lc[r][i] for i in range(h))

    def census_exact(r: int, h: int) -> int:
        """sum over the whole block v < EncTower (h+1). Needs enc[h+1]; valid for h <= 5."""
        return sum(Lc[r][j] * (enc[j + 1] - enc[j]) for j in range(h + 1))

    def T(n: int, h: int) -> int:
        """sum_{w < EncTower h} codeChainCount n w, by the tower step; 0 once n >= h."""
        if n >= h:
            return 0
        acc = 1
        while n > 0:
            acc *= 2 ** (enc[h - 1] - 1)
            n -= 1
            h -= 1
        return acc * enc[h]

    exact = {}
    for h in range(1, 6):
        rows = []
        for r in range(1, h + 1):
            cen = census_exact(r, h)
            if cen == 0:
                continue
            share = Fraction(cen - 2 ** (enc[h] - 1) * T(r - 1, h), cen)
            # store the census as a digit count: the integer itself is 19735 digits at h = 5
            rows.append({"rung": r, "census_digits": len(str(cen)), "share": float(share)})
        peak = max(rows, key=lambda row: row["share"])
        exact[h] = {
            "kind": "exact",
            # descriptor, not the integer: EncTower 6 has 19729 digits and would blow both the
            # artefact summary rule and Python's default int-to-string printing limit on re-read
            "block": f"EncTower {h + 1}",
            "block_digits": len(str(enc[h + 1])),
            "rows": rows,
            "peak_rung": peak["rung"],
            "peak_share": peak["share"],
            "peak_at_h_minus_one": peak["rung"] == h - 1,
            "rung1_share": rows[0]["share"] if rows else None,
        }

    # h = 6: dominant-block limit. Exact as a limit; the finite corrections are below 10^-19000.
    limit_rows = []
    for r in range(1, 7):
        L = Lc[r][6]
        if L == 0:
            continue
        share = Fraction(2 * L - T(r - 1, 6), 2 * L)
        limit_rows.append({"rung": r, "share": float(share), "lc": None})
    limit_peak = max(limit_rows, key=lambda row: row["share"])
    limit = {
        "kind": "dominant-block limit (exact; finite corrections < 1e-19000)",
        "block": "EncTower 7 = 2^(2^65536), not representable",
        "rows": limit_rows,
        "peak_rung": limit_peak["rung"],
        "peak_share": limit_peak["share"],
        "peak_at_h_minus_one": limit_peak["rung"] == 5,
        "rung1_share": limit_rows[0]["share"] if limit_rows else None,
    }

    peak_series = [exact[h]["peak_share"] for h in sorted(exact) if h >= 2] + [limit["peak_share"]]

    print(f"  Q1/Q2: share(r, h) for h = 1..5 exact, h = 6 dominant-block limit")
    for h in sorted(exact):
        b = exact[h]
        print(f"\n  h={h} (exact, block {b['block']} = {b['block_digits']} digits)")
        print("    " + "  ".join(f"r{row['rung']}={row['share']:.6f}" for row in b["rows"]))
        print(f"    peak: rung {b['peak_rung']}, share {b['peak_share']:.6f}   (h-1 = {h - 1})"
              f"   at h-1: {b['peak_at_h_minus_one']}")
    print(f"\n  h=6 ({limit['block']})")
    print("    " + "  ".join(f"r{row['rung']}={row['share']:.9f}" for row in limit["rows"]))
    print(f"    peak: rung {limit['peak_rung']}, share {limit['peak_share']:.9f}   at h-1: {limit['peak_at_h_minus_one']}")

    print(f"\n  Q2 peak values by h (2..6): {[round(v, 6) for v in peak_series]}")
    print(f"     strictly increasing: {all(peak_series[i] < peak_series[i + 1] for i in range(len(peak_series) - 1))}")
    print(f"  Q3 rung-1 share by h: {[round(exact[h]['rung1_share'], 6) for h in sorted(exact)]}"
          f" + limit {round(limit['rung1_share'], 9)}")

    results = {
        "exact_blocks": {str(k): v for k, v in exact.items()},
        "h6_limit": limit,
        "peak_series": peak_series,
        "verdict": {
            "peak_at_h_minus_one_every_h": all(
                b["peak_at_h_minus_one"] for h, b in exact.items() if h >= 2
            ) and limit["peak_at_h_minus_one"],
            "peak_strictly_increasing": all(
                peak_series[i] < peak_series[i + 1] for i in range(len(peak_series) - 1)
            ),
            "rung1_share_reaches_half": abs(limit["rung1_share"] - 0.5) < 1e-12,
            "h6_is_a_limit_not_exact": True,
            "note": "h<=5 exact; h=6 is the dominant-block limit because EncTower 7 is unrepresentable.",
        },
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"\n  verdict: {results['verdict']}")
    print(f"  artefact: {out.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
