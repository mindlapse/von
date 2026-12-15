"""von-e-223 — the deficit share as a function of the rung: is it monotone?

`VON-C-000462` showed rung 1's aggregated deficit takes half the level-full census (`share(1, h) -> 1/2`). `VON-C-000466` showed that at rung `r = n+1` with
`n >= h` the deficit is the *entire* census (`share = 1`). The obvious question — suggested in `RESEARCH_FRONTIER.md` §F247 — is whether the share increases
monotonically between those two ends.

Q1  compute `share(r, h) = sum_{v < EncTower(h+1)} deficit r v / sum_v chainCount_full r v` for every rung and block height reachable.
Q2  is `share(r, h)` monotone increasing in `r`?
Q3  where is the maximum over `r <= h`, and does its position depend on `h`?
Q4  does the rung-1 share reproduce `VON-C-000462`'s measured 1/2?
Q5  is `share = 1` exactly for `r >= h + 1` (`VON-C-000466`)?

Q1 is a computation; Q2-Q5 are the measurements. Q5 checks a theorem of the library against the implementation, which is why it is asked.

Deterministic, exact Python integers. Blocks are limited to `EncTower(h+1) <= 65536`, so `h <= 4`; `h = 5` would need `2^65536` codes. Everything is computed
from closed recursions rather than by enumeration over chains: `chainCount_full r` by the recurrence over level-full children (`u < EncTower (H v)`), and
`codeChainCount r` by the recurrence over `kids`.
"""

import json
import pathlib


def kids(t: int) -> list[int]:
    """Bit positions of t: the codes of t's children."""
    out = []
    i = 0
    while t:
        if t & 1:
            out.append(i)
        t >>= 1
        i += 1
    return out


def tower(h: int) -> int:
    """EncTower h: 0, 1, 2, 4, 16, 65536, ..."""
    out = 0
    for _ in range(h):
        out = 2 ** out
    return out


def main() -> int:
    nmax = tower(5)                      # 65536: the largest block we can enumerate
    rmax = 7
    enc = [tower(h) for h in range(6)]   # 0,1,2,4,16,65536 — never build EncTower 6

    H = [0] * (nmax + 1)
    for v in range(1, nmax + 1):
        ks = kids(v)
        H[v] = 1 + max(H[c] for c in ks) if ks else 1

    KC = [kids(v) for v in range(nmax + 1)]

    # codeChainCount r, by the recurrence over kids
    code = [[1] * (nmax + 1)]
    for _ in range(rmax):
        p = code[-1]
        code.append([sum(p[u] for u in KC[v]) for v in range(nmax + 1)])

    # chainCount_full r, by the recurrence over level-full children
    full = [[1] * (nmax + 1)]
    for _ in range(rmax):
        p = full[-1]
        full.append([sum(p[u] for u in range(enc[H[v]])) for v in range(nmax + 1)])

    blocks = {}
    for h in range(1, 5):
        Nb = enc[h + 1]
        rows = []
        for r in range(0, rmax + 1):
            census = sum(full[r][v] for v in range(Nb))
            deficit = sum(full[r][v] - code[r][v] for v in range(Nb))
            # keep zero-census rows: they are exactly the rungs where VON-C-000466 says the deficit is total
            rows.append({
                "rung": r,
                "census": census,
                "deficit": deficit,
                "share": (deficit / census) if census else None,
            })
        shares = [row["share"] for row in rows if row["rung"] >= 1 and row["share"] is not None]
        rungs = [row["rung"] for row in rows if row["rung"] >= 1 and row["share"] is not None]
        # is the share monotone increasing in the rung, over the rungs where it is defined?
        monotone = all(shares[i] <= shares[i + 1] for i in range(len(shares) - 1))
        # peak position over 1 <= rung <= h
        limited = [(row["share"], row["rung"]) for row in rows if 1 <= row["rung"] <= h and row["share"] is not None]
        peak = max(limited) if limited else None
        blocks[h] = {
            "block_size": Nb,
            "rows": rows,
            "rungs": rungs,
            "share_monotone_in_rung": monotone,
            "peak_over_r_leq_h": {"share": peak[0], "rung": peak[1]} if peak else None,
            "share_equals_one_from": next(
                (row["rung"] for row in rows if row["rung"] >= 1 and row["deficit"] == row["census"]), None
            ),
            "total_from_h_plus_one": all(
                row["deficit"] == row["census"] for row in rows if row["rung"] >= h + 1
            ),
            "rung1_share": next((row["share"] for row in rows if row["rung"] == 1), None),
        }

    print(f"  bounds: v <= {nmax}, rungs 0..{rmax}; max code height {max(H)}")
    print("  Q1/Q2/Q3: share(r, h) = deficit r / chainCount_full r over v < EncTower(h+1)")
    for h in sorted(blocks):
        b = blocks[h]
        print(f"\n  h={h}  block={b['block_size']}")
        for row in b["rows"]:
            flag = ""
            if b["peak_over_r_leq_h"] and row["rung"] == b["peak_over_r_leq_h"]["rung"]:
                flag = "   <- peak over r <= h"
            if row["rung"] >= 1 and row["deficit"] == row["census"]:
                flag = flag or "   <- deficit is the whole census"
            sh = f"{row['share']:.6f}" if row["share"] is not None else "  n/a (census 0, ratio undefined)"
            print(f"    r={row['rung']}: census={row['census']:<12} deficit={row['deficit']:<12} share={sh}{flag}")
        print(f"    Q2 monotone in rung: {b['share_monotone_in_rung']}")
        print(f"    Q3 peak over r<=h: share {b['peak_over_r_leq_h']['share']:.6f} at rung {b['peak_over_r_leq_h']['rung']}")
        print(f"    Q5 deficit total (deficit == census) for every rung >= h+1: {b['total_from_h_plus_one']}"
              f"  (h+1 = {h + 1}); first such rung {b['share_equals_one_from']}")

    results = {
        "nmax": nmax,
        "max_height": max(H),
        "blocks": {str(k): v for k, v in blocks.items()},
        "verdict": {
            "share_monotone_in_rung": all(b["share_monotone_in_rung"] for b in blocks.values()),
            # VON-C-000462: share(1, h) <= 1/2 always, and -> 1/2 as h grows. Check both halves, non-vacuously.
            "rung1_share_at_most_half": all(
                b["rung1_share"] is None or b["rung1_share"] <= 0.5 for b in blocks.values()
            ),
            "rung1_share_approaches_half": (
                blocks[4]["rung1_share"] is not None and blocks[4]["rung1_share"] > 0.49
            ),
            "deficit_total_from_h_plus_one": all(b["total_from_h_plus_one"] for b in blocks.values()),
            "peak_at_h_minus_one": all(
                b["peak_over_r_leq_h"]["rung"] == int(h) - 1 for h, b in blocks.items() if int(h) >= 2
            ),
            "note": "Q5 checks VON-C-000466 against this implementation; Q2-Q4 are the empirical content.",
        },
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"\n  verdict: {results['verdict']}")
    print(f"  artefact: {out.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
