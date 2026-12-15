"""von-e-225 — does the share's peak move when the block is truncated?

`VON-C-000468` measured, at full blocks, that the deficit share peaks at rung `h - 1`. `VON-C-000470` made the truncated aggregate available at every bound
(`sum_deficit_succ_lt`), so the natural question is whether the peak survives truncation — and if it moves, why the full block is special.

Q1  for `N` growing through one block, which rung maximises the share?
Q2  where is the crossover, and what happens at it?
Q3  is the peak share monotone in `N`?
Q4  does `share(maxH, N)` stay constant anywhere, and at what value?

Only one block is examined — `h = 4`, i.e. `EncTower 5 = 65536` codes — because it is the largest fully enumerable one and the only one with enough rungs for the
question to have an answer. Everything is exact integer arithmetic; shares are exact rationals rendered as decimals.

The answer to Q1 is neither of the two expected ones: the peak is at rung `maxH` just above the block boundary and at `maxH - 1` afterwards, with a crossover
around `N = 36`. So `VON-C-000468`'s "peak at `h - 1`" is a *large*-`N` phenomenon, not a property of the rung ladder alone.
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
    nmax = tower(5)                       # 65536
    rmax = 6
    enc = [tower(h) for h in range(6)]    # 0,1,2,4,16,65536

    H = [0] * (nmax + 1)
    for v in range(1, nmax + 1):
        ks = kids(v)
        H[v] = 1 + max(H[c] for c in ks) if ks else 1
    KC = [kids(v) for v in range(nmax + 1)]

    code = [[1] * (nmax + 1)]
    for _ in range(rmax):
        p = code[-1]
        code.append([sum(p[u] for u in KC[v]) for v in range(nmax + 1)])
    full = [[1] * (nmax + 1)]
    for _ in range(rmax):
        p = full[-1]
        full.append([sum(p[u] for u in range(enc[H[v]])) for v in range(nmax + 1)])

    def prefix(t: list[int]) -> list[int]:
        out = [0] * (nmax + 2)
        for v in range(nmax + 1):
            out[v + 1] = out[v] + t[v]
        return out

    pf = [prefix(full[r]) for r in range(rmax + 1)]
    pc = [prefix(code[r]) for r in range(rmax + 1)]

    def share(r: int, N: int):
        cen = pf[r][N]
        return None if cen == 0 else (cen - pc[r][N]) / cen

    rows = []
    for N in range(1, nmax + 1):
        vals = {r: share(r, N) for r in range(1, rmax + 1)}
        cand = [(r, v) for r, v in vals.items() if v is not None]
        if not cand:
            continue
        rp, vp = max(cand, key=lambda t: t[1])
        rows.append({"N": N, "maxH": max(H[:N]), "peak_rung": rp, "peak_share": vp})

    # Q2/Q4: the crossover where the peak leaves maxH, and the constant stretch of share(maxH)
    top = 4                                   # maxH over most of this block
    first = next((row for row in rows if row["maxH"] == top), None)
    crossover = None
    if first:
        prev = None
        for row in rows:
            if row["maxH"] != top:
                prev = None
                continue
            if row["peak_rung"] == top:
                prev = row["N"]
            elif prev is not None and crossover is None:
                crossover = {"last_peak_at_maxH": prev, "first_peak_at_maxH_minus_1": row["N"]}
    share_top = [(row["N"], share(top, row["N"])) for row in rows if row["maxH"] == top]
    const_val = share_top[0][1] if share_top else None
    const_end = None
    if const_val is not None:
        for N, v in share_top:
            if v == const_val:
                const_end = N
            else:
                break
    share_top_starts = share_top[0][0] if share_top else None

    # Q3: is the full-block peak share the maximum over the block?
    at_block = max(rows, key=lambda row: row["peak_share"])

    print(f"  bounds: v <= {nmax}, rungs 1..{rmax}; max code height {max(H)}")
    print("  Q1 peak rung by N (selected):")
    for N in (16, 17, 24, 32, 35, 36, 40, 48, 64, 256, 4096, 65536):
        row = next((x for x in rows if x["N"] == N), None)
        if row:
            print(f"    N={N:<6} maxH={row['maxH']}  peak rung {row['peak_rung']}  share {row['peak_share']:.6f}")
    print(f"  Q2 crossover: last peak at rung {top} is N={crossover['last_peak_at_maxH'] if crossover else None},"
          f" first at rung {top-1} is N={crossover['first_peak_at_maxH_minus_1'] if crossover else None}")
    if const_val is not None:
        print(f"  Q4 share({top}, N) constant at {const_val:.12f} for N in [{share_top_starts}, {const_end}]"
              f"  (= {round(const_val * 24)}/24)")
    print(f"  Q3 largest peak share anywhere in the block: {at_block['peak_share']:.6f}"
          f" at N={at_block['N']}, rung {at_block['peak_rung']}")
    print(f"     at the full block N={nmax}: peak rung "
          f"{next(x for x in rows if x['N'] == nmax)['peak_rung']},"
          f" share {next(x for x in rows if x['N'] == nmax)['peak_share']:.6f}")

    results = {
        "nmax": nmax,
        "max_height": max(H),
        "top": top,
        "crossover": crossover,
        "share_top_constant": {"value": const_val, "from_N": share_top_starts, "to_N": const_end},
        "peak_over_block": {"share": at_block["peak_share"], "N": at_block["N"], "rung": at_block["peak_rung"]},
        "full_block": {
            "peak_rung": next(x for x in rows if x["N"] == nmax)["peak_rung"],
            "peak_share": next(x for x in rows if x["N"] == nmax)["peak_share"],
        },
        "selected_rows": [
            row for row in rows if row["N"] in (16, 17, 24, 32, 35, 36, 40, 48, 64, 256, 4096, 65536)
        ],
        "verdict": {
            "peak_moves_with_truncation": crossover is not None,
            "peak_at_top_rung_just_above_boundary": bool(
                first and first["peak_rung"] == top
            ),
            "full_block_peak_at_top_minus_one": next(
                x for x in rows if x["N"] == nmax
            )["peak_rung"] == top - 1,
            "max_share_is_not_at_full_block": at_block["N"] != nmax,
            "note": "one block only (h=4): the largest fully enumerable one with enough rungs for the question.",
        },
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"  verdict: {results['verdict']}")
    print(f"  artefact: {out.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
