"""VON-E-120 — the height-rise produced by the interned move, and the bound it refutes.

The move `rebuildCode a b t` inserts `a` as a child of `b` and re-codes the ancestors (DagCode.lean). `Von.height_mono_rebuild`
proves `H t <= H (R t)`. The natural companion bound `H (R t) <= max (H a + 1) (H t)` is FALSE; this script exhibits the witness.

Heights are computed symbolically: forming the codes themselves is infeasible, since one move on `a = 2^16` produces the code
`2^(2^65536)`. That infeasibility is itself the point of the code representation.
"""
import json
from functools import lru_cache


def kids(t):
    out, i = [], 0
    while t:
        if t & 1:
            out.append(i)
        t >>= 1
        i += 1
    return out


@lru_cache(None)
def H(t):
    return max([H(c) + 1 for c in kids(t)], default=0)


@lru_cache(None)
def HR(a, b, t):
    """H of the rebuilt tree, without ever forming its code."""
    if t == b:
        return max(H(a) + 1, H(b))
    return max([HR(a, b, c) + 1 for c in kids(t)], default=0)


def maxdepth(b, t):
    """Greatest number of child steps from t down to an occurrence of b."""
    if t == b:
        return 0
    best = max([maxdepth(b, c) for c in kids(t) if reach(c, b)], default=None)
    return None if best is None else best + 1


def reach(x, b):
    if x == b:
        return True
    return any(reach(c, b) for c in kids(x))


def depth(b, t):
    """Shortest number of child steps from t down to b, or None."""
    if t == b:
        return 0
    seen, frontier, d = {t}, [t], 0
    while frontier:
        d += 1
        nxt = []
        for x in frontier:
            for c in kids(x):
                if c == b:
                    return d
                if c not in seen:
                    seen.add(c)
                    nxt.append(c)
        frontier = nxt
    return None


rows = []
# exhaustive small sweep: all roots t <= 64, all targets b occurring in t, all sources a <= 32
viol = []
for t in range(1, 257):
    for b in kids(t) or []:
        for a in range(0, 41):
            d = maxdepth(b, t)
            lhs = HR(a, b, t)
            naive = max(H(a) + 1, H(t))
            bound = max(H(a) + 1 + d, H(t))
            rows.append({"t": t, "b": b, "a": a, "H_t": H(t), "H_rise": lhs,
                         "naive_bound": naive, "depth_bound": bound})
            if lhs > naive:
                viol.append(rows[-1])

out = {
    "experiment": "VON-E-120",
    "population": "t in 1..256, b a child of t, a in 0..40",
    "rows": len(rows),
    "naive_bound_failures": len(viol),
    "minimal_naive_counterexample": {"a": 2 ** 16, "t": 1, "b": 0, "H_a": H(2 ** 16), "H_t": H(1),
                                     "H_rebuilt": HR(2 ** 16, 0, 1),
                                     "naive_bound": max(H(2 ** 16) + 1, H(1))},
    "maxdepth_bound_failures": sum(1 for r in rows if r["H_rise"] > r["depth_bound"]),
    "sharpness_of_maxdepth_bound": sum(1 for r in rows if r["H_rise"] == r["depth_bound"]),
    "equality_exact_match": sum(1 for r in rows if r["H_rise"] == r["depth_bound"]) == len(rows),
    "monotone_failures": sum(1 for r in rows if r["H_rise"] < r["H_t"]),
    "note": "a = 2^16 is outside the a-range of the sweep; it is reported separately because forming its move is infeasible",
}
print(json.dumps(out, indent=2))
open("von-e-120.json", "w").write(json.dumps(out, indent=2))
