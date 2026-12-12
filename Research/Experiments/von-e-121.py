"""VON-E-121 — the difference between the Lean depth (junk-inflated) and the true occurrence depth.

`Von.depth b t` puts 0 at every non-containing LEAF, so paths through subtrees that do not contain `b` still accrue depth. The quantity
measured in VON-E-120 was the greatest depth of an actual occurrence. This script counts the disagreements and exhibits the minimal case
in which the exact law `H (R t) = max (H a + 1 + D) (H t)` FAILS under the Lean definition.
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
def lean_depth(b, t):
    if t == b:
        return 0
    return max([lean_depth(b, c) + 1 for c in kids(t)], default=0)


def reach(x, b):
    return x == b or any(reach(c, b) for c in kids(x))


@lru_cache(None)
def trueD(b, t):
    if t == b:
        return 0
    vals = [trueD(b, c) for c in kids(t) if reach(c, b)]
    return None if not vals else max(vals) + 1


@lru_cache(None)
def HR(a, b, t):
    if t == b:
        return max(H(a) + 1, H(b))
    return max([HR(a, b, c) + 1 for c in kids(t)], default=0)


disagree, law_fail_lean, law_fail_true = [], [], []
for t in range(1, 201):
    for b in kids(t):
        ld, td = lean_depth(b, t), trueD(b, t)
        if td is not None and ld != td:
            disagree.append({"t": t, "b": b, "lean_depth": ld, "true_depth": td})
            for a in range(0, 8):
                lhs = HR(a, b, t)
                if lhs != max(H(a) + 1 + ld, H(t)):
                    law_fail_lean.append({"t": t, "b": b, "a": a, "H_rebuilt": lhs,
                                          "predicted_lean": max(H(a) + 1 + ld, H(t))})
                if lhs != max(H(a) + 1 + td, H(t)):
                    law_fail_true.append({"t": t, "b": b, "a": a})

out = {
    "experiment": "VON-E-121",
    "disagreements": len(disagree),
    "first_disagreement": disagree[0] if disagree else None,
    "law_failures_with_lean_depth": len(law_fail_lean),
    "law_failures_with_true_depth": len(law_fail_true),
    "first_law_failure": law_fail_lean[0] if law_fail_lean else None,
    "verdict": "Von.depth is not the measured quantity; exactness needs an absence sentinel (see VON-C-000303)",
}
print(json.dumps(out, indent=2))
open("von-e-121.json", "w").write(json.dumps(out, indent=2))
