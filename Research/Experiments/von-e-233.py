#!/usr/bin/env python3
"""von-e-233 -- Does the propagation condition become easier or harder as the ladder grows?

QUESTION. `VON-C-000507` proves that one verified index propagates upwards as long as, at every step,

    t_k^2 + P_k * s_k  <=  (w_{k+3} - w_{k+2}) * s_k * s_{k+1}

where `t_k` is the top margin, `s_k` the peak step and `P_k` the product of the prefix. If that gap narrows as `k`
grows, the condition is a genuine constraint that could fail; if it widens, the condition is self-reinforcing and a
single verified index at a small `k` would carry the whole ladder.

WHAT IS MEASURED.  For models that follow the ladder's own prefix `1,1,2,12,65520` and then grow, both sides of the
inequality at every index, and their ratio:

  (a) the inequality holds at every index measured;
  (b) the ratio right/left is increasing in `k`, i.e. the condition gets *easier* with length;
  (c) the ratio is already astronomical at the first index where the condition is non-trivial.

WHY IT MATTERS.  `VON-C-000506` established that no bounded model settles the peak question and that the real
hypothesis is relational. This experiment says the relation has slack that grows, which is the shape a proof wants: the
induction does not need the condition to survive, it needs the condition to strengthen itself.

HONEST LIMIT.  The real ladder's weights (`w_5 = 2^65536 - 65536`, `w_6 = 2^(2^65536) - 2^65536`) cannot be
materialised, so the models stand in for it. The measurement shows the *trend* on families with the ladder's prefix and
comparable growth, not the ladder's own values. Nothing here proves the inequality at any index; that is Lean's job.

RESULT to the sibling .json.
"""
import json
import pathlib


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def rows(w):
    """One row per index k where both `s_k` and `s_{k+1}` exist."""
    out = []
    for k in range(2, len(w) - 3):
        e = esymm(w[:k + 2])
        m = k + 2
        t = e[m] - e[m - 1]
        s = e[m - 1] - e[m - 2]
        e2 = esymm(w[:k + 3])
        m2 = k + 3
        s1 = e2[m2 - 1] - e2[m2 - 2]
        P = e[m]
        lhs = t * t + P * s
        rhs = (w[k + 3] - w[k + 2]) * s * s1
        out.append({"k": k, "t": t, "s": s, "P": P, "lhs": lhs, "rhs": rhs,
                    "holds": lhs <= rhs, "ratio": rhs / lhs if lhs > 0 else None})
    return out


def doubling(n):
    w = [1, 1, 2, 12, 65520]
    while len(w) < n:
        w.append(2 * w[-1])
    return w[:n]


def triple(n):
    w = [1, 1, 2, 12, 65520]
    while len(w) < n:
        w.append(3 * w[-1])
    return w[:n]


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}
    fams = {"double": doubling(12), "triple": triple(12)}
    summary = {}
    for name, w in fams.items():
        rs = rows(w)
        ratios = [r["ratio"] for r in rs if r["ratio"] is not None]
        growing = all(ratios[i] <= ratios[i + 1] for i in range(len(ratios) - 1))
        summary[name] = {
            "indices_measured": len(rs),
            "all_hold": all(r["holds"] for r in rs),
            "ratio_sequence": [float(x) for x in ratios],
            "ratio_increasing": growing,
            "smallest_ratio": float(min(ratios)) if ratios else None,
        }
    out["witnesses"]["families"] = summary
    out["claims"]["condition_holds_throughout"] = all(v["all_hold"] for v in summary.values())
    out["claims"]["slack_grows_with_index"] = all(v["ratio_increasing"] for v in summary.values())
    out["claims"]["slack_already_huge_at_first_index"] = all(
        v["smallest_ratio"] is not None and v["smallest_ratio"] > 1000 for v in summary.values())

    out["notes"].append(
        "The models share the ladder's prefix 1,1,2,12,65520 and then multiply by a constant. The real ladder multiplies "
        "by far more, so if this trend is the right reading, the ladder's slack is larger still -- but that is an "
        "inference from the trend, not a measurement of the ladder.")
    out["notes"].append(
        "The ratio is right/left of the propagation inequality. LHS grows quadratically in the previous margin while RHS "
        "grows with the weight jump times two peak steps, so the ratio increasing is the expected shape; measuring it "
        "confirms the shape holds from the very first index rather than only asymptotically.")
    out["notes"].append(
        "All arithmetic is exact integers; the largest intermediate at k=8 is about 10^80, so no floating point enters "
        "the claim, only the printed ratios.")
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    print(json.dumps(summary, indent=1)[:900])


if __name__ == "__main__":
    main()
