"""von-e-203 — on a fibre with a repeated level, how far below the profile bound does the edge count reach?

Question. `Von.edgeSum_lt_profileBound_of_profile_two` (VON-C-000380) says the profile bound cannot be attained by any tree with two
nodes at some level, because attainment forces the numeral, whose profile is `1,1,...,1`. That settles the "is the bound the maximum"
question negatively, and replaces it with a quantitative one: within each fibre the edge count has a maximum strictly below the bound,
and the *gap* is a function of the profile alone.

This experiment groups every code below 2^16 (all 65,536 hereditarily finite sets of height <= 4) by its level profile, and for each
fibre reports the size, the maximum edge count, the profile bound, whether the bound is attained, and the gap. The prediction to test:

  (P1) the bound is attained exactly on the chain profiles (all level counts equal to 1);
  (P2) the gap is not constant across fibres -- if it were, "how far below" would be a constant and not an invariant worth naming.
"""

import json
import pathlib


def kids(t):
    return [i for i in range(t.bit_length()) if (t >> i) & 1]


def closure(t):
    seen, stack = set(), [t]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        stack.extend(kids(v))
    return seen


_HEIGHT = {}


def height(t):
    if t in _HEIGHT:
        return _HEIGHT[t]
    r = 0 if t == 0 else 1 + max(height(k) for k in kids(t))
    _HEIGHT[t] = r
    return r


def edge_sum(t):
    return sum(len(kids(v)) for v in closure(t))


def profile_vector(t):
    c = closure(t)
    hs = [height(v) for v in c]
    return tuple(hs.count(h) for h in range(max(hs) + 1))


def profile_bound(prof):
    return sum(p * sum(prof[:h]) for h, p in enumerate(prof))


def main():
    N = 2 ** 16
    fibres = {}
    for t in range(N):
        prof = profile_vector(t)
        e = edge_sum(t)
        rec = fibres.setdefault(prof, {"size": 0, "max_E": -1, "argmax": None, "bound": profile_bound(prof)})
        rec["size"] += 1
        if e > rec["max_E"]:
            rec["max_E"] = e
            rec["argmax"] = t

    rows = []
    attained_off_chain = []
    for prof in sorted(fibres):
        rec = fibres[prof]
        gap = rec["bound"] - rec["max_E"]
        is_chain = all(p == 1 for p in prof)
        rows.append({
            "profile": list(prof),
            "size": rec["size"],
            "max_E": rec["max_E"],
            "bound": rec["bound"],
            "gap": gap,
            "chain": is_chain,
            "argmax_code": rec["argmax"],
        })
        if gap == 0 and not is_chain:
            attained_off_chain.append(list(prof))

    gaps = sorted({r["gap"] for r in rows if not r["chain"]})
    out = {
        "experiment": "von-e-203",
        "question": "on a fibre with a repeated level, how far below the profile bound does the edge count reach?",
        "population": N,
        "fibres": len(rows),
        "chain_fibres": sum(1 for r in rows if r["chain"]),
        "bounds_attained_off_chain": attained_off_chain,
        "P1_bound_only_on_chains": len(attained_off_chain) == 0,
        "P2_gap_not_constant": len(gaps) > 1,
        "distinct_gaps_off_chain": gaps,
        "rows": rows,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))

    print(f"population {N}: {len(rows)} distinct level profiles ({out['chain_fibres']} chain profiles)")
    print(f"P1 (bound attained only on chain profiles): {out['P1_bound_only_on_chains']}"
          f"  [off-chain attainers: {attained_off_chain}]")
    print(f"P2 (the gap is not constant): {out['P2_gap_not_constant']}  distinct gaps off-chain: {gaps[:12]}")
    biggest = max((r for r in rows if not r["chain"]), key=lambda r: r["size"])
    print(f"largest off-chain fibre: profile {biggest['profile']}, size {biggest['size']},"
          f" max E {biggest['max_E']} vs bound {biggest['bound']} (gap {biggest['gap']})")
    for prof in [(1, 1), (1, 1, 1), (1, 2), (2, 1), (1, 1, 2), (1, 2, 1)]:
        for r in rows:
            if r["profile"] == list(prof):
                print(f"  profile {prof}: size {r['size']}, max E {r['max_E']}, bound {r['bound']}, gap {r['gap']}")


if __name__ == "__main__":
    main()
