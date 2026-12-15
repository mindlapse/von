"""von-e-204 — how good is the defect floor? Measured gap against the number of repeated levels.

`Von.edgeSum_add_repeatedLevels_le_profileBound` (VON-C-000384) says the profile bound minus one per repeated level is still an upper
bound for the edge count: gap >= #{h : profile[h] >= 2}. That is a floor, not a formula -- the fibre (1,1,2,6,1) has two repeated levels
and a measured gap of seven. This experiment quantifies the distance for every fibre of height <= 4:

  (Q1) is the floor ever tight, and on which profiles?
  (Q2) does the gap grow with the number of repeated levels in a simple way (linear? in the level index?), or is it irregular?

The population is all 65,536 codes below 2^16, grouped by level profile.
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


_H = {}


def height(t):
    if t in _H:
        return _H[t]
    r = 0 if t == 0 else 1 + max(height(k) for k in kids(t))
    _H[t] = r
    return r


def edge_sum(t):
    return sum(len(kids(v)) for v in closure(t))


def profile_vector(t):
    hs = [height(v) for v in closure(t)]
    return tuple(hs.count(h) for h in range(max(hs) + 1))


def profile_bound(prof):
    return sum(p * sum(prof[:h]) for h, p in enumerate(prof))


def main():
    N = 2 ** 16
    best = {}
    for t in range(N):
        prof = profile_vector(t)
        e = edge_sum(t)
        if prof not in best or e > best[prof]:
            best[prof] = e

    rows = []
    tight = []
    for prof in sorted(best):
        b = profile_bound(prof)
        gap = b - best[prof]
        rep = sum(1 for p in prof if p >= 2)
        rows.append({"profile": list(prof), "max_E": best[prof], "bound": b,
                     "gap": gap, "repeated_levels": rep, "tight": gap == rep})
        if gap == rep:
            tight.append(list(prof))

    floors = [r["repeated_levels"] for r in rows]
    gaps = [r["gap"] for r in rows]
    out = {
        "experiment": "von-e-204",
        "question": "how far is the measured fibre gap above the repeated-level floor?",
        "population": N,
        "fibres": len(rows),
        "floor_tight_on": tight,
        "floor_tight_count": len(tight),
        "Q1_floor_ever_tight": len(tight) > 0,
        "floor_values": floors,
        "gap_values": gaps,
        "excess_gap_over_floor": [g - f for g, f in zip(gaps, floors)],
        "Q2_excess_not_constant": len({g - f for g, f in zip(gaps, floors)}) > 1,
        "rows": rows,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))

    print(f"population {N}, {len(rows)} fibres")
    print(f"Q1 the floor gap >= #{'{'}repeated levels{'}'} is tight on {len(tight)} fibres: {tight}")
    print(f"floor values (repeated levels): {sorted(set(floors))}")
    print(f"gap values: {sorted(set(gaps))}")
    print(f"excess over the floor: {sorted(set(out['excess_gap_over_floor']))}")
    print(f"Q2 excess is not constant (so the floor is not a formula): {out['Q2_excess_not_constant']}")
    for r in rows[:8]:
        print(f"  profile {tuple(r['profile'])}: gap {r['gap']}, repeated levels {r['repeated_levels']}, tight {r['tight']}")


if __name__ == "__main__":
    main()
