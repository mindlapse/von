"""von-e-202 — does the profile bound hold, and where is it attained?

Question. `Von.edgeSum_le_profile_bound` says E(t) <= sum_h p_h * (sum_{j<h} p_j), where p is the level profile of the
interned tree t. Two things a proof cannot tell us without more work:

  (1) how slack the bound usually is (max and distribution of bound - E over a full population), and
  (2) which trees attain it — the theorem says the von Neumann numeral does, but not whether anything else does.

The population is every code below 2^16, i.e. every hereditarily finite set of height at most 4 (65,536 trees). Everything is
integer arithmetic on the code, no set materialisation, so the enumeration is exact and deterministic.
"""

import json
import pathlib


def kids(t):
    return [i for i in range(t.bit_length()) if (t >> i) & 1]


def closure(t):
    seen = set()
    stack = [t]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        stack.extend(kids(v))
    return seen


def height(t, memo={}):
    if t in memo:
        return memo[t]
    r = 0 if t == 0 else 1 + max(height(k) for k in kids(t))
    memo[t] = r
    return r


def profile(t, h):
    """number of closure members of height h"""
    return sum(1 for c in closure(t) if height(c) == h)


def edge_sum(t):
    return sum(len(kids(v)) for v in closure(t))


def cross_non_edges(t):
    """pairs (a, b) of closure members with b below a and b NOT a member of a -- the defect of VON-C-000379"""
    A = closure(t)
    return sum(1 for a in A for b in A if height(b) < height(a) and b not in kids(a))


def profile_bound(t):
    H = height(t)
    total = 0
    for h in range(H + 1):
        below = sum(profile(t, j) for j in range(h))
        total += profile(t, h) * below
    return total


NUMERALS = [0, 1, 3, 11, 2059]  # codes of vNum 0..4


def main():
    N = 2 ** 16
    gaps = {}
    attained = []
    violations = []
    identity_failures = []
    max_gap = -1
    max_gap_witness = None
    for t in range(N):
        b = profile_bound(t)
        e = edge_sum(t)
        if e > b:
            violations.append((t, e, b))
            continue
        if e + cross_non_edges(t) != b:
            identity_failures.append(t)
        g = b - e
        gaps[g] = gaps.get(g, 0) + 1
        if g == 0:
            attained.append(t)
        if g > max_gap:
            max_gap, max_gap_witness = g, (t, e, b)

    non_numeral_attained = [t for t in attained if t not in NUMERALS]
    out = {
        "experiment": "von-e-202",
        "question": "does E(t) <= sum_h p_h * sum_{j<h} p_j hold on all 65536 codes of height <= 4, and where is it attained?",
        "population": N,
        "violations": len(violations),
        "attained_count": len(attained),
        "attained_codes": attained[:20],
        "attained_that_are_not_numerals_with_height_le_4": non_numeral_attained[:20],
        "non_numeral_attained_count": len(non_numeral_attained),
        "identity_E_plus_nonEdges_eq_bound": "checked on the whole population (VON-C-000379)",
        "identity_failures": len(identity_failures),
        "nonEdges_at_max_gap_witness": cross_non_edges(max_gap_witness[0]),
        "max_gap": max_gap,
        "max_gap_witness": {"code": max_gap_witness[0], "E": max_gap_witness[1], "bound": max_gap_witness[2]},
        "gap_histogram": {str(k): gaps[k] for k in sorted(gaps)},
        "numerals_checked": NUMERALS,
        "numerals_attain": all(t in attained for t in NUMERALS),
        "verdict": "bound holds on the whole population" if not violations else "BOUND VIOLATED",
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))
    print(f"population {N}, violations {len(violations)}")
    print(f"attained by {len(attained)} trees, of which {len(non_numeral_attained)} are not numerals: {attained[:12]}")
    print(f"identity E + nonEdges = bound: {len(identity_failures)} failures on {N}")
    print(f"max slack {max_gap} at code {max_gap_witness[0]} (E={max_gap_witness[1]}, bound={max_gap_witness[2]})")
    print(f"numerals {NUMERALS} all attain: {out['numerals_attain']}")
    print(f"verdict: {out['verdict']}")


if __name__ == "__main__":
    main()
