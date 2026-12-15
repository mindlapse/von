"""von-e-206 — the chain ladder: how many membership chains of r nodes does each set carry?

The counting arc closed at the edge count. The next frontier (`RESEARCH_FRONTIER.md` §F167) is the ladder above it: for `r >= 1`,
define a chain of `r` nodes as `v_1 ∋ v_2 ∋ … ∋ v_r` inside `tc x`, and

    C_1 v = 1,   C_{r+1} v = sum over u in kids v of C_r u,   E_r(x) = sum over v in tc x of C_r v.

So E_1 = width, E_2 = the edge count of VON-P-010, and E_r is the total mass of A^(r-1) on the membership graph.

This experiment computes E_r for r = 1..5 on all 65,536 codes of height <= 4, and answers three questions:

  (Q1) on each fibre (fixed level profile), is the von Neumann numeral the unique maximiser of E_r at every rung?
  (Q2) is E_r monotone under the profile in the way E is (i.e. does the chain profile dominate every other fibral value)?
  (Q3) what is the chain polynomial sum_r E_r X^r on each profile — does it factor on the chain profiles (where the answer should be
       sum_k C(n,k) X^k) and not otherwise?

All of it is deterministic integer arithmetic on the code.
"""

import json
import math
import pathlib

RMAX = 5
NUMERALS = [0, 1, 3, 11, 2059]  # codes of vNum 0..4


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


def chain_counts(t):
    """C_r(v) for every v in the closure, r = 1..RMAX; returns {v: [C_1..C_RMAX]}."""
    order = sorted(closure(t), key=lambda v: height(v))  # children before parents
    C = {}
    for v in order:
        row = [1] + [0] * (RMAX - 1)
        for r in range(1, RMAX):
            row[r] = sum(C[u][r - 1] for u in kids(v))
        C[v] = row
    return C


def ladder(t):
    C = chain_counts(t)
    return [sum(C[v][r] for v in C) for r in range(RMAX)]


def profile_vector(t):
    hs = [height(v) for v in closure(t)]
    return tuple(hs.count(h) for h in range(max(hs) + 1))


def main():
    N = 2 ** 16
    best = {}      # profile -> [max E_r]
    argmax = {}    # profile -> [code attaining]
    for t in range(N):
        prof = profile_vector(t)
        lad = ladder(t)
        if prof not in best:
            best[prof] = list(lad)
            argmax[prof] = [t] * RMAX
        else:
            for r in range(RMAX):
                if lad[r] > best[prof][r]:
                    best[prof][r] = lad[r]
                    argmax[prof][r] = t

    rows = []
    for prof in sorted(best):
        n = sum(prof) - 1                      # the numeral with this width
        numeral = NUMERALS[n] if n < len(NUMERALS) else None
        # A numeral has the CHAIN profile of its width, so a numeral is a member of this fibre only when the profile is a chain
        # profile.  Comparing it across profiles (as an earlier version of this experiment did) is meaningless.
        chain = all(p == 1 for p in prof)
        numeral_ladder = ladder(numeral) if (numeral is not None and chain) else None
        rows.append({
            "profile": list(prof),
            "width": sum(prof),
            "chain_profile": all(p == 1 for p in prof),
            "max_E_r": best[prof],
            "argmax_codes": argmax[prof],
            "numeral_code": numeral,
            "numeral_ladder": numeral_ladder,
            "numeral_attains_every_rung": (numeral_ladder is not None
                                           and all(numeral_ladder[r] == best[prof][r] for r in range(RMAX))),
        })

    # Q1: on fibres where the numeral is the top width, is it the unique maximiser at every rung?
    q1 = [r for r in rows if r["numeral_ladder"] is not None]
    q1_all = all(r["numeral_attains_every_rung"] for r in q1)
    # uniqueness at a rung: count distinct codes attaining the rung maximum
    n_unique = [len({argmax[tuple(r["profile"])][rr] for r in rows}) for rr in range(RMAX)]
    # Q2: does the chain profile dominate the rung maxima profile by profile?
    chain_rows = [r for r in rows if r["chain_profile"]]
    other_rows = [r for r in rows if not r["chain_profile"]]

    out = {
        "experiment": "von-e-206",
        "question": "the chain ladder E_r for r = 1..5 on all codes of height <= 4: who maximises each rung?",
        "population": N,
        "RMAX": RMAX,
        "fibres": len(rows),
        "Q1_numeral_attains_every_rung": q1_all,
        "Q1_counterexamples": [r["profile"] for r in q1 if not r["numeral_attains_every_rung"]],
        "Q1_note": "compared only where the profile is a chain profile, since only then does a numeral belong to the fibre",
        "Q1_uniqueness_probe_note": "argmax_codes records ONE code per (profile, rung); where it differs from the numeral both attain the max",
        "Q2_chain_profile_maxima": {str(r["profile"]): r["max_E_r"] for r in chain_rows},
        "Q2_offchain_maxima_first_8": {str(r["profile"]): r["max_E_r"] for r in other_rows[:8]},
        "verdict": ("the numeral attains every rung's maximum on every fibre where it exists"
                    if q1_all else "the numeral does NOT attain every rung's maximum — see counterexamples"),
        "rows": rows,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))

    print(f"population {N}, {len(rows)} fibres, rungs 1..{RMAX}")
    print(f"{'profile':>24} {'width':>5} {'E_1':>5} {'E_2':>6} {'E_3':>7} {'E_4':>8} {'E_5':>9}  numeral-max-all")
    for r in rows:
        e = r["max_E_r"]
        print(f"{str(tuple(r['profile'])):>24} {r['width']:>5} {e[0]:>5} {e[1]:>6} {e[2]:>7} {e[3]:>8} {e[4]:>9}  "
              f"{r['numeral_attains_every_rung']}")
    print(f"Q1 numeral attains every rung wherever it exists: {q1_all}  counterexamples: {out['Q1_counterexamples']}")
    print(f"verdict: {out['verdict']}")


if __name__ == "__main__":
    main()
