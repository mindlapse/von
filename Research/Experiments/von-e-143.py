"""VON-E-143 — which level falls short in the out-of-sample failure of the E_max formula?

For profile (1,1,1,2,1,1,1): predicted per-level maxima (from the binomial count) are printed beside the observed level sums of an E-maximising
tree, so the shortfall is located rather than guessed.
"""
import json
from itertools import combinations
from functools import lru_cache
from math import comb


@lru_cache(None)
def rank_of(t): return 0 if not t else max(rank_of(c) for c in t) + 1
@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t: acc |= closure(c)
    return frozenset(acc)


def profile(t):
    p = [0] * (rank_of(t) + 1)
    for x in closure(t): p[rank_of(x)] += 1
    return tuple(p)


def level_sums(t):
    s = {}
    for v in closure(t):
        s[rank_of(v)] = s.get(rank_of(v), 0) + len(v)
    return [s.get(r, 0) for r in range(rank_of(t) + 1)]


def nodes_by_rank(pool, r):
    pool = list(pool); out = []
    for k in range(1, len(pool) + 1):
        for ch in combinations(pool, k):
            s = frozenset(ch)
            if max(rank_of(x) for x in s) == r - 1: out.append(s)
    return out


def enumerate_profile(pc, limit=600000):
    out = []
    def rec(r, assigned, pool):
        if len(out) > limit: return
        if r == len(pc): out.append(list(assigned)); return
        if pc[r] == 0: rec(r + 1, assigned, pool); return
        for ch in combinations(nodes_by_rank(pool, r), pc[r]):
            rec(r + 1, assigned + list(ch), pool | frozenset(ch))
    rec(1, [frozenset()], frozenset([frozenset()]))
    return out, len(out) > limit


pc = (1, 1, 1, 2, 1, 1, 1)
res, truncated = enumerate_profile(pc)
tops = {x for r in res for x in r if rank_of(x) == len(pc) - 1 and profile(x) == pc}
print("truncated:", truncated, "tops:", len(tops))
best = max(tops, key=lambda t: sum(len(v) for v in closure(t)))
E = sum(len(v) for v in closure(best))
obs = level_sums(best)

pred = []
for r in range(1, len(pc)):
    below, prev, need = sum(pc[:r]), pc[r - 1], pc[r]
    sizes = []
    for s in range(1, below + 1):
        sizes += [s] * (comb(below, s) - comb(below - prev, s))
    pred.append(sum(sorted(sizes, reverse=True)[:need]))
pred = [0] + pred

print(json.dumps({"profile": list(pc), "E_best": E,
                  "observed_level_sums": obs, "predicted_level_max": pred,
                  "shortfall_per_level": [p - o for p, o in zip(pred, obs)]}, indent=2))

# --- artefact (experiments-audit requires a sibling .json) ---------------------------------
# SUMMARY ONLY.  The generic dump block used here previously serialised `res` (up to 600,000 assignments), producing a
# 735 MB file -- 99.9% of the entire experiment-artefact tree.  Artefacts are evidence, not data dumps: the counts and
# the per-level comparison are the evidence; the enumeration is reproducible by running the script.
import pathlib as _pl
_pl.Path(__file__).with_suffix(".json").write_text(json.dumps({
    "profile": list(pc), "E_best": E,
    "observed_level_sums": obs, "predicted_level_max": pred,
    "shortfall_per_level": [q - o for q, o in zip(pred, obs)],
    "truncated": truncated, "tops_enumerated": len(tops),
}, indent=2, sort_keys=True))
