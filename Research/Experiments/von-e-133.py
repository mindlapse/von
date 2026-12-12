"""VON-E-133 — hand-checkable witnesses for VON-E-132's two claims."""
import json
from itertools import combinations
from functools import lru_cache


@lru_cache(None)
def rank_of(t): return 0 if not t else max(rank_of(c) for c in t) + 1
@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t: acc |= closure(c)
    return frozenset(acc)


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    return sum(1 for i, u in enumerate(nodes) for v in nodes[i + 1:]
               if rank_of(u) != rank_of(v) and u not in v and v not in u)


def profile(t):
    p = [0] * (rank_of(t) + 1)
    for x in closure(t): p[rank_of(x)] += 1
    return tuple(p)


def rebuild(a, b, t): return (t | {a}) if t == b else frozenset(rebuild(a, b, c) for c in t)


def show(x): return "0" if not x else "{" + ",".join(show(c) for c in sorted(x, key=repr)) + "}"


def nodes_by_rank(pool, r):
    pool = list(pool); out = []
    for k in range(1, len(pool) + 1):
        for c in combinations(pool, k):
            s = frozenset(c)
            if max(rank_of(x) for x in s) == r - 1: out.append(s)
    return out


def enumerate_profile(pc):
    results = []
    def rec(r, assigned, pool):
        if r == len(pc): results.append(list(assigned)); return
        if pc[r] == 0: rec(r + 1, assigned, pool); return
        for ch in combinations(nodes_by_rank(pool, r), pc[r]):
            rec(r + 1, assigned + list(ch), pool | frozenset(ch))
    rec(1, [frozenset()], frozenset([frozenset()]))
    return results


# (a) smallest fibre-preserving toggle with |dc| > 1
best = None
for pc in [(1, 1, 1, 2, 1), (1, 1, 1, 1, 1), (1, 1, 1, 1)]:
    trees = enumerate_profile(pc)
    tops = {x for res in trees for x in res if rank_of(x) == len(pc) - 1}
    for t in tops:
        cl = list(closure(t))
        for a in cl:
            for b in cl:
                if a in b or not rank_of(a) < rank_of(b): continue
                r = rebuild(a, b, t)
                if r == t: continue
                if profile(r) != profile(t): continue
                d = c_of(r) - c_of(t)
                if abs(d) > 1:
                    cand = {"profile": list(pc), "t": show(t), "a": show(a), "b": show(b),
                            "rebuilt": show(r), "dc": d, "c_before": c_of(t), "c_after": c_of(r),
                            "profile_before": list(profile(t)), "profile_after": list(profile(r))}
                    if best is None or len(show(t)) < len(best["t"]): best = cand

# (b) a fibre with two trees not joined by any fibre-preserving toggle, differing in c
disp = None
trees = enumerate_profile((1, 1, 1))
tops = sorted({x for res in trees for x in res if rank_of(x) == 2}, key=show)
if len(tops) >= 2:
    u, v = tops[0], tops[1]
    joined = False
    for t in (u, v):
        cl = list(closure(t))
        for a in cl:
            for b in cl:
                if a in b or not rank_of(a) < rank_of(b): continue
                r = rebuild(a, b, t)
                if r != t and profile(r) == profile(t): joined = True
    disp = {"profile": [1, 1, 1], "tree_1": show(u), "c_1": c_of(u), "tree_2": show(v), "c_2": c_of(v),
            "any_fibre_preserving_toggle": joined,
            "closure_1": sorted(map(show, closure(u))), "closure_2": sorted(map(show, closure(v)))}

print(json.dumps({"experiment": "VON-E-133", "jump_witness": best, "disconnected_fibre": disp}, indent=2)[:1600])


# --- artefact (experiments-audit requires a sibling .json) -----------------
import json as _json, pathlib as _pl
_payload = {}
for _n in ("best", "E", "D", "DR", "Bl", "size6", "r3", "gap", "tab", "rows", "res", "counts", "total", "found"):
    _v = globals().get(_n)
    if _v is None:
        continue
    try:
        if isinstance(_v, dict):
            _payload[_n] = {str(k): ({str(a): b for a, b in v.items()} if isinstance(v, dict) else v) for k, v in _v.items()}
        elif isinstance(_v, (set, frozenset)):
            _payload[_n] = sorted(str(x) for x in _v)[:2000]
        else:
            _payload[_n] = _v
    except TypeError:
        _payload[_n] = str(_v)
_payload["_stdout_lines"] = len(open(__file__).read().splitlines())
_pl.Path(__file__).with_suffix(".json").write_text(_json.dumps(_payload, indent=1, sort_keys=True, default=str))
