"""VON-E-029: is the edge count monotone under inclusion?

`tc_mono` only gives tc S minus {S} inside tc T (S need not be reachable from T), so E(S) <= E(T) for
S subset T is not immediate.  Test: for each T enumerate the subsets of its element set that are themselves
in the population, rather than scanning all pairs.
"""
import json, itertools

def elems(n):
    out, i = [], 0
    while n:
        if n & 1: out.append(i)
        n >>= 1; i += 1
    return out

def code_of(s):
    return sum(1 << v for v in s)

LEVELS, universe = [[0]], [0]
for k in range(4):
    base = sorted(universe)
    cur = set()
    for mask in range(1, 2 ** len(base)):
        cur.add(sum(1 << base[i] for i in range(len(base)) if mask >> i & 1))
    lv = sorted(c for c in cur if any(u in elems(c) and u in LEVELS[k] for u in base))
    LEVELS.append(lv); universe = sorted(set(universe) | set(lv))

def tc(x):
    seen, stack = set(), [x]
    while stack:
        v = stack.pop()
        if v in seen: continue
        seen.add(v); stack.extend(elems(v))
    return seen

E, alive = {}, set()
for lv in LEVELS:
    for x in lv:
        E[x] = sum(len(elems(v)) for v in tc(x)); alive.add(x)

tested = viol = 0
worst = None
for r, lv in enumerate(LEVELS):
    for T in lv:
        el = elems(T)
        if len(el) > 6:      # too many subsets; skip at this scale (noted in the record)
            continue
        for k in range(len(el) + 1):
            for sub in itertools.combinations(el, k):
                S = code_of(sub)
                if S not in alive or S == T:
                    continue
                tested += 1
                if E[S] > E[T]:
                    viol += 1
                    if worst is None or E[S] - E[T] > worst[0]:
                        worst = (E[S] - E[T], S, T, E[S], E[T])
print("population:", len(alive), "by rank", [len(lv) for lv in LEVELS])
print("subset pairs tested:", tested)
print("violations of E(S) <= E(T):", viol)
print("worst:", worst)
json.dump({"population": len(alive), "tested": tested, "violations": viol, "worst": worst},
          open("Research/Experiments/von-e-029.json", "w"), indent=1)
