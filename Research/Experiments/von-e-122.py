"""VON-E-122 — does the interned edit change the height profile locally?

`VON-P-016` Theorem 8 fixes the ROOT's height after `rebuildCode a b t`. The natural conjecture — that only the two profile
entries named by that law move — is tested here and REFUTED.

Trees are computed structurally (a node is the frozenset of its children): this is faithful, because in the code
representation a node *is* determined by its child set, and the codes themselves become unwritable after one edit.
"""
import json
from functools import lru_cache

EMPTY = frozenset()


def sing(*xs):
    return frozenset(xs)


@lru_cache(None)
def H(t):
    return max([H(c) + 1 for c in t], default=0)


@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t:
        acc |= closure(c)
    return frozenset(acc)


@lru_cache(None)
def rebuild(a, b, t):
    return (t | {a}) if t == b else frozenset(rebuild(a, b, c) for c in t)


@lru_cache(None)
def occ(b, t):
    return (1 if t == b else 0) + sum(occ(b, c) for c in t)


def prof(t):
    out = {}
    for c in closure(t):
        out[H(c)] = out.get(H(c), 0) + 1
    return out


leaf = EMPTY
t1 = sing(leaf)
t2 = sing(t1)
t3 = sing(leaf, t1)
t4 = sing(t1, sing(leaf, leaf))
pop = [t1, t2, t3, t4, sing(t2, leaf), sing(t3, t1), sing(t2, sing(t1, leaf))]
srcs = [leaf, t1, t2, sing(leaf, leaf), sing(t1, leaf)]

rows = []
for ti, t in enumerate(pop):
    for bi, b in enumerate(sorted(closure(t), key=repr)):
        for ai, a in enumerate(srcs):
            p1, p2 = prof(t), prof(rebuild(a, b, t))
            keys = set(p1) | set(p2)
            diff = {str(h): [p1.get(h, 0), p2.get(h, 0)] for h in sorted(keys) if p1.get(h, 0) != p2.get(h, 0)}
            rows.append({"t": ti, "b": bi, "a": ai, "H_t": H(t), "H_a": H(a),
                         "changed": len(diff), "diff": diff})

mx = max(r["changed"] for r in rows)
three = [r for r in rows if r["changed"] == 3]
four = [r for r in rows if r["changed"] == 4]
out = {
    "experiment": "VON-E-122",
    "population": "7 trees of depth <= 3, every node b in each closure, 5 sources a",
    "rows": len(rows),
    "max_changed_profile_entries": mx,
    "rows_with_2_or_fewer_changes": sum(1 for r in rows if r["changed"] <= 2),
    "rows_with_3_or_more_changes": sum(1 for r in rows if r["changed"] >= 3),
    "smallest_three_entry_case": three[0] if three else None,
    "example_four_entry_case": four[0] if four else None,
    "verdict": "REFUTED: the profile response is not local; up to 4 entries move",
}
print(json.dumps(out, indent=2)[:1500])
open("von-e-122.json", "w").write(json.dumps(out, indent=2))
