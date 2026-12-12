import json
from itertools import combinations
def sets_below(n):
    s=[frozenset()]
    for _ in range(n-1):
        p=list(s); s=[frozenset(c) for k in range(len(p)+1) for c in combinations(p,k)]
    return s
def rank(x): return 0 if not x else 1+max(rank(y) for y in x)
_a={}
def ack(x):
    if x in _a: return _a[x]
    v=sum(1<<ack(y) for y in x); _a[x]=v; return v
def transitive(x): return all(y<=x for y in x)
def show(x): return "{"+",".join(show(y) for y in sorted(x,key=ack))+"}"
S=sets_below(4)
def ordinal(x):
    if not transitive(x): return False
    el=sorted(x,key=ack)
    return all(el[i] in el[i+1] for i in range(len(el)-1))
ords=[x for x in S if ordinal(x)]
print("ordinals found:", len(ords))
for o in sorted(ords,key=ack): print("  ", show(o), "ack", ack(o), "card", len(o), "rank", rank(o))
print("--- violations ---")
for x in ords:
    for y in ords:
        if x!=y and ack(x)<=ack(y) and not (x<=y):
            print("  x",show(x),ack(x)," not subset of y",show(y),ack(y))
import json as _json
_out = {"ordinals": [{"set": show(o), "ack": ack(o), "card": len(o), "rank": rank(o)} for o in sorted(ords, key=ack)],
        "violations": [{"x": show(x), "ack_x": ack(x), "y": show(y), "ack_y": ack(y)}
                       for x in ords for y in ords
                       if x != y and ack(x) <= ack(y) and not (x <= y)]}
with open("Research/Experiments/von-e-112-debug.json", "w") as f:
    _json.dump(_out, f, indent=1)
