import json
from itertools import combinations
def sets_below(n):
    s=[frozenset()]
    for _ in range(n-1):
        p=list(s); s=[frozenset(c) for k in range(len(p)+1) for c in combinations(p,k)]
    return s
_a={}
def ack(x):
    if x in _a: return _a[x]
    v=sum(1<<ack(y) for y in x); _a[x]=v; return v
def tr(x): return all(y<=x for y in x)
def show(x): return "{"+",".join(show(y) for y in sorted(x,key=ack))+"}"
S=sets_below(4)
for x in S:
    for y in S:
        if x!=y and tr(x) and tr(y) and ack(x)<=ack(y) and not (x<=y):
            print("TRANSITIVE VIOLATION: x =",show(x),"ack",ack(x),"| y =",show(y),"ack",ack(y))
import json as _json
_hits = []
for x in S:
    for y in S:
        if x != y and tr(x) and tr(y) and ack(x) <= ack(y) and not (x <= y):
            _hits.append({"x": show(x), "ack_x": ack(x), "y": show(y), "ack_y": ack(y)})
with open("Research/Experiments/von-e-112b.json", "w") as f:
    _json.dump({"transitive_violations": _hits, "count": len(_hits)}, f, indent=1)
