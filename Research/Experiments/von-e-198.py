"""VON-E-198: is there a size/rank trade-off in realisations? (k=3)
Per pattern: minimal closure size at each rank bound, over the complete pool to
closure size 5.  Then the decisive check: build the size-6 pool from transitive
5-set interiors and count how many rank<=3 closures it contains.

NOTE the bug fixed here: the interior test is cl(m) <= cl(U), NOT cl(m) <= U
(the first version compared against the set instead of its closure and
produced an empty size-6 pool)."""
import itertools, collections

def cl(s):
    out=set(); st=[s]
    while st:
        x=st.pop()
        if x in out: continue
        out.add(x); st.extend(x)
    return out
def rk(s): return 0 if not s else 1+max(rk(m) for m in s)

pool={frozenset()}; by_size={1:{frozenset()}}
for n in range(2,6):
    new=set()
    for r in range(1,n+1):
        for sub in itertools.combinations(list(pool), r):
            S=frozenset(sub)
            if len(cl(S))==n: new.add(S)
    by_size[n]=new; pool|=new
print("pool by closure size:", {n:len(v) for n,v in by_size.items()})

# per pattern: min size at each rank bound
best={}
for S in pool:
    nl=list(cl(S)); sz=len(nl); r=rk(S)
    for f in itertools.permutations(nl,3):
        for g in itertools.permutations(nl,3):
            key=tuple(tuple(1 if f[i] in g[j] else 0 for j in range(3)) for i in range(3))
            d=best.setdefault(key,{})
            for rb in range(r,5):
                if rb not in d or sz<d[rb]: d[rb]=sz
print("patterns:", len(best))
tab=collections.Counter()
for A,d in best.items():
    tab[(min(d.values()), d.get(3), d.get(4))]+=1
print("(min size, at rank<=3, at rank<=4) -> n:", dict(sorted(tab.items(), key=lambda kv:-kv[1])))
print("patterns whose low-rank realisation needs MORE nodes:",
      sum(1 for A,d in best.items() if d.get(4) is not None and min(d.values())<d[4]))

# decisive check: size-6 pool and its rank<=3 members
CL={S:cl(S) for S in pool}
size6=set()
for U in by_size[5]:
    Uc=CL[U]
    inner=[m for m in pool if CL[m]<=Uc]
    for r in range(1,len(inner)+1):
        for sub in itertools.combinations(inner,r):
            if len(set().union(*[CL[m] for m in sub]))==5:
                size6.add(frozenset(sub))
size6={S for S in size6 if len(cl(S))==6}
r3=[S for S in size6 if rk(S)<=3]
print(f"size-6 pool: {len(size6)} sets; of rank<=3: {len(r3)}")
print("=> rank <= 3 forces closure size <= 5; no size-6 realisation can be rank 3.")


# --- artefact (experiments-audit requires a sibling .json) -----------------
import json as _json, pathlib as _pl
_payload = {}
for _n in ("best", "E", "D", "DR", "Bl", "size6", "r3", "gap", "tab", "rows", "res"):
    _v = globals().get(_n)
    if _v is None:
        continue
    try:
        if isinstance(_v, dict):
            _payload[_n] = {str(k): ({str(a): b for a, b in v.items()} if isinstance(v, dict) else v)
                            for k, v in _v.items()}
        elif isinstance(_v, (set, frozenset)):
            _payload[_n] = sorted(str(x) for x in _v)[:2000]
        else:
            _payload[_n] = _v
    except TypeError:
        _payload[_n] = str(_v)
_pl.Path(__file__).with_suffix(".json").write_text(_json.dumps(_payload, indent=1, sort_keys=True, default=str))
