"""VON-E-196: does representation cost determine representation depth?
Closure pool complete to closure size 5 (80 sets). Realisations require both
row map and column map injective (exists_minor_realisation convention).
Reports k=2 and k=3: min cost vs min rank per pattern."""
import itertools, collections
def cl(s):
    out=set(); st=[s]
    while st:
        x=st.pop()
        if x in out: continue
        out.add(x); st.extend(x)
    return out
def rk(s): return 0 if not s else 1+max(rk(m) for m in s)
by_size={1:{frozenset()}}; pool=set(by_size[1])
for n in range(2,6):
    new=set()
    for r in range(1,n+1):
        for sub in itertools.combinations(list(pool), r):
            S=frozenset(sub)
            if len(cl(S))==n: new.add(S)
    by_size[n]=new; pool|=new
for k in (2,3):
    best={}
    for S in pool:
        nl=list(cl(S)); sz=len(nl); r=rk(S)
        for f in itertools.permutations(nl,k):
            for g in itertools.permutations(nl,k):
                key=tuple(tuple(1 if f[i] in g[j] else 0 for j in range(k)) for i in range(k))
                b=best.get(key)
                if b is None: best[key]=[sz,r]
                else:
                    b[0]=min(b[0],sz); b[1]=min(b[1],r)
    eq=sum(1 for c,r in best.values() if r==c-1)
    print(f"k={k}: {len(best)} patterns, rank=cost-1 for {eq}, exceptions {len(best)-eq}")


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
