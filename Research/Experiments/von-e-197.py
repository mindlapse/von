"""VON-E-197: characterise the 22 exceptions where min rank = cost - 2 (k=3).
Pool complete to closure size 5; both maps injective.  Tests three shape
discriminators against the exception set: duplicate columns, duplicate rows,
and constant-block blow-up.  Conclusion: all three necessary, none sufficient.
The class is {A : some rank-3 size-5 closure realises A}; no exception at cost<=4."""
import itertools, collections

def cl(s):
    out=set(); st=[s]
    while st:
        x=st.pop()
        if x in out: continue
        out.add(x); st.extend(x)
    return out
def rk(s): return 0 if not s else 1+max(rk(m) for m in s)

pool={frozenset()}
for n in range(2,6):
    new=set()
    for r in range(1,n+1):
        for sub in itertools.combinations(list(pool), r):
            S=frozenset(sub)
            if len(cl(S))==n: new.add(S)
    pool|=new

best={}
for S in pool:
    nl=list(cl(S)); sz=len(nl); r=rk(S)
    for f in itertools.permutations(nl,3):
        for g in itertools.permutations(nl,3):
            key=tuple(tuple(1 if f[i] in g[j] else 0 for j in range(3)) for i in range(3))
            b=best.get(key)
            if b is None: best[key]=[sz,r]
            else: b[0]=min(b[0],sz); b[1]=min(b[1],r)

cols=lambda A:[tuple(A[i][j] for i in range(3)) for j in range(3)]
rows=lambda A:[tuple(r) for r in A]
E={A for A in best if best[A][0]-best[A][1]==2}
D={A for A in best if len(set(cols(A)))<3}
DR={A for A in best if len(set(cols(A)))<3 and len(set(rows(A)))<3}

def blowup2(A):
    pts=range(3)
    for r in (1,2):
        for s in itertools.combinations(pts,r):
            S=frozenset(s); Sc=frozenset(pts)-S
            for r2 in (1,2):
                for t in itertools.combinations(pts,r2):
                    T=frozenset(t)
                    blocks={(i in S, j in T):A[i][j] for i in pts for j in pts}
                    if all(A[i][j]==blocks[(i in S,j in T)] for i in pts for j in pts):
                        return True
    return False
Bl={A for A in best if blowup2(A)}

print("patterns", len(best), "exceptions", len(E))
print("E <= dupcols", E<=D, "(|D|=",len(D),")")
print("E <= duprows&dupcols", E<=DR, "(|DR|=",len(DR),")")
print("E <= blowup", E<=Bl, "(|Bl|=",len(Bl),")")
print("exceptions by cost:", collections.Counter(best[A][0] for A in E))
print("cost-5 blowups:", collections.Counter(best[A][0] for A in Bl))
gap=collections.Counter()
for A in best: gap[(len(set(cols(A)))<3, best[A][0]-best[A][1])]+=1
print("(dupcols, cost-rank) -> n:", dict(sorted(gap.items())))


# --- artefact (experiments-audit requires a sibling .json) -----------------
import json as _json, pathlib as _pl
_payload = {}
for _n in ("best", "E", "D", "DR", "Bl", "size6", "r3", "gap", "tab", "rows", "res"):
    _v = globals().get(_n)
    if _v is None or callable(_v):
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
