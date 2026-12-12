"""VON-E-200: is the divergence of inclusion and numeric order exactly the incomparability count?
Claim (VON-C-000369): #{(a,b) ordered, a != b : (a subset b) != (enc a <= enc b)} == #incomparable pairs.
Tested exhaustively on all subfamilies (size 2..5) of the 16 sets with code < 16."""
import collections
import itertools

U = [frozenset(c) for r in range(5) for c in itertools.combinations(range(4), r)]
enc = {x: sum(2 ** m for m in x) for x in U}


def disagreers(F):
    return sum(1 for a in F for b in F if a != b and ((a <= b) != (enc[a] <= enc[b])))


def incomparable(F):
    return sum(1 for a, b in itertools.combinations(F, 2) if not ((a <= b) or (b <= a)))


bad, tested = [], 0
dist = collections.Counter()
for r in range(2, 6):
    for F in itertools.combinations(U, r):
        tested += 1
        d, i = disagreers(F), incomparable(F)
        if r == 3:
            dist[d] += 1
        if d != i:
            bad.append((F, d, i))
print(f"families tested: {tested}")
print(f"violations of  #disagreeing == #incomparable : {len(bad)}")
print(f"D distribution for |F|=3: {dict(sorted(dist.items()))}")
print("=> the divergence carries no structure beyond incomparability" if not bad else "COUNTEREXAMPLE")

# --- artefact (experiments-audit requires a sibling .json) -----------------
import json as _json, pathlib as _pl
_pl.Path(__file__).with_suffix(".json").write_text(_json.dumps(
    {"universe": len(U), "tested": tested, "violations": len(bad),
     "D_distribution_size3": {str(k): v for k, v in sorted(dist.items())}}, indent=1, sort_keys=True))
