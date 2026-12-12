"""VON-E-199: on which families do inclusion and numeric comparison of Ackermann codes agree?
Claim (proved as Von.subset_iff_enc_le_iff_chain): pairwise agreement holds exactly on families totally
ordered by inclusion.  Tested exhaustively on all subfamilies (size 2..5) of the 16 sets with code < 16.

Instrument note, kept because it is the interesting part: the FIRST version of this test checked each
unordered pair once (itertools.combinations) and reported 107 counterexamples.  For an incomparable pair one
numeric order direction always holds, so agreement must be tested on ORDERED pairs; with combinations only the
other direction was ever examined and (False <-> False) looked like agreement.  The 107 were my bug."""
import itertools

U = [frozenset(c) for r in range(5) for c in itertools.combinations(range(4), r)]
enc = {x: sum(2 ** m for m in x) for x in U}


def agree(F):
    return all((a <= b) == (enc[a] <= enc[b]) for a in F for b in F)   # ordered pairs


def chain(F):
    return all((a <= b) or (b <= a) for a, b in itertools.combinations(F, 2))


bad = []
tested = 0
for r in range(2, 6):
    for F in itertools.combinations(U, r):
        tested += 1
        if agree(F) != chain(F):
            bad.append(F)
chains = sum(1 for r in range(2, 6) for F in itertools.combinations(U, r) if chain(F))
print(f"universe: {len(U)} sets; families tested: {tested}")
print(f"chains: {chains}; families where agreement != chain: {len(bad)}")
print("=> the theorem's equivalence holds on every subfamily" if not bad else "COUNTEREXAMPLE")

# --- artefact (experiments-audit requires a sibling .json) -----------------
import json as _json, pathlib as _pl
_payload = {"universe": len(U), "tested": tested, "chains": chains, "violations": len(bad),
            "ordered_pairs_required": True, "first_version_false_alarms": 107}
_pl.Path(__file__).with_suffix(".json").write_text(_json.dumps(_payload, indent=1, sort_keys=True))
