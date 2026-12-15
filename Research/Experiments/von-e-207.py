"""von-e-207 — what ARE the rung-r maximisers? A complete census on the chain fibres.

`VON-C-000389` found that at rung 3 the numeral `2059 = {0,1,3,11}` and `2058 = {1,3,11}` tie at E_3 = 10 on the fibre (1,1,1,1,1), so rung 3
is a plateau. This experiment censuses the plateau exactly.

A chain-profile tree of height n is determined by the child set `S_h ⊆ {0,…,h−1}` of the single node at level h, with `h−1 ∈ S_h` (so the
level structure is right). There are `2^C(n,2)` of them, so n ≤ 6 (32,768 trees) is enumerable.

With `C_r` the chain counts, the ladder is

    C_1(v) = 1,   C_{r+1}(v) = Σ_{u ∈ S_{level v}} C_r(u),   E_r = Σ_v C_r(v).

Prediction to test (from the structure of the sum, not from a single datum): adding a node to a child set never decreases E_r, and a node `j`
contributes nothing at rung `r` when `C_{r-1}(j) = 0`, which happens exactly when `j < r−1`. So

    (P) the rung-r maximisers are exactly the trees whose child sets contain every level j ≥ r−1.

For r = 2 this says "contains every level ≥ 1", i.e. the numeral only, matching VON-C-000378's uniqueness. For r ≥ 3 it predicts a plateau.
The experiment tests (P) by brute force on every chain fibre of height ≤ 6.
"""

import itertools
import json
import pathlib


def key_of(S):
    """A hashable key for a chain tree."""
    return tuple(tuple(sorted(S.get(h, frozenset()))) for h in range(len(S) + 2))


def ladder_of_chain(n, S):
    """S[h] = child set of the node at level h (a set of levels). Returns E_1..E_{n+1}, plus the per-node C."""
    C = []                                    # C[r][h] = C_{r+1}(h)
    row0 = [1] * (n + 1)                      # C_1
    C.append(row0)
    for r in range(1, n + 2):
        prev = C[r - 1]
        C.append([sum(prev[j] for j in S.get(h, frozenset())) for h in range(n + 1)])
    # E_r = sum over levels of C_r
    return [sum(C[r][h] for h in range(n + 1)) for r in range(n + 1)]


def chain_trees(n):
    """Every chain-profile tree of height n: one child set per level h in 1..n, containing h-1."""
    options = []
    for h in range(1, n + 1):
        rest = [j for j in range(h - 1)]      # levels below, excluding h-1
        choices = []
        for mask in range(2 ** len(rest)):
            s = {h - 1} | {rest[i] for i in range(len(rest)) if (mask >> i) & 1}
            choices.append(frozenset(s))
        options.append(choices)
    for combo in itertools.product(*options):
        yield {h + 1: combo[h] for h in range(n)}


def free_pairs(n, r):
    """The pairs (h, j) whose membership in S_h is *free* on the rung-r maximisers:
    j <= r-3 and h >= n-r+3+j.  Derived from the data, then checked below."""
    return [(h, j) for j in range(0, r - 2) for h in range(n - r + 3 + j, n + 1)]


def realises(S, n, r):
    """Does the tree realise one of the predicted freedom patterns: full, minus any subset of the free pairs?"""
    free = set(free_pairs(n, r))
    for h in range(1, n + 1):
        for j in range(0, h):
            if (h, j) in free:
                continue
            if j not in S.get(h, frozenset()):
                return False
    return True


def contains_high(S, n, r, offset):
    """Does every child set contain every level j >= r - offset?"""
    for h in range(1, n + 1):
        for j in range(r - offset, h):
            if j not in S.get(h, frozenset()):
                return False
    return True


def neutral_omissions(n, r):
    """Which single omissions from the FULL family leave rung r unchanged?
    Rung r counts chains of r nodes, so the claim is: neutral iff h - j >= n - r + 3."""
    full = {h: frozenset(range(h)) for h in range(1, n + 1)}
    base = ladder_of_chain(n, full)[r - 1]
    out = []
    for h in range(2, n + 1):
        for j in range(0, h):
            S = dict(full)
            S[h] = frozenset(full[h] - {j})
            if ladder_of_chain(n, S)[r - 1] == base:
                out.append((h, j))
    return out


def gap_law(n):
    """Check: neutral single omissions == {(h,j) : h - j >= n - r + 3}, for every rung r >= 2."""
    rows = []
    for r in range(2, n + 2):
        measured = set(neutral_omissions(n, r))
        predicted = {(h, j) for h in range(2, n + 1) for j in range(0, h) if h - j >= n - r + 3}
        rows.append({"rung": r, "measured": sorted(measured), "predicted": sorted(predicted),
                     "holds": measured == predicted})
    return rows


def main():
    census = []
    for n in range(1, 7):
        trees = list(chain_trees(n))
        width = n + 1
        for r in range(1, n + 2):             # rungs E_1..E_{n+1}; E_1 is the width
            vals = [(ladder_of_chain(n, S)[r - 1], S) for S in trees]
            mx = max(v for v, _ in vals)
            argmax = [S for v, S in vals if v == mx]
            predicted = [S for S in trees if contains_high(S, n, r, 1)]      # (P):  j >= r-1
            predicted2 = [S for S in trees if contains_high(S, n, r, 2)]     # (P'): j >= r-2
            census.append({
                "height": n,
                "width": width,
                "rung": r,
                "trees": len(trees),
                "max": mx,
                "num_maximisers": len(argmax),
                "num_predicted": len(predicted),
                "prediction_holds": {key_of(S) for S in argmax} == {key_of(S) for S in predicted},
                "num_predicted_shifted": len(predicted2),
                "num_free_pairs": len(free_pairs(n, r)),
                "free_pairs": free_pairs(n, r),
                # r = 1 is degenerate: E_1 = width is constant on a fibre, so every tree is a maximiser
                "free_pair_prediction_holds": (r >= 2) and ({key_of(S) for S in argmax}
                    == {key_of(S) for S in trees if realises(S, n, r)}),
                "prediction_shifted_holds": {key_of(S) for S in argmax} == {key_of(S) for S in predicted2},
                "all_maximisers_are_predicted": all(S in predicted for S in argmax),
                "all_predicted_attain": all(S in argmax for S in predicted),
            })

    rows = [c for c in census]
    gaps = {n: gap_law(n) for n in range(3, 8)}

    out = {
        "experiment": "von-e-207",
        "gap_law": {"law": "a single omission (h,j) is neutral at rung r iff h - j >= n - r + 3",
                    "all_hold": all(row["holds"] for rows in gaps.values() for row in rows),
                    "by_n": {str(n): rows for n, rows in gaps.items()}},
        "question": "on a chain fibre, are the rung-r maximisers exactly the trees containing every level >= r-1?",
        "prediction": "(P) maximisers at rung r = trees whose child sets contain every level j >= r-1",
        "all_hold": all(c["prediction_holds"] for c in rows),
        "all_hold_shifted": all(c["prediction_shifted_holds"] for c in rows),
        "free_pair_characterisation_all_hold": all(c["free_pair_prediction_holds"] for c in rows if c["rung"] >= 2),
        "free_pair_note": "checked for 2 <= r <= n+1; r = 1 is degenerate (E_1 = width is constant on the fibre)",
        "free_pair_characterisation": "maximisers at rung r = full trees, minus any subset of the free pairs (h,j) with j <= r-3 and h >= n-r+3+j",
        "corrected_prediction": "(P') maximisers at rung r = trees whose child sets contain every level j >= r-2; levels below are arbitrary",
        "rows": rows,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))

    print(f"{'n':>3} {'width':>5} {'rung':>4} {'trees':>6} {'max':>5} {'#max':>5} {'#pred':>5}  holds")
    for c in rows:
        print(f"{c['height']:>3} {c['width']:>5} {c['rung']:>4} {c['trees']:>6} {c['max']:>5} "
              f"{c['num_maximisers']:>5} {c['num_predicted']:>5}  {c['prediction_holds']}")
    print(f"gap law (h-j >= n-r+3) holds for every n <= 7 and every rung: {out['gap_law']['all_hold']}")
    print(f"(P)  j >= r-1 holds on every pair: {out['all_hold']}")
    print(f"(P') j >= r-2 holds on every pair: {out['all_hold_shifted']}")
    print(f"free-pair characterisation holds on every pair: {out['free_pair_characterisation_all_hold']}")


if __name__ == "__main__":
    main()
