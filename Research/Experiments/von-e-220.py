"""von-e-220 — which layer of the deficit's path sum carries the deficit?

`VON-C-000451` proves the deficit is an exact finite sum rather than a bound:

    deficit n v = sum_{k<n} chainSum (omittedWeight k) (n-1-k) v

The k-th layer counts the level-full chains rooted at v that meet their *first* missing edge k levels below the top, and
`omittedWeight k u` is the total level-full chain weight below the missing edges at u. `VON-C-000453` then places both ends of the
quantitative gap in one scale:

    chainSum #omitted (n-1) v  <=  deficit n v  <=  (EncTower (H v))^n

Q1  does the identity hold numerically at every (n, v) checked?  (a check of the implementation, not evidence for the theorem)
Q2  which layer k maximises the summand, as a function of the rung n?
Q3  what share of the deficit does the top layer (k = n-1, no code steps) carry, and what share the bottom layer (k = 0)?
Q4  how large is the lower bound `chainSum #omitted (n-1) v` relative to the upper end's scale `(EncTower (H v))^n`?

Q2-Q4 are the empirical content: the theorems say the layers exist and bound the deficit, not which layer matters. Deterministic, no randomness.

Everything is computed exactly in Python integers. Within these bounds the code height never exceeds 4, so `EncTower (H v) <= 16` and the
level-full child sets are tiny; no truncation or modulus is involved.
"""

import json
import pathlib


def kids(t: int) -> list[int]:
    """Bit positions of t: the codes of t's children."""
    out = []
    i = 0
    while t:
        if t & 1:
            out.append(i)
        t >>= 1
        i += 1
    return out


def heights(nmax: int) -> list[int]:
    """H v = 1 + max over children of H c, computed in increasing v (children are smaller)."""
    H = [0] * (nmax + 1)
    for v in range(1, nmax + 1):
        ks = kids(v)
        H[v] = 1 + max(H[c] for c in ks) if ks else 1
    return H


def tower(h: int) -> int:
    """EncTower h: 0, 1, 2, 4, 16, 65536, ..."""
    out = 0
    for _ in range(h):
        out = 2 ** out
    return out


def chain_tab(kid_fn, nmax: int, rmax: int) -> list[list[int]]:
    """tab[r][v] = number of chains of r+1 nodes topped at v; row 0 is all ones."""
    tab = [[1] * (nmax + 1)]
    for _ in range(rmax):
        prev = tab[-1]
        tab.append([sum(prev[u] for u in kid_fn(v)) for v in range(nmax + 1)])
    return tab


def weighted_tab(kid_fn, weight: list[int], nmax: int, rmax: int) -> list[list[int]]:
    """tab[r][v] = chainSum weight r v: chains of r+1 nodes topped at v, weighted at the bottom node."""
    tab = [weight[:]]
    for _ in range(rmax):
        prev = tab[-1]
        tab.append([sum(prev[u] for u in kid_fn(v)) for v in range(nmax + 1)])
    return tab


def main() -> int:
    nmax = 1000
    rmax = 6
    H = heights(nmax)
    code = chain_tab(kids, nmax, rmax)
    full_kids = lambda v: [u for u in range(v) if H[u] < H[v]]
    full = chain_tab(full_kids, nmax, rmax)

    omitted = [sorted(set(full_kids(v)) - set(kids(v))) for v in range(nmax + 1)]
    omitted_weight = [
        [sum(full[k][w] for w in omitted[v]) for v in range(nmax + 1)] for k in range(rmax + 1)
    ]

    def layer(k: int, n: int) -> list[int]:
        """chainSum (omittedWeight k) (n-1-k) v."""
        depth = n - 1 - k
        if depth < 0:
            return [0] * (nmax + 1)
        return weighted_tab(kids, omitted_weight[k], nmax, depth)[depth]

    identity_checks = 0
    identity_failures = []
    dominance = {}
    top_shares, bottom_shares, scale_ratios = [], [], []

    for n in range(1, rmax + 1):
        layers = [layer(k, n) for k in range(n)]
        for v in range(1, nmax + 1):
            total = full[n][v] - code[n][v]
            if total <= 0:
                continue
            parts = [layers[k][v] for k in range(n)]
            identity_checks += 1
            if sum(parts) != total:
                identity_failures.append({"n": n, "v": v, "sum_layers": sum(parts), "deficit": total})
            best = max(range(n), key=lambda k: parts[k])
            dominance.setdefault(str(n), {})
            dominance[str(n)][str(best)] = dominance[str(n)].get(str(best), 0) + 1
            top_shares.append(parts[n - 1] / total)
            bottom_shares.append(parts[0] / total)
            upper = tower(H[v]) ** n
            if upper:
                scale_ratios.append(parts[0] / upper)

    stats = lambda xs: {
        "mean": round(sum(xs) / len(xs), 6) if xs else None,
        "min": round(min(xs), 6) if xs else None,
        "max": round(max(xs), 6) if xs else None,
    }

    results = {
        "experiment": "von-e-220",
        "question": "which layer of deficit n v = sum_{k<n} chainSum (omittedWeight k) (n-1-k) v carries the deficit?",
        "n_max": nmax,
        "r_max": rmax,
        "max_height_within_bound": max(H),
        "identity_checks": identity_checks,
        "identity_failures_total": len(identity_failures),
        "identity_failures_sample": identity_failures[:5],
        "dominant_layer_by_rung": dominance,
        "top_layer_share": stats(top_shares),
        "bottom_layer_share": stats(bottom_shares),
        "lower_over_upper_scale": stats(scale_ratios),
    }

    print("von-e-220: which layer of the deficit path sum carries the deficit?")
    print(f"  bounds: v <= {nmax}, rungs 1..{rmax}; max code height {max(H)}")
    print(f"  Q1 deficit = sum of layers: {identity_checks} checks, {len(identity_failures)} failures")
    for n in sorted(dominance, key=int):
        print(f"  Q2 dominant layer at rung {n}: {dominance[n]}")
    print(f"  Q3 top-layer share    {results['top_layer_share']}")
    print(f"     bottom-layer share {results['bottom_layer_share']}")
    print(f"  Q4 bottom layer as a fraction of (EncTower H)^n: {results['lower_over_upper_scale']}")

    results["verdict"] = {
        "identity_holds": len(identity_failures) == 0,
        "bottom_layer_dominates": all(
            int(k) == 0 for d in dominance.values() for k in d
        ),
        "note": "the identity is a theorem (VON-C-000451); Q1 only checks this implementation. "
                "Q2-Q4 are the empirical content.",
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"  verdict: {results['verdict']}")
    print(f"  artefact: {out.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
