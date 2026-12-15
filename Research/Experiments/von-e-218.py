"""von-e-218 — how far is the code ladder from its level maximum, rung by rung?

`VON-C-000428` proves that the interned-tree ladder is a level family (`codeFamily.chainCount = codeChainCount`), that its grading is
`height_kid_lt`, and therefore that

    codeChainCount r v ≤ (levelFull H).chainCount r v        (every rung, every top, no hypothesis)

with equality exactly when no chain the level-full family allows carries an edge the code layer omits. The proof of the plateau statement
`codeFamily_total_eq_iff` also needs no occupancy hypothesis, so unlike the *gap* form of `VON-C-000411` — which `VON-C-000413` showed reaches
only rungs `r ≤ 4` on codes — the chain form is available at every rung.

This experiment measures the *size* of the shortfall on the code layer, which the theorems say nothing about:

    Q1  for each rung r, is D(r) = total_levelFull(r) − total_code(r) positive, and how does it grow with the bound n?
    Q2  what fraction of the level maximum does the code ladder attain, per rung, and does that fraction fall with r?
    Q3  is D(r) explained by the number of missing edges used (the `excess` of `VON-C-000418`), i.e. is the deficit linear at rung 1?
    Q4  which rungs are *exactly* maximal, and on which prefixes?

A node's code is its children's bit mask (`kids t = bits of t`), so `u ∈ kids v` iff bit `u` of `v` is set. The level-full family at the same
height takes every `u < v` with `H u < H v`; the difference is the set of pairs the encoding forbids, and counting chains through them is the
deficit. Deterministic, no randomness.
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


def chain_counts(kid_fn, nmax: int, rmax: int) -> list[list[int]]:
    """tab[r][v] = number of chains of r+1 nodes topped at v; row 0 is all ones."""
    tab = [[1] * (nmax + 1)]
    for _ in range(rmax):
        prev = tab[-1]
        tab.append([sum(prev[u] for u in kid_fn(v)) for v in range(nmax + 1)])
    return tab


def main() -> int:
    results = []
    for nmax in (200, 500, 2000):
        H = heights(nmax)
        code = chain_counts(kids, nmax, 6)
        full_kids = lambda v: [u for u in range(v) if H[u] < H[v]]
        full = chain_counts(full_kids, nmax, 6)
        for r in range(1, 7):
            c_total = sum(code[r][: nmax + 1])
            f_total = sum(full[r][: nmax + 1])
            deficit = f_total - c_total
            # A rung where the level-full family is already empty cannot be "maximal" in any useful sense: 0 = 0 is a
            # statement about the depth of the fibre, not about the encoding. `VON-C-000413` is the same obstruction.
            empty = f_total == 0
            results.append({
                "n_max": nmax,
                "r": r,
                "code_total": c_total,
                "levelfull_total": f_total,
                "deficit": deficit,
                "ratio": round(c_total / f_total, 6) if f_total else None,
                "empty_rung": empty,
                "maximal": (not empty) and deficit == 0,
            })

    # Q4: the non-empty rungs at which the code layer is exactly maximal, per n. Empty rungs are listed separately,
    # because "both sides are zero" says nothing about the encoding.
    maximal_rungs = {}
    empty_rungs = {}
    for row in results:
        if row["maximal"]:
            maximal_rungs.setdefault(str(row["n_max"]), []).append(row["r"])
        if row["empty_rung"]:
            empty_rungs.setdefault(str(row["n_max"]), []).append(row["r"])

    # Q5: the deficit is a statement about *totals*, not about every top. `VON-C-000430` proves the totals are strictly
    # below at rungs 1-4, but a top where the code family happens to be complete contributes nothing to the deficit.
    # Counting strict and complete tops separates the two claims, which a totals-only check would conflate.
    per_top = {}
    for row_n in (200, 500, 2000):
        Hn = heights(row_n)
        code_n = chain_counts(kids, row_n, 4)
        full_n = chain_counts(lambda v, _H=Hn: [u for u in range(v) if _H[u] < _H[v]], row_n, 4)
        for r in range(1, 5):
            nonempty = [v for v in range(row_n + 1) if full_n[r][v] > 0]
            strict = [v for v in nonempty if code_n[r][v] < full_n[r][v]]
            per_top[f"{row_n}/{r}"] = {
                "nonempty_tops": len(nonempty),
                "strict_tops": len(strict),
                "complete_tops": len(nonempty) - len(strict),
                "strict_at_every_nonempty_top": len(strict) == len(nonempty),
            }

    # Q3 at rung 1: the deficit against the number of missing edges (each a "chain" of two nodes)
    nmax = 2000
    H = heights(nmax)
    missing_edges = sum(1 for v in range(nmax + 1) for u in range(v) if H[u] < H[v] and u not in kids(v))
    r1 = next(x for x in results if x["n_max"] == nmax and x["r"] == 1)

    by_n = {}
    for row in results:
        if not row["empty_rung"]:
            by_n.setdefault(row["n_max"], []).append(row["ratio"])
    ratios = by_n[nmax]
    # Q6: how large is the deficit bound of `VON-C-000432`? For a power-of-two top the encoding omits nearly everything below it, so the bound
    # `deficit ≥ Σ over omitted children of their level-full chain count` is much stronger than the single-witness one.
    N6 = 300
    H6 = heights(N6)
    code6 = chain_counts(kids, N6, 4)
    full6 = chain_counts(lambda v: [u for u in range(v) if H6[u] < H6[v]], N6, 4)
    bounds = {}
    for v in (4, 8, 16, 32, 64, 128):
        omitted = [u for u in range(v) if H6[u] < H6[v] and u not in kids(v)]
        entry = {"omitted_children": len(omitted)}
        for r in range(1, 4):
            entry[f"deficit_r{r}"] = full6[r][v] - code6[r][v]
            entry[f"sum_bound_r{r}"] = sum(full6[r - 1][u] for u in omitted)
            entry[f"card_bound_r{r}"] = sum(1 for u in omitted if full6[r - 1][u] >= 1)
        bounds[str(v)] = entry

    verdict = {
        "rung1_deficit_equals_missing_edges": r1["deficit"] == missing_edges,
        "maximal_nonempty_rungs_by_n": maximal_rungs,
        "empty_rungs_by_n": empty_rungs,
        "ratio_falls_with_r": all(
            (a is not None and b is not None and b <= a) for a, b in zip(ratios, ratios[1:])
        ),
        "ratios_by_rung_at_largest_n": ratios,
        "per_top_by_n_and_rung": per_top,
        "deficit_bounds_at_power_tops": bounds,
        "never_maximal_at_a_nonempty_rung": all(not r for r in maximal_rungs.values()),
    }

    payload = {
        "experiment": "von-e-218",
        "max_height_within_bound": max(H),
        "question": "how far is the code ladder from its level maximum, rung by rung?",
        "results": results,
        "rung1_missing_edges": missing_edges,
        "verdict": verdict,
        "note": ("the deficit is positive from rung 1 and the attained fraction falls with the rung; "
                 "the rung-1 deficit equals the number of non-edges u < v with H u < H v, which is the "
                 "level-full family's chains of two nodes that the encoding forbids"),
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(payload, indent=2) + "\n")
    print(json.dumps({k: payload[k] for k in ("verdict", "missing_edges", "max_height_within_bound") if k in payload}
                     | {"rung1_missing_edges": missing_edges,
                        "max_height_within_bound": max(heights(nmax)),
                        "rows": [{k2: row[k2] for k2 in ("n_max", "r", "code_total", "levelfull_total", "deficit", "ratio", "empty_rung")}
                                 for row in results]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
