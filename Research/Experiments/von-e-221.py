"""von-e-221 — is the top layer's dominance a *weight* effect or a *chain-count* effect?

`von-e-220` (`VON-C-000454`) measured that at rung `n` the dominant layer of

    deficit n v = sum_{k<n} chainSum (omittedWeight k) (n-1-k) v          (VON-C-000451)

is almost always `k = n-1` — the layer with **zero** code steps below the top. It also recorded the caveat that layers are
weighted by `omittedWeight k`, which grows with `k`, so dominance may be built in. This experiment separates the two factors.

Each layer is a weighted chain sum, so it decomposes as

    layer_k  =  chainSum (omittedWeight k) d v        with d = n-1-k
             <=  (max weight over the chains) * (number of chains)
             =   omittedWeight k v * codeChainCount d v        (weights are monotone along a path)

The two factors move in opposite directions with `k`: deeper means *more* chains (`d` larger) but *less* weight (`omittedWeight k`
smaller, since it counts chains `k` levels down). So measuring the two separately says which one the deficit follows.

Q1  for each rung and layer, the mean chain factor `codeChainCount d v` and the mean weight factor `omittedWeight k v`
Q2  which layer maximises each factor separately
Q3  given that the top layer has `d = 0`, i.e. exactly one chain, how can it dominate? (answer: the weight must be huge)
Q4  the per-chain weight `omittedWeight (n-1) v` as a fraction of the whole deficit, which is the honest locality measure

Deterministic, exact integers, no randomness. Within these bounds the code height never exceeds 4, so `EncTower (H v) <= 16`.
"""

import json
import pathlib


def kids(t: int) -> list[int]:
    """Bit positions of t: the codes of t's children."""
    out, i = [], 0
    while t:
        if t & 1:
            out.append(i)
        t >>= 1
        i += 1
    return out


def heights(nmax: int) -> list[int]:
    H = [0] * (nmax + 1)
    for v in range(1, nmax + 1):
        ks = kids(v)
        H[v] = 1 + max(H[c] for c in ks) if ks else 1
    return H


def chain_tab(kid_fn, nmax: int, rmax: int) -> list[list[int]]:
    tab = [[1] * (nmax + 1)]
    for _ in range(rmax):
        prev = tab[-1]
        tab.append([sum(prev[u] for u in kid_fn(v)) for v in range(nmax + 1)])
    return tab


def weighted_tab(kid_fn, weight: list[int], nmax: int, rmax: int) -> list[list[int]]:
    tab = [weight[:]]
    for _ in range(rmax):
        prev = tab[-1]
        tab.append([sum(prev[u] for u in kid_fn(v)) for v in range(nmax + 1)])
    return tab


def mean(xs):
    return round(sum(xs) / len(xs), 6) if xs else None


def main() -> int:
    nmax = 4000
    rmax = 5
    H = heights(nmax)
    code = chain_tab(kids, nmax, rmax)
    full_kids = lambda v: [u for u in range(v) if H[u] < H[v]]
    full = chain_tab(full_kids, nmax, rmax)

    omitted = [sorted(set(full_kids(v)) - set(kids(v))) for v in range(nmax + 1)]
    omitted_weight = [
        [sum(full[k][w] for w in omitted[v]) for v in range(nmax + 1)] for k in range(rmax + 1)
    ]

    def layer(k: int, n: int) -> list[int]:
        d = n - 1 - k
        if d < 0:
            return [0] * (nmax + 1)
        return weighted_tab(kids, omitted_weight[k], nmax, d)[d]

    per_rung = {}
    for n in range(1, rmax + 1):
        tops = [v for v in range(1, nmax + 1) if full[n][v] - code[n][v] > 0]
        if not tops:
            # A rung with no positive deficit inside the bound is *unmeasured*, not "empty on both sides":
            # VON-C-000454 records the same distinction for rung-5 in von-e-218.
            per_rung[str(n)] = {"rows": [], "unmeasured_within_bound": True,
                                "argmax_chain_factor": None, "argmax_weight_factor": None,
                                "argmax_layer": None}
            continue
        rows = []
        for k in range(n):
            d = n - 1 - k
            lay = layer(k, n)
            rows.append({
                "layer_k": k,
                "depth_d": d,
                "mean_chain_factor": mean([code[d][v] for v in tops]),
                "mean_weight_factor": mean([omitted_weight[k][v] for v in tops]),
                "mean_layer": mean([lay[v] for v in tops]),
                "max_chain_factor_layer": None,
                "max_weight_factor_layer": None,
            })
        # which layer maximises each factor
        by_chain = max(rows, key=lambda r: r["mean_chain_factor"] or 0)["layer_k"]
        by_weight = max(rows, key=lambda r: r["mean_weight_factor"] or 0)["layer_k"]
        by_layer = max(rows, key=lambda r: r["mean_layer"] or 0)["layer_k"]
        per_rung[str(n)] = {
            "rows": rows,
            "argmax_chain_factor": by_chain,
            "argmax_weight_factor": by_weight,
            "argmax_layer": by_layer,
        }

    # Q4: per-chain weight of the top layer versus the whole deficit
    locality = []
    per_chain_ratio = []
    for n in range(1, rmax + 1):
        tops = [v for v in range(1, nmax + 1) if full[n][v] - code[n][v] > 0]
        for v in tops:
            total = full[n][v] - code[n][v]
            if total:
                locality.append(omitted_weight[n - 1][v] / total)
                chains = code[0][v]  # one chain at depth 0
                per_chain_ratio.append(omitted_weight[n - 1][v] / (chains * total) if chains else 0.0)

    results = {
        "experiment": "von-e-221",
        "question": "is the top layer's dominance a weight effect or a chain-count effect?",
        "n_max": nmax,
        "r_max": rmax,
        "max_height_within_bound": max(H),
        "per_rung": per_rung,
        "top_weight_over_deficit": {
            "mean": mean(locality),
            "min": round(min(locality), 6) if locality else None,
            "max": round(max(locality), 6) if locality else None,
        },
        "top_weight_per_chain_over_deficit": mean(per_chain_ratio),
    }

    print("von-e-221: weight effect or chain-count effect?")
    print(f"  bounds: v <= {nmax}, rungs 1..{rmax}; max code height {max(H)}")
    for n in sorted(per_rung, key=int):
        pr = per_rung[n]
        print(f"  rung {n}: argmax layer by chains={pr['argmax_chain_factor']} "
              f"by weight={pr['argmax_weight_factor']} by aggregate={pr['argmax_layer']}")
        for r in pr["rows"]:
            print(f"    k={r['layer_k']} d={r['depth_d']}: chains~{r['mean_chain_factor']} "
                  f"weight~{r['mean_weight_factor']} layer~{r['mean_layer']}")
    print(f"  top-layer weight / deficit: {results['top_weight_over_deficit']}")
    print(f"  per-chain locality measure: {results['top_weight_per_chain_over_deficit']}")

    measured = [n for n in per_rung if not per_rung[n].get("unmeasured_within_bound")]
    results["verdict"] = {
        "rungs_measured": sorted(int(n) for n in measured),
        "weight_argmax_is_top_at": sorted(
            int(n) for n in measured if per_rung[n]["argmax_weight_factor"] == int(n) - 1
        ),
        "aggregate_argmax_is_top_at": sorted(
            int(n) for n in measured if per_rung[n]["argmax_layer"] == int(n) - 1
        ),
        "chain_argmax_is_top_at": sorted(
            int(n) for n in measured if per_rung[n]["argmax_chain_factor"] == int(n) - 1
        ),
        "note": "the chain factor never favours the top (depth 0 has exactly one chain), so any top dominance is a "
                "weight effect or an artefact of which tops contribute at each layer",
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"  verdict: {results['verdict']}")
    print(f"  artefact: {out.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
