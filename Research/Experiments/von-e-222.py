"""von-e-222 — the rung-2 aggregate: does `sum_{v < EncTower (h+1)} deficit 2 v` have a closed form?

Rung 1 is closed (`VON-C-000457`-`-000462`): the per-code deficit is a digit statistic and its aggregate is a census minus a digit sum, sandwiched at half the
census. Rung 2 has an explicit two-layer form (`VON-C-000456`):

    deficit 2 v = omittedWeight 1 v + sum_{u in kids v} #omitted u

but nothing is known about its *aggregate*. Digit sums provably do not apply here (`VON-C-000459`), and `von-e-220`/`-221` found the top layer dominating and
identified that dominance as a weight effect rather than a chain-count effect. This experiment asks what the aggregate itself is.

Q1  does `deficit 2 v` computed from the closed forms match a direct chain count, for every v < 300?  (a check of the implementation)
Q2  what is `sum_v deficit 2 v` over a full tower block, at h = 1, 2, 3, 4?
Q3  how do the two layers split that aggregate, and does the split sum back to the total?
Q4  is the second layer's aggregate `2^(M-1) * sum_{u < M} #omitted u` with M = EncTower h?  (bit-counting prediction: exactly half of the `v < 2^M` have bit
    u set, and only bits `u < M` occur at all)
Q5  is the first layer's aggregate `2^(M-1) * sum_{u < M} omittedWeight 1 u`, or does the height condition `w < EncTower (H v)` break the half-bit count?

Q1 is a self-check. Q2-Q5 are the empirical content: they decide whether rung 2 is a digit statistic too, or genuinely needs a heavier instrument.

Deterministic. All arithmetic is exact Python integers. Within these bounds the code height never exceeds 4, so `EncTower (H v) <= 16` and `#omitted <= 16`.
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


def main() -> int:
    nmax = tower(5)  # 65536
    H = heights(nmax)
    enc = [tower(h) for h in range(6)]

    kids_cache = [kids(v) for v in range(nmax + 1)]
    kid_set = [set(k) for k in kids_cache]
    ck = [len(k) for k in kids_cache]
    omitted_card = [enc[H[v]] - ck[v] for v in range(nmax + 1)]

    # level-full chain counts by the recurrence over *numerals*:
    #   F1 u = #levelFull-kids u = EncTower (H u)
    #   F2 v = sum_{u < EncTower (H v)} F1 u
    F1 = [enc[H[u]] for u in range(nmax + 1)]
    F2 = [sum(F1[u] for u in range(enc[H[v]])) for v in range(nmax + 1)]
    L2 = F2

    # cross-check against the closed form of VON-C-000444: L2 v = sum_{j < H v} EncTower j * (EncTower (j+1) - EncTower j)
    closed_ok = all(
        L2[v] == sum(enc[j] * (enc[j + 1] - enc[j]) for j in range(H[v])) for v in range(nmax + 1)
    )

    # code chain count at rung 2: C2 v = sum over kids of #kids
    C2 = [sum(ck[u] for u in kids_cache[v]) for v in range(nmax + 1)]

    deficit2_closed = [L2[v] - C2[v] for v in range(nmax + 1)]

    # omittedWeight 1 v = sum over level-full children w of v that are NOT code children, of EncTower (H w)
    ow1 = []
    for v in range(nmax + 1):
        tot = 0
        for w in range(enc[H[v]]):
            if w not in kid_set[v]:
                tot += enc[H[w]]
        ow1.append(tot)

    # Q1: independent direct count of level-full 2-chains and code 2-chains, for small v
    q1_checks = 0
    q1_failures = []
    for v in range(301):
        full2 = sum(len(range(enc[H[u]])) for u in range(enc[H[v]]))
        code2 = sum(ck[u] for u in kids_cache[v])
        q1_checks += 1
        if (L2[v], C2[v]) != (full2, code2):
            q1_failures.append({"v": v, "closed": [L2[v], C2[v]], "direct": [full2, code2]})

    blocks = {}
    for h in range(1, 5):
        N = tower(h + 1)
        M = tower(h)
        tot = sum(deficit2_closed[v] for v in range(N))
        l1 = sum(ow1[v] for v in range(N))
        l2 = sum(sum(omitted_card[u] for u in kids_cache[v]) for v in range(N))
        pred2 = 2 ** (M - 1) * sum(omitted_card[u] for u in range(M)) if M >= 1 else 0
        pred1 = 2 ** (M - 1) * sum(ow1[u] for u in range(M)) if M >= 1 else 0
        blocks[h] = {
            "N": N,
            "M": M,
            "sum_deficit2": tot,
            "layer1_omittedWeight": l1,
            "layer2_child_omitted": l2,
            "layers_sum_to_total": l1 + l2 == tot,
            "layer2_halfbit_predicted": pred2,
            "layer2_halfbit_exact": l2 == pred2,
            "layer1_halfbit_predicted": pred1,
            "layer1_halfbit_exact": l1 == pred1,
            "sum_omitted_below_M": sum(omitted_card[u] for u in range(M)),
            "sum_ow1_below_M": sum(ow1[u] for u in range(M)),
            "deficit1_below_M": sum(enc[H[u]] - ck[u] for u in range(M)),
        }

    print(f"  bounds: v <= {nmax}; max code height {max(H)}")
    print(f"  Q1 closed forms vs direct counts (v <= 300): {q1_checks} checks, {len(q1_failures)} failures")
    for h in sorted(blocks):
        b = blocks[h]
        print(f"  h={h}  N={b['N']:<6} M={b['M']:<6} sum deficit2 = {b['sum_deficit2']}")
        print(f"        layers: omittedWeight {b['layer1_omittedWeight']}  +  child-omitted {b['layer2_child_omitted']}"
              f"   (sum ok: {b['layers_sum_to_total']})")
        print(f"        Q4 layer2 == 2^(M-1)*sum_omitted({b['sum_omitted_below_M']}) = {b['layer2_halfbit_predicted']}"
              f"  exact: {b['layer2_halfbit_exact']}")
        print(f"        Q5 layer1 == 2^(M-1)*sum_ow1({b['sum_ow1_below_M']}) = {b['layer1_halfbit_predicted']}"
              f"  exact: {b['layer1_halfbit_exact']}")

    results = {
        "nmax": nmax,
        "max_height": max(H),
        "q1_checks": q1_checks,
        "q1_failures": q1_failures[:5],
        "closed_form_000444_cross_check": closed_ok,
        "blocks": {str(k): v for k, v in blocks.items()},
    }
    results["verdict"] = {
        "closed_forms_match_direct": len(q1_failures) == 0,
        "layers_sum_to_deficit2": all(b["layers_sum_to_total"] for b in blocks.values()),
        "layer2_is_halfbit_law": all(b["layer2_halfbit_exact"] for b in blocks.values()),
        "layer1_is_halfbit_law": all(b["layer1_halfbit_exact"] for b in blocks.values()),
        "note": "Q1 checks this implementation against a direct count; Q2-Q5 are the measurements.",
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"  verdict: {results['verdict']}")
    print(f"  artefact: {out.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
