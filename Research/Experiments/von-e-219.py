"""von-e-219 — is the chain ladder's height exactly the node's height?

`VON-C-000433` proves, for the interned-tree encoding,

    codeChainCount r v > 0  ↔  r ≤ H v

i.e. **rung `r` is occupied at `v` exactly when the node is at least `r` high**. The forward direction (`codeChainCount_eq_zero_of_lt`) is a pigeonhole on heights;
the converse (`chains_nonempty_of_le_height`) descends one level at a time, using `Von.exists_kid_height`.

This experiment checks the equivalence exhaustively over the codes `0 … n_max`, for the code family **and** for the level-full family of the same height, and
reports the largest `r` at which each rung dies. The level-full case matters because its converse is *not* what the theorem proves: the level-full family
allows every lower code as a child, so it should be at least as tall, and the measured answer tells whether its height is also exactly `H v`.

The `H ≤ 4` regime inside `n ≤ 65535` is why `von-e-218` saw rungs `≥ 5` empty on both sides; this experiment states the reason rather than the symptom.
Deterministic: no randomness, and the same tables are recomputed from scratch on each run.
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
    H = [0] * (nmax + 1)
    for v in range(1, nmax + 1):
        ks = kids(v)
        H[v] = 1 + max(H[c] for c in ks) if ks else 1
    return H


def chain_counts(kid_fn, nmax: int, rmax: int) -> list[list[int]]:
    tab = [[1] * (nmax + 1)]
    for _ in range(rmax):
        prev = tab[-1]
        tab.append([sum(prev[u] for u in kid_fn(v)) for v in range(nmax + 1)])
    return tab


def main() -> int:
    results = []
    verdicts = {}
    for nmax in (200, 2000, 20000):
        H = heights(nmax)
        rmax = 8
        code = chain_counts(kids, nmax, rmax)
        full = chain_counts(lambda v: [u for u in range(v) if H[u] < H[v]], nmax, rmax)
        for name, tab in (("code", code), ("levelfull", full)):
            failures = [
                {"v": v, "r": r, "count": tab[r][v], "height": H[v]}
                for v in range(nmax + 1)
                for r in range(rmax + 1)
                if (tab[r][v] > 0) != (r <= H[v])
            ]
            tallest = max(H)
            results.append({
                "n_max": nmax,
                "family": name,
                "checks": (nmax + 1) * (rmax + 1),
                "failures": len(failures),
                "first_failures": failures[:5],
                "max_height": tallest,
                "rungs_above_max_height_all_empty": all(
                    tab[r][v] == 0
                    for r in range(tallest + 1, rmax + 1)
                    for v in range(nmax + 1)
                ),
            })
            verdicts[f"{name}@{nmax}"] = len(failures) == 0

    payload = {
        "experiment": "von-e-219",
        "question": "is chainCount r v > 0 exactly when r <= H v, in the code and level-full families?",
        "results": results,
        "verdict_all_failures_zero": all(verdicts.values()),
        "note": ("the equivalence is proved in the code family (VON-C-000433); the level-full measurement is a check that it holds there too, "
                 "where the theorem does not assert it"),
    }
    out = pathlib.Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(payload, indent=2) + "\n")
    print(json.dumps({"verdict_all_failures_zero": payload["verdict_all_failures_zero"],
                      "results": results}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
