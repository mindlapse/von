#!/usr/bin/env python3
"""von-e-247 -- is `e_1 <= e_2` automatic, and from which length?

QUESTION. Every result since `-000526` has concerned the two rungs below the top, `e_{h-2} <= e_{h-1}`. `VON-C-000532`
corrected an earlier claim that the length-3 case was *below* those rungs: at `h = 3` they are the same pair. The genuinely
sub-top question at `h = 4` is therefore `e_1 <= e_2`, and nothing in the library states it.

It is not automatic at every length. At `h = 2` the statement is `w_0w_1 >= w_0 + w_1`, which fails at `(1,5)`: `5 < 6`.
So the question is from which `h` the comparison becomes automatic.

WHAT IS MEASURED. For each `h`, whether `e_1 <= e_2` holds for all families with `1 <= w_i <= C`, and the smallest
counterexample if one exists. Two populations: exhaustive over the cap, and seeded random families with larger weights, so a
failure caused by a single very large weight is not missed by a small cap.

WHY IT MATTERS. If the comparison is automatic from some `h_0`, then all rungs below it are free and the Newton question
begins higher than `-000532` assumed. If it fails at every `h`, then the sub-top region is genuinely hard immediately and
`-000532`'s localisation was right for a different reason than it gave.

ARITHMETIC. `e` is computed with exact integers by the standard recurrence; no floats.

HONEST LIMIT. Exhaustion is capped, and a failure needing weights above the cap would be missed by the exhaustive half --
which is why the random half uses much larger weights. Neither establishes the general claim; only a proof does.

RESULT to the sibling .json.
"""
import json
import pathlib
import random


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def check(w):
    e = esymm(w)
    return {"h": len(w), "e1": e[1], "e2": e[2] if len(e) > 2 else None,
            "holds": len(e) > 2 and e[1] <= e[2]}


def main():
    out = {"claims": {}, "per_h": {}, "notes": [], "witnesses": {}}
    CAP = 12

    for h in (2, 3, 4, 5):
        failures = 0
        smallest = None
        total = 0
        cur = []

        def rec(i):
            nonlocal failures, smallest, total
            if i == h:
                total += 1
                if not check(cur)["holds"]:
                    failures += 1
                    key = (max(cur), sum(cur), list(cur))
                    if smallest is None or key < (max(smallest[2]), sum(smallest[2]), smallest[2]):
                        smallest = (max(cur), sum(cur), list(cur))
                return
            for x in range(1, CAP + 1):
                cur.append(x)
                rec(i + 1)
                cur.pop()

        rec(0)
        out["per_h"][str(h)] = {"families": total, "cap": CAP, "failures": failures,
                                "smallest_failure": None if smallest is None else smallest[2]}

    # random half: much larger weights, so a single dominant weight is not hidden by the cap
    rng = random.Random(20261214)
    rand_rows = []
    for h in (2, 3, 4, 5, 6):
        fails = []
        for _ in range(3000):
            w = [rng.choice([1, 1, 2, 3, rng.randint(1, 60), rng.randint(1, 10 ** 6)]) for _ in range(h)]
            if not check(w)["holds"]:
                fails.append(w)
        rand_rows.append({"h": h, "samples": 3000, "failures": len(fails),
                          "example": sorted(fails, key=lambda v: (max(v), sum(v)))[0] if fails else None})
    out["witnesses"]["random"] = rand_rows

    h2 = out["per_h"]["2"]
    out["claims"]["fails_at_h_2"] = h2["failures"] > 0
    out["claims"]["automatic_from_some_h_at_or_below_5"] = all(
        out["per_h"][str(h)]["failures"] == 0 for h in (3, 4, 5))
    out["claims"]["automatic_at_every_h_measured_above_2"] = all(
        out["per_h"][str(h)]["failures"] == 0 for h in (3, 4, 5)) and all(
        r["failures"] == 0 for r in rand_rows if r["h"] >= 3)

    out["notes"].append(
        "`h = 2` is `w_0 w_1 >= w_0 + w_1`, which is `(w_0 - 1)(w_1 - 1) >= 1` and fails at `(1,5)`: `5 < 6`. So the "
        "comparison is NOT automatic at every length, and any proof must use `h >= 3`.")
    out["notes"].append(
        "The mechanism, if `h >= 3` is automatic: each `w_i` occurs in `h - 1` pair products, each at least `w_i`, so "
        "`2 e_2 >= (h - 1) sum w_i`. For `h >= 3` that gives `e_2 >= sum w_i` outright -- which would make the statement "
        "trivial above `h = 2` and would mean the sub-top region starts one rung higher than `-000532` assumed.")
    out["notes"].append(
        "That heuristic argument is checked against the data rather than trusted: the exhaustive half is capped at "
        f"`w_i <= {CAP}` and the random half draws weights up to `10^6`, so a failure driven by one dominant weight would "
        "show in the second population even if the first is too coarse.")
    out["notes"].append(
        "If the heuristic holds, the honest statement is `e_1 <= e_2` for `h >= 3` by a two-line counting argument, and the "
        "first genuinely hard sub-top comparison is `e_2 <= e_3` -- which `von-e-245` showed already fails at `h = 4`.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    for h, d in out["per_h"].items():
        print(f"  h={h}: {d['families']} families (cap {d['cap']}), {d['failures']} failures, "
              f"smallest={d['smallest_failure']}")
    for r in rand_rows:
        print(f"  random h={r['h']}: {r['failures']}/{r['samples']} failures, example={r['example']}")
    print(json.dumps(out["claims"], indent=1))


if __name__ == "__main__":
    main()
