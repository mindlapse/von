"""von-e-273 -- is `mShape_mul_sum_erase` (`-000609` lemma 3) non-vacuous and correctly oriented?

`Von.mShape_mul_sum_erase` (proved, axioms `propext, Classical.choice, Quot.sound`) asserts, for all weights `w`, all finite `s`, all `i, b`:

    sum_{a in s} w a * mShape w (s.erase a) i b  =  (b+1) * mShape w s i (b+1)

with `mShape w s i b = sum_{A in psc i s} (prod_{x in A} w x^2) * (sum_{B in psc b (s\\A)} prod_{x in B} w x)`.

**Why a check rather than trusted compilation.** `-000621` §2's merge test predicted the index that rises is `b`, not `i`, and the theorem
was written to that prediction. A proof that compiles confirms the *statement as written*, not the *prediction* — so the thing worth
checking independently is that the right-hand side is `(b+1) * mShape w s i (b+1)` and not, say, `(i+1) * mShape w s (i+1) b`. This
reports which side is actually produced, and the nonzero split so a reader can see the identity is not 0 = 0 (`-000521`, `-000522`).

Weights `w x = 3 + 7x + x^2` are deterministic and distinct, so no accidental product equality masks a term error. Stdlib only; exact
integer arithmetic; identical stdout on two runs.
"""

import json
import pathlib
from itertools import combinations


def psc(items, k):
    return list(combinations(items, k))


def mshape(w, s, i, b):
    total = 0
    for A in psc(s, i):
        sq = 1
        for x in A:
            sq *= w[x] ** 2
        rest = [x for x in s if x not in A]
        inner = 0
        for B in psc(rest, b):
            pr = 1
            for x in B:
                pr *= w[x]
            inner += pr
        total += sq * inner
    return total


def weights(n):
    return {x: 3 + 7 * x + x * x for x in range(n)}


def main():
    n_min, n_max, i_max, b_max = 3, 7, 3, 3
    checks = 0
    nonzero = 0
    failures = []
    wrong_orientation = []
    sample = None
    for n in range(n_min, n_max + 1):
        w = weights(n)
        s = list(range(n))
        for i in range(i_max + 1):
            for b in range(b_max + 1):
                lhs = sum(w[a] * mshape(w, [x for x in s if x != a], i, b) for a in s)
                rhs = (b + 1) * mshape(w, s, i, b + 1)
                # the orientation that -000621 section 2 predicted would be WRONG
                alt = (i + 1) * mshape(w, s, i + 1, b)
                checks += 1
                if lhs != rhs:
                    failures.append({"n": n, "i": i, "b": b, "lhs": lhs, "rhs": rhs})
                else:
                    if lhs != 0:
                        nonzero += 1
                        if sample is None:
                            sample = {"n": n, "i": i, "b": b, "factor": b + 1, "value": lhs}
                    if lhs == alt and i != b:
                        wrong_orientation.append({"n": n, "i": i, "b": b, "value": lhs})
    out = {
        "experiment": "von-e-273",
        "question": "is Von.mShape_mul_sum_erase non-vacuous, and does the b-index (not i) rise?",
        "identity": "sum_{a in s} w a * mShape w (s.erase a) i b = (b+1) * mShape w s i (b+1)",
        "range": {"n": [n_min, n_max], "i": [0, i_max], "b": [0, b_max]},
        "weights": "w[x] = 3 + 7x + x^2 (deterministic, distinct)",
        "checks": checks,
        "failures": failures,
        "nonzero_cases": nonzero,
        "zero_cases": checks - nonzero - len(failures),
        "cases_also_satisfying_the_wrong_orientation": wrong_orientation,
        "wrong_orientation_coincidences_nonzero": sum(1 for c in wrong_orientation if c["value"] != 0),
        "nonzero_sample": sample,
        "verdict": "PASS" if not failures else "FAIL",
        "orientation_note": (
            "A coincidence with (i+1)*mShape w s (i+1) b is only evidence about orientation if its value is nonzero; when both "
            "orientations give 0 the case is degenerate and says nothing. wrong_orientation_coincidences_nonzero is therefore the "
            "number that actually bears on the question, and the first draft of this artefact claimed the list would be empty outside "
            "i = b -- it is not, so the count is reported split rather than asserted."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k not in ("failures", "cases_also_satisfying_the_wrong_orientation")}, indent=2))
    print("wrong-orientation-coincidences:", len(wrong_orientation))
    if failures:
        print("FAILURES:", failures[:5])


if __name__ == "__main__":
    main()
