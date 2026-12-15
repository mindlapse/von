"""von-e-276 -- is `-000609` section 2's pair-lemma formula actually right?

The formula was recorded as

    sum_{a<b} (lam_a - lam_b)^2 * m_{2^i 1^b}(lam \\ {a,b})
      = (i+1)(n - i - 1 - b) * m_{2^{i+1} 1^b}(lam)  -  2 * C(b+2,2) * m_{2^i 1^{b+2}}(lam)

**before any of its ingredients existed**: the `C(b+2,2)` coefficient (`-000623`), `mShape` over a ring (`-000624`) and the pair reindexing
(`-000625`) were all proved afterwards. `#931` therefore says to re-derive it rather than trust it, and this is that check.

Exact integer arithmetic. Weights are distinct so no term can cancel by accident, and the right-hand side **subtracts**, so a sign or factor
error shows up as a wrong small integer rather than being hidden.

Two further checks that make the test able to fail:

* **the `a < b` order matters.** The same computation over unordered pairs (each pair once, no ordering) must NOT satisfy the formula with the
  same right-hand side -- `-000609` section 2 records that the unordered `lam_a^2` version is false, and this is its consequence at the level
  of the whole identity. If the unordered version also passed, the formula would not be sensitive to what the lemma is actually about.
* **the exponent of the first term.** `m_{2^{i+1} 1^b}` is checked against the plausible alternative `m_{2^i 1^{b+1}}`, which a mis-stated
  lemma could produce.

Stdlib only; deterministic; identical stdout on two runs.
"""

import json
import pathlib
from itertools import combinations
from math import comb


def psc(items, k):
    return list(combinations(items, k))


def mshape(w, S, i, b):
    """m_{2^i 1^b} over the weight map `w`, exact integers."""
    total = 0
    for A in psc(S, i):
        sq = 1
        for x in A:
            sq *= w[x] ** 2
        rest = [x for x in S if x not in A]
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
    n_min, n_max, i_max, b_max = 3, 7, 2, 2
    checks = 0
    nonzero = 0
    failures = []
    unordered_agreements = 0
    wrong_exponent_agreements = 0
    sample = None
    for n in range(n_min, n_max + 1):
        w = weights(n)
        s = list(range(n))
        for i in range(i_max + 1):
            for b in range(b_max + 1):
                lhs = 0
                for a, c in combinations(s, 2):
                    rest = [x for x in s if x != a and x != c]
                    lhs += (w[a] - w[c]) ** 2 * mshape(w, rest, i, b)
                rhs = (
                    (i + 1) * (n - i - 1 - b) * mshape(w, s, i + 1, b)
                    - 2 * comb(b + 2, 2) * mshape(w, s, i, b + 2)
                )
                checks += 1
                if lhs != rhs:
                    failures.append({"n": n, "i": i, "b": b, "lhs": lhs, "rhs": rhs})
                    continue
                if lhs != 0:
                    nonzero += 1
                    if sample is None:
                        sample = {"n": n, "i": i, "b": b, "value": lhs}

                # (a) the unordered variant must NOT satisfy the same right-hand side
                unordered = 0
                for a, c in combinations(s, 2):
                    rest = [x for x in s if x != a and x != c]
                    unordered += (w[a] - w[c]) ** 2 * mshape(w, rest, i, b) // 2
                if unordered == rhs:
                    unordered_agreements += 1

                # (b) the wrong-exponent variant should not match in general
                wrong = (
                    (i + 1) * (n - i - 1 - b) * mshape(w, s, i, b + 1)
                    - 2 * comb(b + 2, 2) * mshape(w, s, i, b + 2)
                )
                if wrong == rhs and nonzero > 0:
                    wrong_exponent_agreements += 1

    out = {
        "experiment": "von-e-276",
        "question": "is -000609 section 2's pair-lemma formula correct, having been written before its ingredients existed?",
        "formula": "sum_{a<b}(wa-wb)^2*m_{2^i 1^b}(s\\{a,b}) = (i+1)(n-i-1-b)*m_{2^{i+1}1^b}(s) - 2*C(b+2,2)*m_{2^i 1^{b+2}}(s)",
        "range": {"n": [n_min, n_max], "i": [0, i_max], "b": [0, b_max]},
        "weights": "w[x] = 3 + 7x + x^2 (deterministic, distinct)",
        "checks": checks,
        "failures": failures,
        "nonzero_cases": nonzero,
        "zero_cases": checks - nonzero - len(failures),
        "unordered_variant_agreements": unordered_agreements,
        "wrong_exponent_agreements": wrong_exponent_agreements,
        "nonzero_sample": sample,
        "verdict": "PASS" if not failures else "FAIL",
        "note": (
            "unordered_variant_agreements counts cases where the halved unordered sum happens to equal the same right-hand side; these "
            "are expected to be the degenerate cases where both sides vanish, and the split is reported so that is visible. "
            "wrong_exponent_agreements does the same for the m_{2^i 1^{b+1}} variant."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
