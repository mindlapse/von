#!/usr/bin/env python3
"""Is `-000609` lemma 5's formula actually true, in this library's vocabulary?

Question: `#938` is about to be *assembled*, so before spending iterations on the proof the statement must be checked. The claim is

    e_p(U) · e_q(U)  =  Σ_{s=0}^{min(p,q)} C(p+q−2s, p−s) · m_{2^s 1^{p+q−2s}}(U)

with `U` a finite set of weights, `e_r(U) = Σ_{A ⊆ U, |A|=r} ∏_{a∈A} w(a)` and

    m_{2^s 1^t}(U) = Σ_{S ⊆ U, |S|=s} (∏_{x∈S} w(x)²) · Σ_{T ⊆ U∖S, |T|=t} ∏_{y∈T} w(y)

which is `Von.mShape` at `(s, t)`. `-000609` derived the coefficient `C(p+q−2s, p−s)` by counting pairs `(A,B)` with `A∩B = S`, `A∪B = T`;
this recomputes both sides from the definitions.

**Three failure modes this would catch, all of which an assembly would not**: a wrong binomial (`C(p+q−2s, ·)` with the wrong second argument),
a wrong monomial shape (exponents other than `2^s 1^t`), and a truncated range (`s` running past `min p q`).

Weights are `w(x) = 2 + 3x` — strictly positive and distinct, so no product vanishes and no accidental symmetry hides an index error.
Deterministic, stdlib only. Artefact written beside this script.
"""
import itertools
import json
import pathlib
from math import comb


def w(x: int) -> int:
    return 2 + 3 * x


def prod_w(S) -> int:
    p = 1
    for x in S:
        p *= w(x)
    return p


def prod_sq(S) -> int:
    p = 1
    for x in S:
        p *= w(x) ** 2
    return p


def psc(k: int, items):
    if k > len(items) or k < 0:
        return []
    return [frozenset(c) for c in itertools.combinations(sorted(items), k)]


def esymm(r: int, U) -> int:
    return sum(prod_w(A) for A in psc(r, U))


def mshape(s: int, t: int, U) -> int:
    total = 0
    for S in psc(s, U):
        total += prod_sq(S) * sum(prod_w(T) for T in psc(t, U - S))
    return total


def main() -> None:
    checks = 0
    nonzero = 0
    zero = 0
    fail = 0
    failures = []
    extremal = None
    per_s_nonzero = 0
    per_s_checked = 0

    for h in range(2, 7):
        U = frozenset(range(h))
        for p in range(0, 5):
            for q in range(0, 5):
                checks += 1
                lhs = esymm(p, U) * esymm(q, U)
                rhs = sum(comb(p + q - 2 * s, p - s) * mshape(s, p + q - 2 * s, U)
                          for s in range(0, min(p, q) + 1))
                if lhs != rhs:
                    fail += 1
                    if len(failures) < 6:
                        failures.append({"h": h, "p": p, "q": q, "lhs": lhs, "rhs": rhs,
                                         "terms": [{"s": s,
                                                    "coef": comb(p + q - 2 * s, p - s),
                                                    "m": mshape(s, p + q - 2 * s, U)}
                                                   for s in range(0, min(p, q) + 1)]})
                    continue
                if lhs == 0:
                    zero += 1
                    # police the zero: `e_p = 0` iff `p > |U|`, so a zero is legitimate only at
                    # `p > h` or `q > h`. A zero elsewhere would mean the test examined nothing.
                    if p <= h and q <= h:
                        fail += 1
                        failures.append({"h": h, "p": p, "q": q, "lhs": lhs, "rhs": rhs,
                                         "unexplained_zero": True})
                else:
                    nonzero += 1
                    if extremal is None or lhs > extremal["lhs"]:
                        extremal = {"h": h, "p": p, "q": q, "lhs": lhs}
                # how much of the *sum* is non-zero? a correct global identity could still be
                # carried by a single term, which would make the multi-term structure untested.
                per_s_checked += 1
                terms = [comb(p + q - 2 * s, p - s) * mshape(s, p + q - 2 * s, U)
                         for s in range(0, min(p, q) + 1)]
                if sum(1 for t in terms if t != 0) >= 2:
                    per_s_nonzero += 1

    out = {
        "experiment": "von-e-280",
        "question": "is -000609 lemma 5's formula true in mShape/esymmSub vocabulary?",
        "claim": "e_p * e_q = sum_{s=0}^{min p q} C(p+q-2s, p-s) * m_{2^s 1^{p+q-2s}}",
        "weights": "w x = 2 + 3x",
        "range": {"h": [2, 6], "p": [0, 4], "q": [0, 4]},
        "checks": checks,
        "nonzero": nonzero,
        "zero": zero,
        "zero_rule": "e_p = 0 iff p > |U|, so both sides vanish only at p > h or q > h; a zero elsewhere is counted as a failure",
        "failures": fail,
        "failure_samples": failures,
        "multi_term_checks": per_s_nonzero,
        "multi_term_of": per_s_checked,
        "extremal_witness": extremal,
        "verdict": "PASS" if fail == 0 else "FAIL",
    }
    print(f"von-e-280  checks={checks}  nonzero={nonzero}  zero={zero}  fail={fail}")
    if extremal:
        print(f"  largest: h={extremal['h']} p={extremal['p']} q={extremal['q']} -> {extremal['lhs']}")
    print(f"  >=2 nonzero terms in the sum: {per_s_nonzero} of {per_s_checked} cases"
          "  (a one-term sum would not test the coefficients)")
    for f_ in failures:
        print(f"  FAIL {f_}")
    print(f"  verdict: {out['verdict']}")
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
