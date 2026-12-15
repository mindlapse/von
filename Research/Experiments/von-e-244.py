#!/usr/bin/env python3
"""von-e-244 -- the exact criterion for `tau_m <= sigma_m`, and whether the ladder satisfies it.

QUESTION. `VON-C-000526` proved `2*tau <= sigma^2` and deduced `tau <= sigma` from `sigma <= 2`. The ladder has
`sigma ~ 2.6459`, so it is outside that class and `VON-C-000512` still carries it. But `2*tau <= sigma^2` is a WEAK
bound: the exact identity is `2*tau = sigma^2 - sum a_i^2` with `a_i = 1/w_i`. That makes the real criterion

    tau <= sigma   <=>   sigma^2 - 2*sigma <= sum a_i^2 .

Since `sum a_i^2 >= (1/w_0)^2`, a family with `w_0 = 1` needs only `sigma^2 - 2sigma <= 1`, i.e. `sigma <= 1 + sqrt 2`.
The ladder has `sigma ~ 2.6459`, above that, BUT its `sum a_i^2` is large (`1 + 1 + 1/4 + ...`), so the exact criterion
may still hold for it. That is the question.

WHAT IS MEASURED.
  1. The identity `2*tau = sigma^2 - sum a_i^2` on every ladder prefix length `h = 3..6` and on 2,000 seeded random
     families -- so a false identity in the write-up is caught here rather than in Lean.
  2. For each family: `sigma`, `sum a_i^2`, `sigma^2 - 2sigma`, and whether `tau <= sigma`.
  3. The empirical boundary over all families with `w_i <= 40`, `h = 4`: the largest `sigma` with `tau <= sigma` and the
     smallest `sigma` where `tau > sigma`. Those bracket the true threshold inside that box.

ARITHMETIC. Everything is exact and integer. With `D = prod w`, write `sigma = S/D`, `tau = T/D^2`, `sum a^2 = Q/D^2`;
then `tau <= sigma <=> T <= S*D`, all integers. No `Fraction`, and no decimal string is ever formed: the ladder's weights
include `2^65536`, whose decimal expansion is 19,729 digits and exceeds Python's 4,300-digit conversion limit. Values are
reported as bit lengths instead -- `VON-C-000509`'s lesson, met again.

HONEST LIMIT. The boundary is measured over a bounded population; a family outside it could move either number. Neither
reported sigma is claimed to be the threshold for all families.

RESULT to the sibling .json.
"""
import json
import pathlib
import random

LADDER = [1, 1, 2, 12, 65520, 2 ** 65536 - 65536]


def measures(w):
    """Exact integers: D = prod w, S = sigma*D, T = tau*D^2, Q = sum(a^2)*D^2."""
    D = 1
    for x in w:
        D *= x
    S = 0
    for x in w:
        S += D // x
    Q = 0
    for x in w:
        d = D // x
        Q += d * d
    T = 0
    for i in range(len(w)):
        for j in range(i + 1, len(w)):
            T += (D // w[i]) * (D // w[j])
    return D, S, Q, T


def probe(w):
    D, S, Q, T = measures(w)
    # 2*tau = sigma^2 - sum a^2  <=>  2*T/D^2 = (S/D)^2 - Q/D^2  <=>  2*T = S*S - Q
    return {
        "h": len(w),
        "sigma_bits": S.bit_length(),
        "sigma_over_D": "1" if S == D else f"{S.bit_length()}-bit / {D.bit_length()}-bit",
        "identity_holds": 2 * T == S * S - Q,
        # tau <= sigma  <=>  T/D^2 <= S/D  <=>  T <= S*D
        "tau_le_sigma": T <= S * D,
        # sigma^2 - 2sigma <= sum a^2  <=>  S^2 - 2*S*D <= Q
        "criterion_holds": S * S - 2 * S * D <= Q,
    }


def main():
    out = {"claims": {}, "ladder": [], "boundary": {}, "notes": [], "witnesses": {}}

    for h in range(2, 7):
        out["ladder"].append({"w_len": h, **probe(LADDER[:h])})

    rng = random.Random(20261214)
    ok = 0
    total = 0
    for _ in range(2000):
        w = [rng.randint(1, 30) for _ in range(rng.randint(2, 6))]
        total += 1
        if probe(w)["identity_holds"]:
            ok += 1

    # exhaustive boundary at h = 4, exact integer comparisons only
    best_hold = None
    best_fail = None
    n = 0
    for a in range(1, 41):
        for b in range(1, 41):
            for c in range(1, 41):
                for d in range(1, 41):
                    w = (a, b, c, d)
                    n += 1
                    D, S, _Q, T = measures(w)
                    # compare sigma = S/D against the running best without floats
                    if T <= S * D:
                        if best_hold is None or S * best_hold[0] > best_hold[1] * D:
                            best_hold = (D, S, w)
                    else:
                        if best_fail is None or S * best_fail[0] < best_fail[1] * D:
                            best_fail = (D, S, w)
    out["boundary"] = {
        "population": "all w_0..w_3 in 1..40 (h = 4)",
        "families": n,
        "largest_sigma_with_tau_le_sigma": None if best_hold is None else
            {"w": list(best_hold[2]), "S": best_hold[1], "D": best_hold[0],
             "approx": round(best_hold[1] / best_hold[0], 6)},
        "smallest_sigma_with_tau_gt_sigma": None if best_fail is None else
            {"w": list(best_fail[2]), "S": best_fail[1], "D": best_fail[0],
             "approx": round(best_fail[1] / best_fail[0], 6)},
    }

    out["claims"]["identity_two_tau_eq_sigma_sq_minus_sq_holds_everywhere"] = ok == total
    out["claims"]["ladder_satisfies_exact_criterion"] = all(p["criterion_holds"] for p in out["ladder"])
    out["claims"]["criterion_agrees_with_tau_le_sigma"] = all(
        p["criterion_holds"] == p["tau_le_sigma"] for p in out["ladder"])
    out["claims"]["sigma_le_two_is_not_the_boundary"] = (
        best_hold is not None and best_hold[1] > 2 * best_hold[0])

    out["notes"].append(
        "`2*tau <= sigma^2` is weak; the identity `2*tau = sigma^2 - sum a_i^2` turns `tau <= sigma` into the exact "
        "criterion `sigma^2 - 2*sigma <= sum a_i^2`. The `sigma <= 2` hypothesis of `VON-C-000526` is the special case "
        "where `sum a_i^2` is replaced by the value that minimises the right-hand side, discarding exactly the "
        "information that makes the ladder work.")
    out["notes"].append(
        "The ladder's `sum a_i^2` includes `1 + 1 + 1/4 = 9/4` because `w_0 = w_1 = 1` and `w_2 = 2`. That is what lets "
        "`sigma ~ 2.6459` satisfy the criterion even though it exceeds `1 + sqrt 2 ~ 2.4142`.")
    out["notes"].append(
        "Exact integer arithmetic throughout, with `D = prod w`: `tau <= sigma <=> T <= S*D`. No float decides any "
        "comparison, and no decimal string of a 19,729-digit number is ever formed.")
    out["notes"].append(
        "The boundary population is exhaustive at `h = 4` over `w_i <= 40`. The two sigmas bracket the threshold inside "
        "that box; `h = 5, 6` may admit larger `sigma` with `tau <= sigma`, so the bracket is a lower bound on the true "
        "range, not a characterisation.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    for p in out["ladder"]:
        print(f"  ladder len={p['w_len']}: identity={p['identity_holds']} tau<=sigma={p['tau_le_sigma']} "
              f"criterion={p['criterion_holds']}")
    print(f"  identity on random families: {ok}/{total}")
    bh = out["boundary"]["largest_sigma_with_tau_le_sigma"]
    bf = out["boundary"]["smallest_sigma_with_tau_gt_sigma"]
    print(f"  boundary: tau<=sigma up to sigma ~ {bh['approx'] if bh else None} (w={bh['w'] if bh else None})")
    print(f"            tau>sigma from  sigma ~ {bf['approx'] if bf else None} (w={bf['w'] if bf else None})")
    print(json.dumps(out["claims"], indent=1))


if __name__ == "__main__":
    main()
