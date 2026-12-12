# VON-P-016 — Counting chains: one theorem in the Boolean lattice, a corrected transfer to arithmetic, and where the transfer fails

**Status:** manuscript. Cited declarations are audited by `Scripts/AxiomAudit.lean`; gate `PASSED` at 506 declarations.
**Records:** `VON-C-000276`, `-000277`, `-000278`, `-000279`, `-000281`, `-000282`, `-000283`, `-000284`, `-000285`.
**Experiments:** `VON-E-113` … `-119`.

## 1. The theorem in the Boolean lattice

For a finite set `s` and a natural number `m`, let `C_m(s)` be the number of weak chains `x₁ ⊆ x₂ ⊆ … ⊆ x_m ⊆ s`.

**Definition (`Von.chainCount`).** `C_0(s) = 1` and `C_{m+1}(s) = Σ_{t ⊆ s} C_m(t)`: a chain of length `m+1` in `s` is a last member `t ⊆ s`
together with a chain of length `m` in `t`.

**Theorem 1 (`Von.chainCount_eq_pow`).** `C_m(s) = (m + 1) ^ |s|`.

The bijection: each element of `s` is assigned one of `m+1` slots — below `x₁`, in the successive difference regions, above `x_m`. The proof is an
induction whose only input is Theorem 2.

**Theorem 2 (`Von.sum_pow_card_powerset`).**For any `k`, `Σ_{t ⊆ s} k ^ |t| = (k + 1) ^ |s|`.

*Proof.* Induction on `s` with `Finset.powerset_insert`; the new element doubles the old sum in the sense `k · S + S = (k+1) · S`. ∎

Two specialisations connect the family to counting facts already in the library:

    k = 1: Σ_{t ⊆ s} 1 = 2 ^ |s| = card (powerset s) -- Mathlib's Finset.card_powerset
    k = 2: Σ_{t ⊆ s} 2 ^ |t| = 3 ^ |s| -- Von.sum_two_pow_card_powerset

and correspondingly

    m = 0: C_0 = 1 m = 1: C_1 = 2 ^ |s| m = 2: C_2 = 3 ^ |s|

**Theorem 3 (`Von.card_subset_pairs`).**The number of ordered pairs `x ⊆ y` over the power set of `s` is `3 ^ |s|`.

Theorem 3 is the `m = 2` case of Theorem 1, and it is the exact count used in `VON-P-015` to measure how far the Ackermann code order is from inclusion.
So the "three-state identity" of that paper is one slice of this family — it was never about three states, but about `m + 1` regions.

## 2. The transfer to arithmetic, and its failure

The divisor lattice of `n` shares its representation with the subset lattice: a divisor corresponds to a choice of exponent for each prime. The naive reading
is that divisors form a Boolean lattice on the prime factors, which would give

    #{d₁ | d₂ | ⋯ | d_m | n} = (m + 1) ^ ω(n). (naive)

**This is false.**Measured on the complete populations available (`VON-E-115`): **2 355 mismatches in 6 000 cases**, first at `n = 4`, whose divisors
`1, 2, 4` form a **chain of length 3** rather than a two-element Boolean lattice, giving `3` chains at `m = 1` and `6` at `m = 2` — not `2` and `3`.

**The error is structural.**A divisor is a sub-multiset of exponents, and the sub-multisets of `{0, …, e}` form a **chain** of length `e + 1`. So the divisor
lattice is a **product of chains**, one per prime, and it is Boolean exactly when every exponent is `1`.

## 3. The corrected count

A chain `d₁ | … | d_m | n` is a monotone map from the `m`-chain into the divisor lattice. Monotone maps into a product factor over the components; into a
chain of length `e + 1` they are non-decreasing sequences, counted by stars-and-bars as `C(e + m, m)`. Hence

    #{d₁ | … | d_m | n} = ∏_{p^e ‖ n} C(e + m, m). (corrected)

**Verified 8 000 / 8 000**(`VON-E-116`, `n ≤ 2000`, `m ∈ {1,2,3,4}`): `n = 4 → 6`, `12 → 18`, `1024 → 66`, `1980 → 324`, `210 → 81`.

**The Boolean theorem is exactly the squarefree case**, since `C(1 + m, m) = m + 1`. Checked directly for all squarefree `n < 500`. So the criterion for
this kind of transfer is: *a subset-lattice counting theorem transfers to the divisor lattice iff it depends only on the squarefree part.*

## 4. The polynomial structure, and its two classical slices

Because `C(e+m, m) = m^e / e! + O(m^{e-1})`, the count is a polynomial in `m`:

**Measured (`VON-E-117`, exact rational interpolation, 8 factorisations).**

    degree = Ω(n) (prime factors WITH multiplicity)
    leading coefficient= 1 / ∏_i e_i !
    m = 0 → 1
    m = 1 → ∏ (e_i + 1) = d(n) (the divisor function)

So the family interpolates between the divisor function (`m = 1`) and the Boolean-lattice count (squarefree `n`), and the squarefree criterion of §3 has a
quantitative form: **the transfer loses exactly the factor `∏ e_i!` at the top term**, which is `1` precisely when `n` is squarefree.

## 5. The extremal question

For fixed `m`, which `n ≤ X` maximises the count? Measured at two bounds (`VON-E-118`, `-000119`):

    X = 10^6: m = 1 720720 (d = 240) 6 primes, Ω = 10
                m = 2, 3 997920 5 primes, Ω = 12
                m = 4, 5, 6 907200 4 primes, Ω = 13

    X = 10^7: m = 1, 2 8648640 6 primes, Ω = 13
                m = 3, 4 9979200 5 primes, Ω = 14

**Two findings.**(i) The record-divisor number `720720` is **not** the extremiser for `m = 2` — `997920` beats it — so a "chain-count record" sequence is a
different object from the highly composite numbers. (ii) As `m` grows the extremiser **concentrates**: the number of distinct primes weakly decreases and
`Ω` weakly increases, at both bounds, which is what the proved asymptotic `C(e+m,m) ~ e^m/m!` predicts. The *location* of the transition is `X`-dependent;
the *direction* is not.

## 6. Proved, measured, open

| statement | status |
| --- | --- |
| `Σ_{t ⊆ s} k^{|t|} = (k+1)^{|s|}` | proved (`Von.sum_pow_card_powerset`) |
| `C_m(s) = (m+1)^{|s|}` | proved (`Von.chainCount_eq_pow`) |
| `#{x ⊆ y} = 3^{|s|}` | proved (`Von.card_subset_pairs`) |
| divisor chains `= ∏ C(e+m,m)` | **measured**, 8 000/8 000 |
| degree `Ω(n)`, leading `1/∏e!` | **measured**, exact interpolation |
| extremiser ≠ record-divisor number | **measured**, named witness |
| extremiser concentrates in `m` | **measured**, two bounds, mechanism proved |

**Open.**Three things, in increasing difficulty: formalise §3–§4 in Lean (standard but substantial: `Nat.factorization`, product factoring, stars-and-bars);
prove the extremal monotonicity of §5 (a highly-composite-style argument); and find whether the transition points of §5 have a closed form in `X`.

## 7. Method notes

Three defects were caught during this work, and each was caught by a *different* instrument:

1. **The naive transfer (§2) was refuted by measurement**, 2 355 counterexamples, not by proof — and the *smallest* witness (`n = 4`) was enough to identify
   the structural error.
2. **The degree computation (§4) was corrupted by one wrong input value.**The first run returned `d(n)` at `m = 0` instead of the correct `1`, and every
   interpolated polynomial came out of degree 23 regardless of `n`. The bug was caught by an invariant that could not be faked — the degree must track
   `Ω(n)` — that is, by a **relationship between outputs** rather than any single output.
3. **A claimed new theorem turned out to be in the library already**(`VON-C-000275`): `x ⊆ y → A(x) ≤ A(y)` was `Von.enc_mono`, and the "reframing" was
   `Von.enc_lt_enc_of_ssubset` and `Von.enc_mono_not_reflect`. The module was deleted. The rule that emerged — grep the head and tail of the intended name
   before writing — produced the name search behind Theorem 2.

## References

Internal by design. The chain-count identity is elementary enough that an antecedent in the combinatorics literature is likely; **no novelty is claimed for
§1**, only for the corrected transfer of §3–§4 and the measurements of §5 within this programme's infrastructure.
