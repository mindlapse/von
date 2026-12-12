# VON-E-015 — what the spectrum of the membership matrix knows

**Script:** `Research/Experiments/von-e-015.py` (deterministic, exhaustive over codes below the window)
**Output:** `Research/Experiments/von-e-015.json`
**Answers:** (`VON-C-000061`)

## Question

`charpoly = X ^ |tc x|` and `minpoly = X ^ (rank x + 1)` are both exact, so the pair of spectra *is* the pair
`(width, rank)`. What does that pair fail to determine? In particular, does it determine the cardinality?

## Result

| measure | value |
| --- | --- |
| sets examined | 200 000 |
| distinct `(rank, width)` pairs | 31 |
| pairs with more than one cardinality | 29 |
| smallest witness | code `3`: pair `(2,3)`, sizes `{2,3}` |
| worst witness | pair `(5,8)`: sizes `{2,3,4,5,6,7}` |

**The spectrum does not determine the cardinality**, so it cannot decide transitivity either — transitivity is
`width = card + 1` (`VON-C-000051`), and `card` is precisely what is lost.

## Honest scope

The enumeration window is "all codes below 200 000", not a rank level: the full rank-5 level contains codes of
astronomical size (`VON-C-000052`), so any code scan is a window. The finding is a statement about that window, and
the pattern (31 spectra, 29 ambiguous) is stable across it.

## Method note

This is an experiment that refutes a hope rather than a conjecture: the hope was that the spectral pair would
carry more than the two numbers defining it. It cannot, and the count shows how much is lost. The useful lesson is
that **an invariant defined by two scalars can only distinguish sets by those two scalars** — an obvious point,
worth measuring once so that no future iteration over-invests in the spectrum.
