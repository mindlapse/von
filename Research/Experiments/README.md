# Experiments

Executable, reproducible investigations. Rules:

* Every experiment has an id (`VON-E-nnn`), a code path, a reproduction command, and a log under
  `Documentation/Experiments/`.
* Determinism: no unseeded randomness. If randomness is used, the seed is recorded and the
  experiment is marked as sampling, not exhaustive.
* Trust base is stated. `decide` is kernel-checked; `native_decide` uses the compiled evaluator and
  is sound modulo the compiler; `#eval` prints but proves nothing.
* Bounded results are labelled as bounded. "Verified for `n < 2^16`" is not "proved".

Current:

| id | question | code | status |
| --- | --- | --- | --- |
| `VON-E-001` | does the `testBit` decoding agree with Mathlib's `bitIndices`, and are the decodings of `n < 2^8` exactly the subsets of `{0..7}`? | `Ackermann.lean`, `EnumerateMain.lean` | verified, log written |
