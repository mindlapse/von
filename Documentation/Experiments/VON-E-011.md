# VON-E-011 — does transitivity bound rank by size?

**Script:** `Research/Experiments/von-e-011.py` (deterministic, exhaustive over rank < 6)
**Output:** `Research/Experiments/von-e-011.json`
**Conjecture tested:** `VON-C-000053` — `x` transitive ⇒ `rank x ≤ |x|`

## Result

| size | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| max rank of a transitive set | 0 | 1 | 2 | 3 | 4 | 5 |

Zero violations of `rank ≤ size`; the maximum equals the size at every level, and is attained by `V_n`.

So the conjecture is consistent, sharp, and — if proved — exactly what makes `VON-E-010`'s counts provable rather
than provisional.

## Caveat

The same rank window that motivates the conjecture limits its evidence: sets of rank 6 are outside the enumeration,
and those are precisely the ones that could violate `rank ≤ size` at size 6. The evidence is therefore strong for
sizes `≤ 5` and self-referentially weak at size 6 — which is why the record is OPEN rather than supported.
