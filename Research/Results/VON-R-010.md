# VON-R-010 — extremal transitive sets: structure verified, explanation refuted

**Iteration 54. Tasks: partly (`F6a`), `VON-C-000057` revised.**

## What was investigated

The formula `#{x : transitive, rank x = |x| = n} = 2^C(n−1,2)` from `VON-C-000057`, and the graph bijection
proposed to explain it.

## What was verified

**Exactly one element per rank.** Every extremal set of size `n` has one element of each rank `0, …, n−1` —
checked for all extremal sets up to `n = 6`. A proof sketch is recorded: transitive sets have *initial segments* of
ranks (if `k < rank x` some member has rank exactly `k`, by descending membership), so `n` ranks must occupy `n`
members.

## What was refuted

**My own proposed bijection.** I claimed last iteration that the extremal sets are indexed by graphs on `n−1`
vertices via comparability among the rank-`1 … n−1` elements. Computation gives only `1, 1, 1, 2, 8, 64` distinct
comparability patterns for `n = 1 … 6`, against `1, 1, 2, 8, 64, 1024` sets — the invariant realises
`2^C(n−2,2)` classes, one factor short. The count survives; its explanation does not.

## Literature

Tomescu, *Sets as Graphs* (Udine, 2011) retrieved. Its Chapter 2 is *Combinatorial Enumeration of Sets*, §2.1
*Counting sets as extensional acyclic digraphs*, §2.1.1 *Counting labeled extensional acyclic digraphs* — the exact
subject. The extract reached only front matter and chapter headings, so the rank-refined formula is **neither
confirmed nor excluded**. Status recorded as an open literature check, not as a novelty claim.

## The pattern, again

Fourth hypothesis of the last six to die by computation before a proof was attempted. This one was mine, proposed
in writing one iteration earlier as "the natural guess for the bijection", and killed by a ten-line script. The
programme's ratio of refuted-to-proved on *explanations* is now worse than on statements — which is the correct
state of affairs for a field where the statements are easy to test and the reasons are not.

## Next

1. **Prove the initial segment lemma** (`exists_mem_rank_eq`) and hence one-element-per-rank — the structural half
   becomes a theorem, and it is the only part with a proof sketch that has survived contact.
2. Obtain Tomescu §2.1 in readable form before spending a proof on `2^C(n−1,2)`.
