#!/usr/bin/env python3
"""VON-E-009: the width formula |tc x| = |x| + 1, and where it fails.

For every hereditarily finite set of rank < 5:
  * compute width |tc x| and |x|,
  * check whether width == |x| + 1,
  * decide transitivity (a set is transitive iff every member's members are members).
Report: agreement on transitive sets, and the smallest non-transitive counterexamples.
"""
import json

def dec(n):
    out, i = [], 0
    while n:
        if n & 1:
            out.append(i)
        n >>= 1
        i += 1
    return out

def enc(elems):
    return sum(1 << e for e in elems)

def rank(n):
    return 0 if n == 0 else 1 + max(rank(e) for e in dec(n))

def reach(x):
    seen, stack = {x}, [x]
    while stack:
        for e in dec(stack.pop()):
            if e not in seen:
                seen.add(e)
                stack.append(e)
    return seen

def is_transitive(n):
    ms = dec(n)
    inner = {z for m in ms for z in dec(m)}
    return inner <= set(ms)

def main():
    rows = []
    for n in range(200000):
        if rank(n) >= 5:
            continue
        w, c, t = len(reach(n)), len(dec(n)), is_transitive(n)
        rows.append((n, w, c, t, w == c + 1))
    trans = [r for r in rows if r[3]]
    nontrans = [r for r in rows if not r[3]]
    bad_trans = [r for r in trans if not r[4]]
    print(json.dumps({
        "sets": len(rows),
        "transitive": len(trans),
        "formula_holds_on_every_transitive": len(bad_trans) == 0,
        "violations": bad_trans[:5],
        "nontransitive_with_formula": sum(1 for r in nontrans if r[4]),
        "smallest_nontransitive_failure": min((r for r in nontrans if not r[4]), default=None),
    }, indent=1))
    return rows, trans, nontrans

if __name__ == "__main__":
    rows, trans, nontrans = main()
    with open("Research/Experiments/von-e-009.json", "w") as f:
        json.dump({"sets": len(rows), "transitive": len(trans),
                   "nontransitive": len(nontrans),
                   "transitive_violations": [r for r in trans if not r[4]][:5],
                   "nontransitive_holding": [r for r in nontrans if r[4]][:5]}, f, indent=1)
