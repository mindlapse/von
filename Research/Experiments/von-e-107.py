#!/usr/bin/env python3
"""VON-E-107 -- is either single half of row intersection enough? Explicit two-row search.

X = {0,1}, rows [lo0,hi0] and [lo1,hi1]. Check hypotheses and whether S = {x + s} is an interval.
Hypothesis (A): lo x <= hi (x+1);  (B): lo (x+1) <= hi x. Find witnesses where exactly one half holds but S is not an interval.
"""
import json
out = {"A_only_counterexamples": [], "B_only_counterexamples": [], "both_holds_all_intervals": True}
for lo0 in range(6):
    for hi0 in range(lo0, 6):
        for lo1 in range(6):
            for hi1 in range(lo1, 6):
                A = lo0 <= hi1          # lo x <= hi (x+1) for x = 0
                B = lo1 <= hi0          # lo (x+1) <= hi x
                S = set(range(0 + lo0, 0 + hi0 + 1)) | set(range(1 + lo1, 1 + hi1 + 1))
                is_int = S == set(range(min(S), max(S) + 1))
                if A and not B and not is_int and len(out["A_only_counterexamples"]) < 3:
                    out["A_only_counterexamples"].append({"rows": [[lo0, hi0], [lo1, hi1]], "S": sorted(S)})
                if B and not A and not is_int and len(out["B_only_counterexamples"]) < 3:
                    out["B_only_counterexamples"].append({"rows": [[lo0, hi0], [lo1, hi1]], "S": sorted(S)})
                if A and B and not is_int:
                    out["both_holds_all_intervals"] = False
print(json.dumps(out, indent=1)[:1200])
with open("Research/Experiments/von-e-107.json", "w") as f: json.dump(out, f, indent=1)
