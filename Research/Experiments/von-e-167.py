"""VON-E-167 — what are the witness minors as matrices, and is there a general band pattern?

Reconstructs the k x k minors from the recorded witnesses (k = 3 at n = 5, k = 4 at n = 6, k = 6 at n = 8) and prints them, then tests the natural
guess: a k x k 0/1 matrix with 1s on the diagonal, on the "shift-by-one" and with one extra column pattern, has determinant k - 1.
"""
import json


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


# rebuild minors from the recorded witnesses (member sets over rank-ordered nodes)
witnesses = {
    5: ([[], [0], [0, 1], [1, 2], [0, 2]], [0, 1, 2], [2, 3, 4]),
    6: ([[], [0], [0, 1], [0, 2], [0, 3], [1, 2, 3]], [0, 1, 2, 3], [2, 3, 4, 5]),
    8: ([[], [0], [0, 1], [0, 1, 2], [0, 2, 3], [1, 3, 4], [0, 2, 4, 5], [1, 2, 3, 5, 6]],
        [0, 1, 2, 3, 4, 5], [2, 3, 4, 5, 6, 7]),
}

report = {}
for n, (ms, rows, cols) in witnesses.items():
    M = [[1 if r in ms[c] else 0 for c in cols] for r in rows]
    report[n] = {"k": len(rows), "minor": M, "det": det(M)}

# candidate general pattern: 1s where col index c equals row index r or r+1 (a band), plus the far corner
def band(k):
    M = [[0]*k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            if j == i or j == i + 1:
                M[i][j] = 1
    return M

tests = {f"band_{k}": {"minor": band(k), "det": det(band(k))} for k in range(2, 8)}

out = {"experiment": "VON-E-167", "witness_minors": report, "band_candidate": tests,
       "verdict": "compare the witness minors with the band candidate to see whether one pattern explains all"}
print(json.dumps(out, indent=2)[:1600])
open("von-e-167.json", "w").write(json.dumps(out, indent=2))
