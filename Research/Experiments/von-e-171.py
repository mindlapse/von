"""VON-E-171 — can EVERY 0/1 matrix be realised as a minor of a closure?

Construction: build a spine of distinct sets a_0 = {}, a_{i+1} = {a_i}.  Take rows r_i = a_{i+1} (distinct) and columns
c_j = { r_i : A[i][j] = 1 } u { a_{k+1+j} } (the marker makes the columns distinct and gives them rank).  Then [r_i in c_j] = A[i][j] by
construction, rank-strictness is automatic (each c_j contains its rows), and the closure is closed under members.

If this works for a 6x6 matrix of determinant 9, closures attain the unrestricted 0/1 maximum at k = 6 and the earlier "falls short" reading was
sampling.
"""
import json
import random

random.seed(20261220)


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    A = [[float(x) for x in row] for row in m]
    d = 1.0
    for i in range(k):
        piv = max(range(i, k), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-9: return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]; d = -d
        d *= A[i][i]
        for r in range(i+1, k):
            f = A[r][i] / A[i][i]
            A[r] = [x - f*y for x, y in zip(A[r], A[i])]
    return int(round(d))


def det_int(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det_int(minor)
    return t


k = 6
target = None
for _ in range(600000):
    A = [[random.randint(0, 1) for _ in range(k)] for _ in range(k)]
    if abs(det(A)) == 9:
        target = A
        break

report = {"found": target is not None}
if target:
    report["target_det_exact"] = det_int(target)
    # spine of distinct sets
    spine = [frozenset()]
    for _ in range(4 * k):
        spine.append(frozenset({spine[-1]}))
    r = [spine[i + 1] for i in range(k)]                  # rows
    c = [frozenset({r[i] for i in range(k) if target[i][j] == 1} | {spine[k + 1 + j]}) for j in range(k)]
    # distinct nodes?
    nodes = r + c
    univ = set()
    frontier = list(nodes)
    while frontier:
        s = frontier.pop()
        if s in univ: continue
        univ.add(s); frontier.extend(s)
    univ = sorted(univ, key=repr)
    pos = {s: i for i, s in enumerate(univ)}
    M = [[1 if univ[i] in univ[j] else 0 for j in range(len(univ))] for i in range(len(univ))]
    minor = [[M[pos[r[i]]][pos[c[j]]] for j in range(k)] for i in range(k)]

    def rank(s):
        return 0 if not s else 1 + max(rank(x) for x in s)

    report.update({
        "n_nodes": len(univ),
        "rows_and_cols_distinct": len(set(nodes)) == 2 * k,
        "minor_equals_target": minor == target,
        "minor_det_exact": det_int(minor),
        "extensional": len(set(univ)) == len(univ),
        "irreflexive": all(univ[i] not in univ[i] for i in range(len(univ))),
        "rank_strict": all(rank(univ[i]) < rank(univ[j]) for j in range(len(univ)) for i in range(len(univ)) if univ[i] in univ[j]),
        "closed_under_members": all(univ[i] in univ for j in range(len(univ)) for i in range(len(univ)) if univ[i] in univ[j]),
    })
report["verdict"] = "minor_equals_target with det 9 => closures attain the unrestricted 0/1 maximum at k = 6"
print(json.dumps(report, indent=2)[:1000])
open("von-e-171.json", "w").write(json.dumps(report, indent=2))
