"""VON-E-201: is the chain-profile fibre exactly the recursion's family, and is its edge count binomial?

Claim (VON-C-000370): `|chainLevel n| = 2 ^ C(n,2)`, where
  chainLevel(0) = {0};  chainLevel(n+1) = { code(insert v S) : v in chainLevel(n), S subset of closure(v) \\ {v} }.
Two things the Lean theorem deliberately does NOT assert, tested here:
 (1) EQUALITY WITH THE FIBRE.  The fibre over a level profile is the set of trees whose closure holds one node at each
     level 0..n.  The theorem counts the recursion's family; that the family *is* the fibre needs an argument the
     library does not yet have, so it is checked exhaustively on every tree of height <= 4 (all 65,536 codes below 2^16
     -- the complete population, not a sample).
 (2) THE DISTRIBUTION.  VON-C-000329 measured the fibre's edge-count generating function as (1+q)^C(n,2); on the proved
     family this is a statement about |{t in chainLevel n : E t = n + k}| = C(C(n,2), k), checked for n <= 5.
E(t) = sum over the closure of the number of children, i.e. the membership-edge count of the tree.
"""
import collections
import itertools
import json
import math
import pathlib


def kids(t):
    return [i for i in range(t.bit_length()) if (t >> i) & 1]


def closure(t):
    seen, stack = {t}, [t]
    while stack:
        u = stack.pop()
        for c in kids(u):
            if c not in seen:
                seen.add(c)
                stack.append(c)
    return seen


def code(s):
    return sum(1 << i for i in s)


def height(t):
    """H t: 0 at a leaf, else 1 + max over kids (computed from the closure, bottom-up)."""
    h = {}
    for u in sorted(closure(t)):  # children have smaller codes, so this is a valid order
        ks = kids(u)
        h[u] = 0 if not ks else 1 + max(h[c] for c in ks)
    return h[t]


def profile(t):
    """Counts of nodes at each level, as a tuple indexed by level."""
    hs = collections.Counter(height(u) for u in closure(t))
    return tuple(hs[k] for k in range(max(hs) + 1))


def edge_count(t):
    return sum(len(kids(u)) for u in closure(t))


def chain_levels(n_max):
    """The recursion of VON-C-000370, levels 0..n_max."""
    levels = [frozenset({0})]
    for _ in range(n_max):
        prev = levels[-1]
        nxt = set()
        for v in prev:
            opts = sorted(closure(v) - {v})
            for r in range(len(opts) + 1):
                for S in itertools.combinations(opts, r):
                    nxt.add(code(set(S) | {v}))
        levels.append(frozenset(nxt))
    return levels


# Codes are Ackermann codes, so level n's codes are towers: level 5 already uses bit positions up to 2059, and level 6
# would need a bit position of 2^2059.  Five is therefore the computational horizon, and it is enough: all 1,024 members
# of level 5 are checked for membership in the fibre, and both directions are checked exhaustively below height 5.
N_MAX = 5
levels = chain_levels(N_MAX)

# ---- (0) the cardinality law -------------------------------------------------
card_rows, card_bad = [], []
for n, fam in enumerate(levels):
    pred = 2 ** math.comb(n, 2)
    card_rows.append({"n": n, "family": len(fam), "predicted": pred})
    if len(fam) != pred:
        card_bad.append(n)

# ---- (1) the family is the fibre, exhaustively on height <= 4 ----------------
# Every code below 2^16 is a subset of the 16 trees of height <= 3, hence has height <= 4: the population is complete.
POP = 1 << 16
fibre_rows = []
fibre_bad = 0
fibre_examples = []
for t in range(POP):
    h = height(t)
    fibre = profile(t) == (1,) * (h + 1)
    member = t in levels[h]
    if fibre != member:
        fibre_bad += 1
        if len(fibre_examples) < 5:
            fibre_examples.append({"t": t, "height": h, "profile": list(profile(t)), "in_family": member})
# The family -> fibre direction is checkable at every level we can build; the converse only where the population is
# complete, i.e. below 2^16 (all trees of height <= 4).
family_not_fibre = []
for n, fam in enumerate(levels):
    for t in fam:
        if profile(t) != (1,) * (n + 1):
            family_not_fibre.append({"n": n, "t_bits": t.bit_length()})
for n, fam in enumerate(levels):
    if n <= 4:
        fibre_rows.append({"n": n, "family": len(fam), "family_below_2^16": len([t for t in fam if t < POP])})

# ---- (2) the edge-count distribution ----------------------------------------
dist_rows, dist_bad = [], []
for n, fam in enumerate(levels):
    if n > N_MAX:
        continue
    hist = collections.Counter(edge_count(t) - n for t in fam)
    binomial = {k: math.comb(math.comb(n, 2), k) for k in range(math.comb(n, 2) + 1)}
    ok = dict(hist) == binomial
    if not ok:
        dist_bad.append(n)
    dist_rows.append({"n": n, "histogram": dict(sorted(hist.items())), "binomial": ok,
                      "support_size": len(hist)})

# ---- (3) the two extremes are the two numerals ------------------------------
# At each level the family should contain exactly the von Neumann numeral (every level complete) and the Zermelo one.
numeral_codes = {}
c = 0
for n in range(N_MAX + 1):
    numeral_codes[n] = {"zermelo": c}
    c = code({c})
spine = []
s = 0
for n in range(N_MAX + 1):
    spine.append(s)
    s = code({s})
von_neumann = [0]
for _ in range(N_MAX):
    von_neumann.append(code(set(von_neumann)))  # vNum(n+1) = {vNum 0, ..., vNum n}
assert von_neumann[:4] == [0, 1, 3, 11], von_neumann[:4]  # the library's measured codes
extremes = [{"n": n, "zermelo_in_family": spine[n] in levels[n], "von_neumann_in_family": von_neumann[n] in levels[n],
             "E_zermelo": edge_count(spine[n]), "E_von_neumann": edge_count(von_neumann[n])}
            for n in range(N_MAX + 1)]

# ---- (4) the code-layer numerals: the proved extremes -----------------------
# VON-C-000373 proves the maximiser is `numCode n`, built in the code layer by numCode(n+1) = code({numCode n} u kids (numCode n)).
# This block checks that the proved object is the measured one: value, membership in the fibre, and edge count n(n+1)/2.
num_code = [0]
for _ in range(N_MAX):
    _prev = num_code[-1]
    num_code.append(code(set(kids(_prev)) | {_prev}))
numeral_rows = []
for i in range(N_MAX + 1):
    numeral_rows.append({
        "n": i,
        "numCode": num_code[i],
        "matches_von_neumann": num_code[i] == von_neumann[i],
        "in_family": num_code[i] in levels[i],
        "edgeSum": edge_count(num_code[i]),
        "target_n_n_plus_1_over_2": i * (i + 1) // 2,
    })
numeral_ok = all(r["matches_von_neumann"] and r["in_family"]
                 and r["edgeSum"] == r["target_n_n_plus_1_over_2"] for r in numeral_rows)

result = {
    "question": "does the recursion's family equal the chain-profile fibre, and is its edge count binomial?",
    "cardinality_law": {"rows": card_rows, "violations": card_bad},
    "fibre_equality": {"population": POP, "violations_converse": fibre_bad, "examples": fibre_examples,
                       "family_not_in_fibre": family_not_fibre,
                       "family_sizes_below_population": fibre_rows},
    "edge_distribution": {"rows": dist_rows, "violations": dist_bad},
    "extremes": extremes,
    "code_layer_numerals": {"rows": numeral_rows, "all_checks": numeral_ok},
    "verdict": ("cardinality law holds and the family is exactly the fibre on the complete height-<=4 population"
                if not card_bad and fibre_bad == 0 else "VIOLATION"),
}
print(f"cardinality |chainLevel n| = 2^C(n,2): " +
      ("holds" if not card_bad else f"FAILS at {card_bad}") + f" for n = 0..{N_MAX}")
print("  " + ", ".join(f"n={r['n']}:{r['family']}" for r in card_rows))
print(f"fibre -> family, exhaustively on all {POP} trees of height <= 4: {fibre_bad} violations")
print(f"family -> fibre, all {sum(len(f) for f in levels)} family members at n <= 5: {len(family_not_fibre)} violations")
print("edge distribution binomial C(C(n,2),k): " +
      ("holds" if not dist_bad else f"FAILS at {dist_bad}") + " for n = 0..5")
for r in dist_rows:
    print(f"  n={r['n']}: support {r['support_size']} values, binomial={r['binomial']}")
print(f"code-layer numeral numCode: values {[r['numCode'] for r in numeral_rows]}, all checks {numeral_ok}")
print("extremes in family: " + ", ".join(
    f"n={r['n']}: zermelo={r['zermelo_in_family']}/E={r['E_zermelo']} vNum={r['von_neumann_in_family']}/E={r['E_von_neumann']}"
    for r in extremes))

pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=1, sort_keys=True))
