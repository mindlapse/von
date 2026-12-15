#!/usr/bin/env python3
"""Report declarations whose *statements* are near-duplicates of an existing one.

Failure mode this exists for: twice in one session a theorem was proved that the library already contained, because the
author reasoned from the attempt log rather than searching the declarations. `VON-C-000115` was the first (a bound already
proved), and `VON-C-000120` the second (`enc_reflects_iff_chain` against the existing `reflects_iff_chain`).

Method: take each declaration's statement (the text between its name and its `:=`/`by`), normalise it (drop comments,
whitespace, universe and instance annotations), tokenise on non-alphanumerics, and compare token multisets with Jaccard
similarity. Pairs at or above WARN are reported; at or above FAIL the check exits non-zero.
"""
import json
import pathlib
import re
import sys
from itertools import combinations

ROOT = pathlib.Path(__file__).resolve().parent.parent
VON = ROOT / "Von"

WARN = 0.80
FAIL = 0.93

# Pairs that are legitimately similar (e.g. a general lemma and its specialised form with a documented derivation).
ALLOW: set[frozenset[str]] = set()

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+)*"
                  r"(theorem|lemma|def|abbrev)\s+([\w'\u03b1-\u03c9]+)")


# How many lines a statement may occupy. Longer ones are marked incomplete rather than silently truncated.
STMT_LIMIT = 200


def cut_stmt(text: str) -> tuple[str, bool]:
    """The statement before its terminator, and whether a terminator was found.

    The terminator must be at bracket depth 0. Cutting at the first `:=` anywhere is wrong: statements such as
    `memMatrixTC (x := x) (h := hx) R` use `:=` for named arguments, so `split(":=")` stopped inside them and three
    different nilpotency theorems in `NilpotencyCode.lean` compared equal on their shared prefix (`VON-C-000480`).
    """
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0:
            if text[i:i + 2] == ":=":
                return text[:i], True
            if (text[i:i + 2] == "by" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'"))
                    and (i + 2 >= len(text) or not (text[i + 2].isalnum() or text[i + 2] in "_'"))):
                return text[:i], True
    return text, False


def statements() -> dict[str, tuple[str, str, str, bool]]:
    """name -> (statement text, file, kind, complete)."""
    out: dict[str, tuple[str, str, str, bool]] = {}
    for path in sorted(VON.rglob("*.lean")):
        lines = path.read_text(encoding="utf-8").splitlines()
        for i, line in enumerate(lines):
            m = DECL.match(line)
            if not m:
                continue
            kind, name = m.group(1), m.group(2)
            text, complete = "", False
            chunk: list[str] = []
            for j in range(i, min(i + STMT_LIMIT, len(lines))):
                chunk.append(lines[j])
                text, complete = cut_stmt("\n".join(chunk))
                if complete:
                    break
            text = re.sub(r"--.*", "", text)
            out.setdefault(name, (text, str(path.relative_to(ROOT)), kind, complete))
    return out


def toks(text: str) -> list[str]:
    return [t for t in re.split(r"[^A-Za-z0-9_\u03b1-\u03c9']+", text.lower()) if t and len(t) > 1]


def signature(text: str, name: str) -> str:
    """Exact-duplicate signature: the statement with its own name erased and binders alpha-normalised.

    Why this exists (`VON-C-000480`): the Jaccard check below could not see the library's exact duplicates, because
    every declaration's own name is a token in its own statement — a long distinctive name dilutes Jaccard to about 0.7,
    below WARN. `sum_kids_two_pow` and `kids_sum_two_pow` are the same theorem and were never reported. Erasing the
    name and alpha-renaming single-letter binders by first occurrence makes identical statements collide exactly, while
    `mem_kids_two_pow_add_two_pow_left`/`_right` stay distinct (their binders are in different positions).

    Applied to `theorem`/`lemma` only: for a `def` the type is not the statement, so two defs sharing a type
    (`def f (_ : ℕ) : ℕ`) are not duplicates, and including them made the check useless (7 false positives per real one).
    """
    t = " ".join(text.replace(name, "_NAME_").split()).lower()
    seen: dict[str, str] = {}

    def rep(m: re.Match[str]) -> str:
        w = m.group(0)
        if w not in seen:
            seen[w] = f"_v{len(seen)}"
        return seen[w]

    return re.sub(r"(?<![A-Za-z0-9_'])[a-z](?![A-Za-z0-9_'])", rep, t)



def subject(text: str) -> list[str]:
    """The *subject* a declaration speaks about: the left side of its conclusion.

    Motivated by `VON-C-000205`: two theorems about `(memMatrixTC x h _).charpoly` can differ in every token (ring `ℚ` vs `ℤ`, cardinality spelled two
    ways) and still be the same theorem.    Statement similarity cannot see that, but identical subjects can.

    APPROXIMATE: the subject is taken as the text after the first colon, so for statements with hypotheses it includes them and the check is
    noisy (it reports families rather than exact pairs). WARN-only. Refining it to strip hypothesis binders first is .
    """
    body = text.split(":", 1)[-1] if ":" in text else text
    # cut at the top-level relation; the subject is what precedes it
    depth = 0
    for i, ch in enumerate(body):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and ch == "=" and body[i:i + 2] != "==":
            return toks(body[:i])
        elif depth == 0 and ch in "↔":
            return toks(body[:i])
    return []


def main() -> int:
    decls = statements()
    items = [(name, toks(txt), path) for name, (txt, path, _k, _c) in decls.items()]
    warns: list[str] = []
    fails: list[str] = []
    # same-subject pairs: identical conclusion subject, different full statement -> a rediscovery risk
    subs = [(name, set(subject(txt)), path) for name, (txt, path, _k, _c) in decls.items()]
    for (n1, s1, p1), (n2, s2, p2) in combinations(subs, 2):
        if len(s1) < 2 or s1 != s2:
            continue
        if frozenset((n1, n2)) in ALLOW:
            continue
        a1, a2 = set(toks(decls[n1][0])), set(toks(decls[n2][0]))
        if a1 == a2:
            continue  # statement-level check below covers exact matches
        j = len(a1 & a2) / len(a1 | a2)
        if j < 0.6:
            continue  # same subject but genuinely different claims
        warns.append(f"subject {j:.2f}  {n1} ({p1})  ~  {n2} ({p2})  [{', '.join(sorted(s1))}]")
    for (n1, t1, p1), (n2, t2, p2) in combinations(items, 2):
        if not t1 or not t2:
            continue
        s1, s2 = set(t1), set(t2)
        j = len(s1 & s2) / len(s1 | s2)
        if j < WARN:
            continue
        if frozenset((n1, n2)) in ALLOW:
            continue
        msg = f"{j:.2f}  {n1} ({p1})  ~  {n2} ({p2})"
        (fails if j >= FAIL else warns).append(msg)
    # exact-statement duplicates among theorems and lemmas only (see `signature`)
    groups: dict[str, list[str]] = {}
    for name, (txt, path, kind, complete) in decls.items():
        if kind not in ("theorem", "lemma") or not complete:
            continue
        groups.setdefault(signature(txt, name), []).append(f"{name} ({path})")
    exact = [sorted(v) for v in groups.values() if len(v) > 1]
    for group in sorted(exact, key=len, reverse=True):
        print(f"EXACT {'  =  '.join(group)}")
    for w in sorted(warns, reverse=True)[:15]:
        print(f"WARN  {w}")
    for f in sorted(fails, reverse=True)[:15]:
        print(f"FAIL  {f}")
    print(f"{len(decls)} declarations compared; {len(exact)} groups of exactly-duplicate theorem statements, "
          f"{len(warns)} near-duplicate statements, {len(fails)} strong")
    return 1 if (fails or exact) else 0


if __name__ == "__main__":
    sys.exit(main())
