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
                  r"(?:theorem|lemma|def|abbrev)\s+([\w'\u03b1-\u03c9]+)")


def statements() -> dict[str, tuple[str, str]]:
    """name -> (statement text, file)."""
    out: dict[str, tuple[str, str]] = {}
    for path in sorted(VON.rglob("*.lean")):
        lines = path.read_text(encoding="utf-8").splitlines()
        for i, line in enumerate(lines):
            m = DECL.match(line)
            if not m:
                continue
            name = m.group(1)
            # accumulate until the proof starts
            chunk = [line]
            j = i
            while ":=" not in "\n".join(chunk) and "by" not in chunk[-1] and j + 1 < len(lines) and j - i < 25:
                j += 1
                chunk.append(lines[j])
            text = "\n".join(chunk).split(":=")[0]
            text = re.sub(r"--.*", "", text)
            out.setdefault(name, (text, str(path.relative_to(ROOT))))
    return out


def toks(text: str) -> list[str]:
    return [t for t in re.split(r"[^A-Za-z0-9_\u03b1-\u03c9']+", text.lower()) if t and len(t) > 1]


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
    items = [(name, toks(txt), path) for name, (txt, path) in decls.items()]
    warns: list[str] = []
    fails: list[str] = []
    # same-subject pairs: identical conclusion subject, different full statement -> a rediscovery risk
    subs = [(name, set(subject(txt)), path) for name, (txt, path) in decls.items()]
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
    for w in sorted(warns, reverse=True)[:15]:
        print(f"WARN  {w}")
    for f in sorted(fails, reverse=True)[:15]:
        print(f"FAIL  {f}")
    print(f"{len(decls)} declarations compared; {len(warns)} near-duplicate statements, {len(fails)} strong")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
