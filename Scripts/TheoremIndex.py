#!/usr/bin/env python3
"""Index every declaration in the public Lean library, robust to multi-line signatures.

Why this exists: a grep that filters on `EncTower` AND on declaration keywords missed
`RankTower.card_le_tower_of_rank_le`, whose name sits on one line and whose `EncTower`
sits on the next -- each filter discarded the other's half, and a theorem that already
existed was re-derived from scratch.  This script joins a declaration line with its
continuation lines BEFORE any matching happens.

Usage:
  python3 Scripts/TheoremIndex.py build              # write Documentation/theorem-index.tsv
  python3 Scripts/TheoremIndex.py find PATTERN       # substring search over names+statements
  python3 Scripts/TheoremIndex.py dupes              # statements occurring under 2+ names
"""
import os, re, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "Documentation", "theorem-index.tsv")

DECL = re.compile(r"^\s*(?:public\s+|private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*"
                  r"(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+"
                  r"([A-Za-z_][A-Za-z0-9_'.]*)")

def declarations():
    for dirpath, _, files in os.walk(os.path.join(ROOT, "Von")):
        for f in sorted(files):
            if not f.endswith(".lean"):
                continue
            path = os.path.join(dirpath, f)
            rel = os.path.relpath(path, ROOT)
            with open(path, encoding="utf-8") as fh:
                lines = fh.read().splitlines()
            i = 0
            while i < len(lines):
                m = DECL.match(lines[i])
                if not m:
                    i += 1
                    continue
                kind, name = m.group(1), m.group(2)
                # join continuation lines until the statement ends (`:=` or a blank line or a new decl)
                stmt = [lines[i].strip()]
                j = i + 1
                while j < len(lines) and lines[j].strip() and not DECL.match(lines[j]):
                    stmt.append(lines[j].strip())
                    # terminate the type on a real definition/proof marker only:
                    # `:=` at end of line, `:= by`, or ` where`.  NOT on `(x := x)`
                    # named arguments, which live inside types and previously truncated
                    # every statement before its conclusion.
                    if re.search(r":=\s*(by\b.*)?$", lines[j].strip()) or lines[j].strip().endswith(" where"):
                        break
                    j += 1
                text = " ".join(stmt)
                text = re.sub(r"\s+", " ", text)
                yield name, kind, rel, i + 1, text
                i = j + 1

def build():
    rows = list(declarations())
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as fh:
        for name, kind, rel, line, text in rows:
            fh.write(f"{name}\t{kind}\t{rel}:{line}\t{text}\n")
    print(f"indexed {len(rows)} declarations -> {os.path.relpath(OUT, ROOT)}")
    return rows

def load():
    if not os.path.exists(OUT):
        return build()
    out = []
    with open(OUT, encoding="utf-8") as fh:
        for ln in fh:
            parts = ln.rstrip("\n").split("\t")
            if len(parts) == 4:
                out.append(tuple(parts))
    return out

def find(pat):
    hits = [r for r in load() if pat.lower() in r[0].lower() or pat.lower() in r[3].lower()]
    print(f"{len(hits)} match(es) for {pat!r}")
    for name, kind, loc, text in hits[:40]:
        print(f"  {kind:9s} {name:45s} {loc}")
        print(f"            {text[:150]}")

def dupes():
    """Report declarations whose statement text is identical up to the declared name."""
    groups = collections.defaultdict(list)
    for name, kind, loc, text in load():
        # strip the leading kind and name so only the *type* remains
        t = re.sub(r"^\W*" + re.escape(kind) + r"\s+" + re.escape(name), "", text).strip()
        t = re.sub(r"\s+", " ", t)
        if len(t) > 40:
            groups[t].append((name, loc))
    n = 0
    for t, names in groups.items():
        if len(names) > 1:
            n += 1
            print("duplicate statement:")
            for name, loc in names:
                print(f"   {name:45s} {loc}")
            print(f"   {t[:160]}")
    print(f"{n} duplicate statement group(s)")

if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "build"
    if cmd == "build": build()
    elif cmd == "find": find(sys.argv[2])
    elif cmd == "dupes": dupes()
    else: print(__doc__)
