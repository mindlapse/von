#!/usr/bin/env python3
"""Manifest of the proof-attempt tree: which attempts are fully promoted, and so deletable.

The house rule is that a proof attempt is temporary — write it in `Research/ProofAttempts/`, compile it, promote the declarations into `Von/`, delete the file.
In practice the tree had accumulated 205 files that no build touches, and `lake build VonResearch` (a command `AGENTS.md` documents) failed with 151 errors.

This script does not delete anything. It reports, per file, which declarations it contains and whether each one already exists in the declaration index. A file
whose declarations are **all** present has been promoted and is safe to delete; a file with unpromoted declarations is either pending work or a dead end, and
needs a human decision. That distinction is the whole point: "stale" and "unpromoted" look identical from the outside, and deleting on that guess would destroy
the only copy of an unfinished proof.

Usage:
    python3 Scripts/attempt-manifest.py            # summary + write the JSON
    python3 Scripts/attempt-manifest.py --list     # also print one line per file
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent


def declarations(text: str) -> set[str]:
    """Declaration names in a Lean file, with the modifiers stripped and the namespace ignored.

    Kept deliberately narrow: `theorem`/`lemma`/`def` are what the index records, and a wider net (instances, structures, abbreviations) would report names the
    index never carries and mark promoted files as unpromoted.
    """
    pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
        r"(?:theorem|lemma|def)\s+([A-Za-z_][\w.']*)",
        flags=re.M,
    )
    return set(pat.findall(text))


def index_names() -> set[str]:
    path = ROOT / "Documentation" / "theorem-index.tsv"
    if not path.exists():
        raise SystemExit("Documentation/theorem-index.tsv missing — run Scripts/TheoremIndex.py build first")
    names = set()
    for line in path.read_text().splitlines():
        if line.strip():
            names.add(line.split("\t")[0].strip())
    return names


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--list", action="store_true", help="print one line per file")
    args = ap.parse_args()

    idx = index_names()
    short = {n.split(".")[-1] for n in idx}

    files = sorted(p for p in (ROOT / "Research").rglob("*.lean"))
    rows = []
    for f in files:
        text = f.read_text(encoding="utf-8", errors="ignore")
        decls = declarations(text)
        promoted = {d for d in decls if d in idx or d in short or d.split(".")[-1] in short}
        rows.append({
            "file": str(f.relative_to(ROOT)),
            "declarations": len(decls),
            "promoted": len(promoted),
            "unpromoted": sorted(decls - promoted),
            "has_sorry": bool(re.search(r"\b(sorry|admit)\b", text)),
            "auto_implicit_off": "autoImplicit false" in text,
            "deletable": bool(decls) and decls == promoted,
        })

    deletable = [r for r in rows if r["deletable"]]
    pending = [r for r in rows if not r["deletable"] and r["declarations"]]
    empty = [r for r in rows if not r["declarations"]]

    payload = {
        "script": "attempt-manifest",
        "files": len(rows),
        "fully_promoted_deletable": len(deletable),
        "with_unpromoted_declarations": len(pending),
        "no_declarations": len(empty),
        "with_sorry": sum(1 for r in rows if r["has_sorry"]),
        "with_auto_implicit_off": sum(1 for r in rows if r["auto_implicit_off"]),
        "deletable_bytes": sum((ROOT / r["file"]).stat().st_size for r in deletable),
        "pending_files": [{"file": r["file"], "unpromoted": r["unpromoted"][:8], "has_sorry": r["has_sorry"]}
                          for r in pending][:40],
        "rows": rows,
    }
    # The artefact goes with the other research results, not beside the script: `Scripts/` holds instruments, and the gate requires every file there to be
    # documented as one (the `TheoremIndex.py` -> `Documentation/theorem-index.tsv` precedent). A sibling `.json` here is flagged by that check, correctly.
    out = ROOT / "Research" / "Results" / "attempt-manifest.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2) + "\n")

    if args.list:
        for r in rows:
            mark = "DELETABLE" if r["deletable"] else ("no-decls" if not r["declarations"] else "UNPROMOTED")
            print(f"{mark:11s} {r['file']}  decls={r['declarations']} promoted={r['promoted']}")
    print(f"files: {payload['files']}")
    print(f"fully promoted (deletable): {payload['fully_promoted_deletable']}  ({payload['deletable_bytes']} bytes)")
    print(f"with unpromoted declarations: {payload['with_unpromoted_declarations']}")
    print(f"no declarations (comments/imports only): {payload['no_declarations']}")
    print(f"containing sorry/admit: {payload['with_sorry']}")
    print(f"with autoImplicit disabled: {payload['with_auto_implicit_off']}")
    print(f"manifest: {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
