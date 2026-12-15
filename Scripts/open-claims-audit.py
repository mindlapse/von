#!/usr/bin/env python3
"""Open-claim audit: does prose call something open that the library already proves?

Failure mode this exists for: `RESEARCH_FRONTIER.md`, the papers and the conjecture register once recorded
`E <= C(width,2)` as unproved for four iterations while `Von.edgeCount_le_choose` sat in the library proving exactly that.
Records written from an attempt log drift away from the library; this check re-derives the answer from the declarations.

Method. Collect every declaration's fully qualified name from `Von/`. Then scan the prose files for backticked identifiers
and flag any identifier that (a) resolves to a real declaration and (b) sits on a line that claims openness. A flag is not
proof of error -- a line may discuss a *proof attempt* at a theorem that exists -- so flagged lines are printed for review
and can be listed in ALLOW below with a reason.
"""
import re
import sys
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
VON = ROOT / "Von"

# Lines that legitimately pair an existing declaration with an openness word (each needs a reason).
ALLOW: dict[str, str] = {
    # The sentence is about `DecidableEq ZFSet` being unavailable, not about the numerals' existence.
    "vNum_card": "line concerns `DecidableEq ZFSet`, not the lemma's existence",
    "Von.LinearAlgebra.WalkMatrix": "a module path, not a declaration",
}

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+|protected\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z_\u03b1-\u03c9][\w.'\u03b1-\u03c9]*)")
NS = re.compile(r"^namespace\s+(\S+)")
# Strong claims of absence only. "attempt"/"obstacle" alone are excluded: prose legitimately reports a *proof attempt*
# at a theorem that now exists (that is the very history this audit must not flag as an error).
OPEN_WORDS = ("is open", "still open", "remains open", "unproved", "not proved", "unproven", "deferred",
              "unresolved", "no proof", "does not prove", "not in the library")
# If the line also says any of these, it is reporting a result, not an absence.
SUCCESS_WORDS = ("PROVED", "proved", "proven", "closed", "attained", "attains", "theorem", "✓", "QED",
                 # correction markers: such a line *reports* the drift, so flagging it would punish the repair
                 "CORRECTED", "correction", "was never open", "was not", "was wrong", "earlier version",
                 "already proved", "already `done`", "was false", "false:")


def declarations() -> dict[str, str]:
    """Fully qualified name -> file, for every declaration under `Von/`."""
    out: dict[str, str] = {}
    for path in sorted(VON.rglob("*.lean")):
        ns: list[str] = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if m := NS.match(line):
                ns.append(m.group(1))
            elif line.startswith("end ") and ns:
                ns.pop()
            elif m := DECL.match(line):
                name = m.group(1)
                full = ".".join(ns + [name]) if ns else name
                out[full] = str(path.relative_to(ROOT))
                # also register the unqualified name so prose can use it inside its namespace
                out.setdefault(name, str(path.relative_to(ROOT)))
    return out


def prose_files() -> list[pathlib.Path]:
    files = [ROOT / "RESEARCH_FRONTIER.md"]
    files += sorted((ROOT / "Papers").glob("*.md"))
    files += sorted((ROOT / "Research" / "Conjectures").glob("*.md"))
    return [f for f in files if f.exists()]


# Names Lean generates for every structure/inductive; they are never declarations anyone cites, so a backticked
# occurrence is not a dangling reference.  Without this, `Von.IsFiniteTree.casesOn` and `.apply` are reported as
# unresolvable (VON-C-000365), which makes the audit's warnings noisier than its true findings.
GENERATED = {"casesOn", "apply", "rec", "recOn", "noConfusion", "noConfusionType", "mk", "inj", "injEq",
             "sizeOf", "below", "brecOn", "binductionOn", "ibelow", "fwd", "copy", "ndrec", "ctorIdx",
             "toCtorIdx", "eq_def", "eq_unfold", "proof_irrel_heq", "rec_1", "recOn_1"}


def main() -> int:
    decls = declarations()
    tick = re.compile(r"`([A-Za-z][\w.']*)`")
    flags: list[str] = []
    checked = 0
    unknown: list[str] = []
    for path in prose_files():
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            low = line.lower()
            for ident in tick.findall(line):
                checked += 1
                # resolve exactly, then by dropping leading namespace segments, then by last component
                cands = [ident]
                parts = ident.split(".")
                cands += [".".join(parts[i:]) for i in range(1, len(parts))]
                key = next((c for c in cands if c in decls), None)
                if key is None:
                    # Only `Von.`-qualified names are checkable here; `Finset.*`/`ZFSet.*` live in Mathlib, and
                    # `Finset.card_sigma` is cited *because it is absent*, which is a claim this audit cannot refute.
                    last = ident.split(".")[-1]
                    if last in GENERATED or ident.endswith(".lean"):
                        continue
                    is_module = (VON / f"{last}.lean").exists() or any(VON.rglob(f"{last}.lean"))
                    if ident.startswith("Von.") and "Experiment" not in ident and "..." not in ident \
                            and not is_module:
                        unknown.append(f"{path.name}:{lineno}: `{ident}` does not resolve")
                    continue
                if ident in ALLOW:
                    continue
                if any(w in low for w in SUCCESS_WORDS):
                    continue
                # the openness word must be near the identifier: it must be the subject of the claim
                pos = line.find(ident)
                window = low[max(0, pos - 80):pos + 120]
                if any(w in window for w in OPEN_WORDS):
                    flags.append(f"{path.name}:{lineno}: claims openness but `{ident}` exists "
                                 f"({decls[key]})\n    {line.strip()[:200]}")
    for u in unknown:
        print(f"WARN  {u}")
    for f in flags:
        print(f"FLAG  {f}")
    print(f"{len(decls)} declarations; {checked} backticked identifiers in prose; "
          f"{len(flags)} possible stale openness claims")
    return 1 if flags else 0


if __name__ == "__main__":
    # exit 1 means "flags found"; a crash must NOT look like a flag (VON-C-000207: the gate reported a content
    # failure when the audit merely could not run.)
    try:
        sys.exit(main())
    except Exception as exc:  # noqa: BLE001 - any failure is infrastructure, not content
        print(f"ERROR the openness audit could not run: {type(exc).__name__}: {exc}", file=sys.stderr)
        sys.exit(2)