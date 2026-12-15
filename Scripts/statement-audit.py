#!/usr/bin/env python3
"""statement-audit -- does a record's prose assert something its declarations do not?

WHY THIS EXISTS. `VON-C-000521` retracted a description that had propagated into three records, five frontier sections and a
paper: `ladder_peak_at_top_all` proves `0 < peakStep w n`, a statement about consecutive rungs *of a prefix*, and every
prose mention read it as "the peak is at the top of the share". The theorem was true and the sentence about it was false.
No existing instrument sees this class: `open-claims-audit.py` looks for openness words, `statement-duplicates.py` for
repeated statements, `theorem-index` for existence, `AxiomAudit.lean` for axiom dependencies. **None compares a sentence to
a statement.**

WHAT IT CHECKS. Three rules, all advisory, because every one of them maps words to syntax by heuristic.

  W1  a declaration whose NAME claims a position or an extremum (`*_peak_*`, `*_top_*`, `*_max*`, `*_greatest*`,
      `*_largest*`) but whose statement's conclusion compares no two distinct instantiations of a function. A positional
      claim is relational, so a one-term conclusion cannot support it. **This is the rule that flags the `-000521` defect**,
      and on the current corpus it is the only finding in 168 name-in-sentence occurrences — high precision on the check
      that matters.
  W2  prose says "iff" / "exactly when" / "characterised by" about a declaration whose statement contains no `↔`.
  W3  prose says "for all" / "every" / "always" / "whenever" about a declaration with no `∀`.

  W2 and W3 were FAILs in the first version. On real prose they produced four false positives — a sentence can mention a
  theorem and use "only when" about a different clause — and the choice was between editing four records to satisfy a
  heuristic and demoting the heuristic. Demoted. **A check that pressures prose into unnatural shapes to pass is worse
  than no check**, which is the same reason the repository forbids weakening a gate to make it pass.

WHY ADVISORY FINDINGS STILL GATE. A heuristic cannot demand zero, but it can demand *no worse than before*:
`--record-baseline` stores the current counts, and a later run fails if either count rises. `--rebuild` refreshes the
statement cache only, so refreshing cannot silently reset the ratchet. That is a ratchet, not a threshold, and it stops
the class from growing without pretending the class is solved.

WHAT IT CANNOT DO, stated because an instrument's limits matter more than its coverage:
  * It cannot tell whether prose *means* what it says. It compares words against the statement's syntax, nothing more.
  * W1 has real false positives: `ladder_peakStep_five_pos` is legitimately a one-term statement whose name mentions a
    peak step, and it is reported. Warnings are for review, not for deletion.
  * It does not check numbers, thresholds or "at most"/"at least" arithmetic. A wrong numeral in prose still needs a human
    or an experiment.
  * **It has no markdown awareness, and a fenced or indented block of declaration names is read as ordinary prose.** The
    splitter cuts on `[.;:]` only, so a block of names followed by a sentence containing a universal word becomes **one
    sentence** and fires W3 once per name in the block. Observed on `VON-C-000666`, whose opening code block lists eight
    short names and is followed by "All eight compiled first attempt": four W3 notes, none of them about what any statement
    says. **The remedy is to reword the prose so the universal word is not in the same split unit as the names — not to
    re-baseline.** The ratchet did its job: it noticed a sentence that *reads* as a universal claim about eight declarations,
    and the sentence was edited.

CACHE. `#check` statements come from one Lean invocation over every indexed declaration and are cached in
`Documentation/statements-cache.json`, keyed by the theorem index's own hash, so the gate does not re-elaborate Lean.
`--rebuild` forces a refresh.

USAGE.
    python3 Scripts/statement-audit.py              # audit, using the cache
    python3 Scripts/statement-audit.py --rebuild           # refresh the statement cache
    python3 Scripts/statement-audit.py --record-baseline   # re-baseline after a deliberate change
    python3 Scripts/statement-audit.py --self-test  # verify the three rules on a synthetic corpus
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
INDEX = ROOT / "Documentation" / "theorem-index.tsv"
CACHE = ROOT / "Documentation" / "statements-cache.json"
RECORDS = ROOT / "Research" / "Conjectures"

# ---------------------------------------------------------------------------
# prose lexicons -- deliberately small and literal
# ---------------------------------------------------------------------------
IFF_WORDS = ("iff", "if and only if", "exactly when", "only when", "characterised by")
# Matched with letter boundaries, not as substrings: `esymmSub_two_sq_diff_identity` contains "iff" inside "diff", and a
# substring test flags it for prose it does not have. `\b` is avoided for the reason `VON-C-000525` recorded — it does not
# match between a backtick and a following hyphen — so the lookarounds are on letters only.
IFF_PATTERNS = tuple(re.compile(r"(?<![a-z])" + re.escape(w) + r"(?![a-z])") for w in IFF_WORDS)
UNIVERSAL_WORDS = ("for all", "for every", "every ", "all ", "always", "whenever", "holds throughout")
POSITION_NAME = re.compile(r"(^|_)(peak|top|max|maximal|greatest|largest|highest)(_|$)")
# W4 vocabulary. `3+ digit` is the threshold because short numerals are mathematical ("for 3 ≤ h") and long ones are the
# measurements that get mistyped; reference tokens (record ids, issue ids, section ids) are stripped before extraction or
# every sentence would look like it cited a measurement.
# `von-e-089/-090` is a normal shorthand in this register, so the `/`-joined form must be part of the citation
EXPERIMENT_CITE = re.compile(r"von-e-(\d{3})(?:/-?\d{3})*")
REFERENCE_TOKEN = re.compile(r"(VON-C-\d{6}|VON-P-\d{3}|(?<!\d)-\d{4,6}(?!\d)|#\d+|§F\d+|von-e-\d{3}(?:/-?\d{3})*)")
LONG_NUMERAL = re.compile(r"(?<![\d.])(?:\d{1,3}(?:[,_]\d{3})+|\d{3,})(?!\d)")

# ---------------------------------------------------------------------------
# statement cache
# ---------------------------------------------------------------------------


def index_hash() -> str:
    return hashlib.sha256(INDEX.read_bytes()).hexdigest()[:16]


def declaration_names() -> list[str]:
    """Only propositions -- a `def` has no statement to be right or wrong about, so auditing its prose against its type
    is pure noise (the first version of this script did exactly that and produced 1085 findings)."""
    names = []
    for line in INDEX.read_text().splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) >= 2 and parts[1] in ("theorem", "lemma"):
            names.append(parts[0])
    return names


def rebuild_cache() -> dict:
    """One `lake env lean` over every indexed declaration, then parse the `#check` lines."""
    names = declaration_names()
    body = "\n".join(f"#check @Von.{n}" for n in names)
    src = f"module\npublic import Von\n\n{body}\n"
    with tempfile.TemporaryDirectory() as td:
        f = pathlib.Path(td) / "Stmts.lean"
        f.write_text(src)
        proc = subprocess.run(
            ["lake", "env", "lean", str(f)],
            cwd=ROOT, capture_output=True, text=True, timeout=1800,
        )
    out = proc.stdout + proc.stderr
    stmts: dict[str, str] = {}
    current = None
    for line in out.splitlines():
        m = re.match(r"^Von\.(\S+) : (.*)$", line)
        if m:
            current = m.group(1)
            stmts[current] = m.group(2)
        elif current and line.startswith("  "):
            stmts[current] += " " + line.strip()
    # Preserve the ratchet: a cache refresh must not silently reset the baseline, or the gate would pass by rebuilding.
    old_baseline = get_baseline()
    payload = {"index_hash": index_hash(), "statements": stmts}
    if old_baseline is not None:
        payload["baseline"] = old_baseline
    CACHE.write_text(json.dumps(payload, indent=1) + "\n")
    return payload


def set_baseline(fails: int, warns: int, numerals: int = 0) -> None:
    payload = json.loads(CACHE.read_text())
    payload["baseline"] = {"fails": fails, "warns": warns, "numerals": numerals}
    CACHE.write_text(json.dumps(payload, indent=1) + "\n")


def get_baseline() -> dict | None:
    try:
        return json.loads(CACHE.read_text()).get("baseline")
    except (json.JSONDecodeError, KeyError, FileNotFoundError):
        return None


def load_statements(rebuild: bool) -> tuple[dict[str, str], bool]:
    if not rebuild and CACHE.exists():
        try:
            payload = json.loads(CACHE.read_text())
            if payload.get("index_hash") == index_hash():
                return payload["statements"], True
        except (json.JSONDecodeError, KeyError):
            pass
    return rebuild_cache()["statements"], False


# ---------------------------------------------------------------------------
# the three rules
# ---------------------------------------------------------------------------


def conclusion(stmt: str) -> str:
    """Everything after the last top-level `→`, the part the theorem actually delivers."""
    return stmt.rsplit("→", 1)[-1]


def instantiation_count(text: str) -> int:
    """How many syntactically distinct function applications appear -- a proxy for 'compares two indices'."""
    apps = re.findall(r"[A-Za-z_.][A-Za-z0-9_.]* [^ ,()→]+", text)
    return len({re.sub(r"\s+", " ", a).strip() for a in apps})


def check_statement(name: str, stmt: str, prose: str) -> list[tuple[str, str]]:
    findings: list[tuple[str, str]] = []
    low = prose.lower()

    # W1: a positional name whose conclusion compares nothing  (the -000521 class)
    if POSITION_NAME.search(name) and instantiation_count(conclusion(stmt)) < 2:
        findings.append(("WARN",
                         f"{name}: name claims a position/extremum but the conclusion compares no two indices "
                         f"— `{conclusion(stmt)[:110]}`"))

    # W2: biconditional prose against a statement with no `↔`
    if any(pat.search(low) for pat in IFF_PATTERNS) and "↔" not in stmt:
        findings.append(("WARN", f"{name}: prose uses biconditional wording, statement has no ↔ — `{stmt[:110]}`"))

    # W3: universal prose against a statement with no binder
    if any(w in low for w in UNIVERSAL_WORDS) and "∀" not in stmt:
        findings.append(("WARN", f"{name}: prose uses universal wording, statement has no ∀ — `{stmt[:110]}`"))
    return findings


def strip_references(text: str) -> str:
    return REFERENCE_TOKEN.sub(" ", text)


def numerals(text: str) -> set[str]:
    """Every 3+ digit numeral in `text`, normalised to a bare digit string."""
    out = set()
    for m in LONG_NUMERAL.finditer(strip_references(text)):
        v = re.sub(r"[,_]", "", m.group(0))
        if len(v) >= 3:
            out.add(v)
    return out


def artefact_numerals(experiment: str) -> set[str]:
    """Every numeral appearing anywhere in an experiment's sibling `.json`, as raw digit runs.

    Deliberately permissive: the artefact is the machine record, so any digit string in it is a legitimate source. A
    stricter comparison would flag formatting differences rather than errors, and a check that cries wolf gets turned off.
    """
    path = ROOT / "Research" / "Experiments" / f"von-e-{experiment}.json"
    if not path.exists():
        return set()
    raw = path.read_text()
    return {re.sub(r"[,_]", "", m) for m in re.findall(r"\d[\d,_]*", raw) if len(re.sub(r"[,_]", "", m)) >= 3}


# Numerals that appear anywhere in a library statement. Definitional constants (`w_4 = 65520`) are legitimately stated
# in a record without coming from an experiment, so a numeral is "sourced" if it survives both tests.
_LIBRARY_NUMERALS: set[str] | None = None
_STATEMENT_CORPUS: dict[str, str] = {}


def library_numerals(statements: dict[str, str]) -> set[str]:
    global _LIBRARY_NUMERALS
    if _LIBRARY_NUMERALS is None:
        pool: set[str] = set()
        for stmt in statements.values():
            pool |= numerals(stmt)
        _LIBRARY_NUMERALS = pool
    return _LIBRARY_NUMERALS


def check_unsourced_numerals(sentence: str, statements: list[str],
                             record_experiments: set[str] | None = None) -> list[tuple[str, str]]:
    """W4: a sentence that cites an experiment must get its long numerals from that experiment's artefact.

    `AGENTS.md` requires that numbers carry their source. Before this rule nothing checked it: a record could state a
    measurement, cite the experiment that supposedly produced it, and be wrong, and every check in the gate would pass.
    """
    # `von-e-089`/`-090` is one shorthand written across two code spans; dropping backticks joins it so the second id is
    # recognised, otherwise its digits survive reference-stripping and are reported as an unsourced measurement.
    sentence = sentence.replace("`", "")
    cited = EXPERIMENT_CITE.findall(sentence)
    if not cited:
        # Sentence scope, deliberately. Falling back to the record's own citations lifts coverage from 5 sentences to
        # most of the register and produces mostly noise: a record is full of exponents, bit lengths and counts that are
        # not measurements, and a check that reports 400 of them gets switched off. Precision is worth more here than
        # coverage, and the coverage number is printed so the trade-off is visible rather than assumed.
        return []
    claimed = numerals(sentence)
    if not claimed:
        return []
    available: set[str] = set()
    for stmt in statements:
        available |= numerals(stmt)
    available |= library_numerals(_STATEMENT_CORPUS)
    for m in EXPERIMENT_CITE.finditer(sentence):
        for exp in re.findall(r"\d{3}", m.group(0)):   # `von-e-089/-090` names two artefacts
            available |= artefact_numerals(exp)
    # a numeral is also "sourced" if the artefact contains it with separators, or as a component of a larger number
    merged = " ".join(sorted(available))
    missing = sorted(v for v in claimed if v not in available and v not in merged.replace(" ", ""))
    return [("WARN", f"numeral {v} is stated in a record sourcing von-e-{','.join(cited)}, "
                     f"but appears in neither that artefact nor any library statement")
            for v in missing]


# ---------------------------------------------------------------------------
# corpus extraction
# ---------------------------------------------------------------------------


def record_sentences() -> dict[str, list[tuple[str, str]]]:
    """Map record stem -> [(clean, raw)] sentences.

    Sentence scoping is essential: the first version attributed a whole record's prose to every declaration named
    anywhere in it, so one "always" in the introduction implicated every theorem the record cited. A claim has to be in
    the same sentence as the name for the name to be its support.

    Two forms per sentence, because the two rules need different things. `clean` has code spans blanked, since a span names
    a declaration without making a claim about it. `raw` keeps them, because experiment ids and measured numerals live in
    spans too — **the first version of W4 read only `clean`, so every `von-e-NNN` citation had already been erased and the
    rule silently checked nothing at all.** A coverage count caught that; a finding count of zero would not have.
    """
    out: dict[str, list[str]] = {}
    for f in sorted(RECORDS.glob("VON-C-*.md")):
        text = f.read_text()
        raw_text = re.sub(r"```.*?```", " ", text, flags=re.S)
        raw_text = re.sub(r"^\s*[|#>*\-].*$", " ", raw_text, flags=re.M)
        clean_text = re.sub(r"`[^`]*`", " ", raw_text)   # code spans name declarations; they do not make claims
        raw_sents = [x.strip() for x in re.split(r"(?<=[.;:])\s+", re.sub(r"\s+", " ", raw_text)) if x.strip()]
        clean_sents = [x.strip() for x in re.split(r"(?<=[.;:])\s+", re.sub(r"\s+", " ", clean_text)) if x.strip()]
        out[f.stem] = list(zip(clean_sents, raw_sents)) if len(clean_sents) == len(raw_sents) else \
            [(c, c) for c in clean_sents]
    return out


def mentioned(prose: str, names: list[str]) -> list[str]:
    return [n for n in names if re.search(rf"(?<![A-Za-z0-9_.]){re.escape(n)}(?![A-Za-z0-9_])", prose)]


def audit(statements: dict[str, str]) -> tuple[list[tuple[str, str]], int]:
    names = sorted(statements, key=len, reverse=True)
    findings: list[tuple[str, str]] = []
    checked = 0
    numeral_sentences = 0
    for stem, sentences in record_sentences().items():
        rec_exps: set[str] = set()
        for _, raw0 in sentences:
            for m in EXPERIMENT_CITE.finditer(raw0):
                rec_exps |= set(re.findall(r"\d{3}", m.group(0)))
        for clean, raw in sentences:
            named = mentioned(clean, names)
            for n in named:
                checked += 1
                findings.extend(check_statement(n, statements[n], clean))
            findings.extend(check_unsourced_numerals(raw, [statements[n] for n in named], rec_exps))
            # Coverage, reported in the summary line. W4's first version checked nothing at all — every experiment
            # citation had already been erased from the text it was reading — and a finding count of zero looked exactly
            # like a clean corpus. A rule whose coverage is printed cannot be vacuous without saying so.
            if EXPERIMENT_CITE.search(raw) and numerals(raw):
                numeral_sentences += 1
    return findings, checked, numeral_sentences


# ---------------------------------------------------------------------------
# self-test
# ---------------------------------------------------------------------------
SELFTEST_CASES = [
    # (name, statement, prose, expected severities)
    ("ladder_peak_at_top_all",
     "∀ (n : ℕ), 3 ≤ n → 0 < Von.peakStep Von.ladderWeight n",
     "the ladder's peak is at the top at every length", {"WARN"}),
    ("ladder_top_rung_le",
     "∀ (h : ℕ), 2 ≤ h → Von.esymmSub Von.ladderWeight h h ≤ Von.esymmSub Von.ladderWeight (h - 1) h",
     "the top rung does not exceed the one below", set()),
    ("esymmComp_ge_prod_iff_recip",
     "∀ (k : ℕ), Von.esymmComp w (k + 1) ≥ 1 ↔ 1 ≤ 2",
     "the drop happens exactly when the reciprocal sum reaches one", set()),
    # universal wording but the statement IS universal, so only the biconditional wording is flagged
    ("some_mono_lemma",
     "∀ (a b : ℕ), a ≤ b → a ≤ b + 1",
     "this holds if and only if the weights grow", {"WARN"}),
    ("no_binder_lemma",
     "True",
     "this holds for every weight family", {"WARN"}),
]

# W4 has its own cases because it reads the experiment directory, not a statement.
NUMERAL_CASES = [
    # (sentence, expected number of unsourced numerals)
    ("von-e-241 measured 4 rows and the peak at rung 2", 0),   # short numerals: out of scope by design
    ("von-e-241 measured 123456789 rows", 1),                  # nothing like it in the artefact
    ("no experiment is cited here, but 987654321 is stated", 0),  # no citation -> out of scope
]


def self_test() -> int:
    bad = 0
    for name, stmt, prose, expected in SELFTEST_CASES:
        got = {sev for sev, _ in check_statement(name, stmt, prose)}
        ok = got == expected
        if not ok:
            bad += 1
        print(f"  {'ok  ' if ok else 'FAIL'} {name}: expected {sorted(expected) or '[]'}, got {sorted(got) or '[]'}")
    for sentence, expected in NUMERAL_CASES:
        got = len(check_unsourced_numerals(sentence, []))
        ok = got == expected
        if not ok:
            bad += 1
        print(f"  {'ok  ' if ok else 'FAIL'} W4 {sentence[:52]!r}: expected {expected}, got {got}")
    print(f"self-test: {'PASSED' if bad == 0 else f'{bad} case(s) failed'}")
    return 0 if bad == 0 else 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--rebuild", action="store_true", help="refresh the statement cache")
    ap.add_argument("--force", action="store_true",
                    help="allow --record-baseline to store a non-zero unsourced-numeral count (needs a stated reason)")
    ap.add_argument("--record-baseline", action="store_true",
                    help="record the current finding counts as the no-regression baseline")
    ap.add_argument("--self-test", action="store_true", help="verify the three rules on a synthetic corpus")
    args = ap.parse_args()

    if args.self_test:
        return self_test()

    statements, cached = load_statements(args.rebuild)
    if not statements:
        print("statement-audit: could not obtain any statements", file=sys.stderr)
        return 1

    _STATEMENT_CORPUS.update(statements)
    findings, checked, numeral_sentences = audit(statements)
    positional = [m for s, m in findings if "position/extremum" in m]
    unsourced = [m for s, m in findings if m.startswith("numeral ")]
    wording = [m for s, m in findings if "position/extremum" not in m and not m.startswith("numeral ")]
    for m in positional:
        print(f"WARN  {m}")
    for m in unsourced:
        print(f"WARN  {m}")
    for m in wording:
        print(f"note  {m}")
    print(f"statement audit: {len(statements)} propositions{' (cached)' if cached else ''}; "
          f"{checked} name-in-sentence occurrences; "
          f"{len(positional)} positional claim(s), "
          f"{len(unsourced)} unsourced numeral(s) across {numeral_sentences} measured sentence(s), "
          f"{len(wording)} wording note(s)")

    if args.record_baseline:
        # A non-zero `positional` or `wording` count is a legitimate ratchet level: those rules have known false
        # positives (the `ladder_peak_at_top_all` name, prose that reads biconditional but is not). A non-zero
        # `unsourced` count is NOT — it means either a live defect or a live false positive in W4, and both need fixing
        # rather than baselining. Recording one would grant a real regression permanent immunity: that happened once
        # (`VON-C-000549` §6), when a re-baseline run captured two spurious numerals the prose was describing.
        if unsourced and not args.force:
            print(f"statement audit: refusing to record a baseline with {len(unsourced)} unsourced numeral(s).")
            print("  A numeral unsourced from its experiment is a defect or a W4 false positive; fix it, or pass")
            print("  --force together with a printed reason if the baseline genuinely must carry it.")
            return 1
        set_baseline(len(positional), len(wording), len(unsourced))
        print("baseline recorded")
        return 0

    base = get_baseline()
    if base is None:
        print("statement audit: no baseline; run with --record-baseline to record one")
        return 0
    grew = ((len(positional) > base["fails"]) or (len(wording) > base["warns"])
            or (len(unsourced) > base.get("numerals", 0)))
    if grew:
        print(f"statement audit: REGRESSION against baseline "
              f"({base['fails']} positional / {base['warns']} wording)")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
