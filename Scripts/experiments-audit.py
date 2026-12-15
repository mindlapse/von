#!/usr/bin/env python3
"""Experiments audit: every experiment script must run, be deterministic, and emit valid JSON.

The programme's experimental asset is only worth what its reproducibility is worth. This script is the instrument
that keeps it honest: it discovers `Research/Experiments/*.py`, runs each one twice, and compares the outputs.

Checks per script:
  1. exits zero within the timeout;
  2. produces byte-identical stdout on two runs (determinism);
  3. has a sibling `.json` artefact, and it parses.

Exit code is non-zero if any check fails, so this can be wired into CI or a pre-publication sweep. It is
deliberately *not* part of `Scripts/gate.py`: the gate runs on every change and must stay fast, while this takes
minutes and belongs to periodic review.
"""
import hashlib
import re
import json
import pathlib
import subprocess
import os
import sys
from concurrent import futures

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXP = ROOT / "Research" / "Experiments"
TIMEOUT = 560


def run(script):
    try:
        r = subprocess.run([sys.executable, str(script)], capture_output=True, text=True, timeout=TIMEOUT,
                           cwd=ROOT)
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return -1, "<timeout>"


def audit(script):
    rc1, out1 = run(script)
    problems = []
    if rc1 != 0:
        problems.append(f"exit {rc1}")
    artefact = script.with_suffix(".json")
    first = artefact.read_bytes() if artefact.exists() else None
    rc2, out2 = run(script)
    if rc2 != 0:
        problems.append(f"exit {rc2} on rerun")
    h1 = hashlib.md5(out1.encode()).hexdigest()[:8]
    h2 = hashlib.md5(out2.encode()).hexdigest()[:8]
    deterministic = h1 == h2
    if not deterministic:
        problems.append(f"nondeterministic ({h1} vs {h2})")
    if not artefact.exists():
        problems.append("missing .json artefact")
    else:
        try:
            json.loads(artefact.read_text())
        except Exception as e:  # noqa: BLE001 - report anything malformed
            problems.append(f"bad json: {e}")
        size = artefact.stat().st_size
        if size > 1_000_000:
            # An artefact is evidence, not a data dump.  One script serialised a 600,000-element enumeration into a
            # 735 MB .json -- invisible until the tree was measured before a push.
            problems.append(f"oversized artefact ({size/1e6:.1f} MB): summarise instead of dumping")
        # The artefact is evidence too, so it must be as reproducible as the stdout.  Two failure modes cost real time:
        # an artefact that embeds a memory address (a serialised function repr, different every run) and one that is
        # simply regenerated with different content while stdout stays stable.
        second = artefact.read_bytes()
        if first is not None and first != second:
            problems.append("artefact not reproducible: its bytes differ between two runs")
        text = second.decode("utf-8", "replace")
        if "<function" in text or "<lambda>" in text or re.search(r"0x[0-9a-fA-F]{6,}", text):
            problems.append("artefact contains a serialised object (memory address), not data")
    return deterministic, problems


CACHE = ROOT / "Documentation" / "experiments-audit-cache.json"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()[:16]


def load_cache():
    try:
        return json.loads(CACHE.read_text())
    except Exception:  # noqa: BLE001 - absent or malformed cache means "nothing audited yet"
        return {}


def save_cache(cache):
    CACHE.parent.mkdir(parents=True, exist_ok=True)
    CACHE.write_text(json.dumps(cache, indent=0, sort_keys=True))


def main():
    """Audit experiments, in bounded batches, remembering what has been audited.

    `--full` audits everything; the default audits only scripts whose source hash is not in the cache (new or edited);
    `--max N` caps how many are audited in one invocation.  The cap exists because the honest total is far too slow for
    a gate — and an audit nobody runs protects nothing. Every run therefore makes progress and says how much
    is left, rather than either blocking for minutes or silently claiming full coverage.
    """
    argv = sys.argv[1:]
    only = None
    cap = None
    for i, a in enumerate(argv):
        if a == "--only" and i + 1 < len(argv):
            only = argv[i + 1]
        if a == "--max" and i + 1 < len(argv):
            cap = int(argv[i + 1])
    scripts = sorted(EXP.glob("*.py"))
    if not scripts:
        print("no experiment scripts found — check the path")
        return 1
    if only:
        scripts = [s for s in scripts if only in s.name]
    cache = {} if "--full" in argv else load_cache()
    todo = [s for s in scripts if "--full" in argv or digest(s) != cache.get(s.name)]
    pending = len(todo)
    if cap is not None:
        todo = todo[:cap]
    if not todo:
        print(f"all {len(scripts)} experiment scripts audited at their current content")
        return 0
    workers = max(1, min(6, (os.cpu_count() or 2) - 1))
    with futures.ThreadPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(audit, todo))
    failed = 0
    for s, (deterministic, problems) in zip(todo, results):
        if problems:
            failed += 1
            print(f"FAIL  {s.name}: " + "; ".join(problems))
        else:
            cache[s.name] = digest(s)
            print(f"ok    {s.name}")
    save_cache(cache)
    left = pending - len(todo)
    print(f"\n{len(todo) - failed}/{len(todo)} audited this run"
          + (f"; {left} still unaudited (raise --max or run --full)" if left else ""))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())