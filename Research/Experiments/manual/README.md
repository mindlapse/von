# Manual experiments

Scripts here are **not audited**.  `Scripts/experiments-audit.py` globs `Research/Experiments/*.py`
non-recursively, so anything in this subdirectory is outside the suite by construction — no
exemption list, no special-case code.

They are kept because their questions are still interesting and their code still runs; they are
here because the audit requires a script to finish twice inside its timeout, and these do not:

| script | why it is manual |
| --- | --- |
| `von-e-150.py` | random poset search with a recursive determinant; exceeds the audit timeout per run |
| `von-e-195.py` | rank-stratum enumeration; the OOM killer ends it (exit -9) at the stratum size it attempts |

Run one deliberately:

    python3 Research/Experiments/manual/von-e-150.py

Their JSON artefacts, if produced, land beside the script (in this directory).  Making either fast
enough to audit means bounding the work: an iterative or fraction-free determinant and a documented
sample cap for 150, a bounded stratum construction for 195.
