# Forward-fix build report — fix-mp-pr220

These measurements and recorded outputs were produced by the forward-fix lane on **bakkie**, on
2026-12-04 PST (2026-12-05 UTC). They are not the original submitter’s records or a new independent crossed review.
The source input is the unchanged 33 KGen modules and two audit files from
`3c746ac9fa6d8e3333ba82e6a403212740909988`. No Lean module, audit source, replay script or setup generator was edited.
The current committed files are bound by `audit/HASHES.sha256`.

## Environment and command

- Lean: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`; reused existing clean cached sources and dependency oleans.
- Host: bakkie; Linux 7.2.15-1-omarchy x86_64; Python 3.14.8.
- Dependency/source and transitive-import checks: `audit/rebuild/ENVIRONMENT.md`.
- `TMPDIR=/home/derekblair/projects/math-proofs-pr220-fix/.pr220-fix/tmp`; both output directories were absent before their runs.
- Sequential replay runs; 33 module compilation jobs and 2 audit jobs per run, one at a time.
  Lean flags: `-j1 -M 1400 -s 65536 -DElab.async=false`; no wrapper.

From the dossier root, the exact script invocation for each run was the following, with `N` set to 1 and then 2:

```bash
export TMPDIR=/home/derekblair/projects/math-proofs-pr220-fix/.pr220-fix/tmp
export PYTHONDONTWRITEBYTECODE=1
MLP=/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/Qq/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/.elan/toolchains/leanprover--lean4---v4.33.1/lib/lean
python3 lean/replay_kg.py --lean /home/derekblair/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean \
  --mathlib-path "$MLP" --src lean \
  --out /home/derekblair/projects/math-proofs-pr220-fix/.pr220-fix/replay-run$N \
  --audit lean/audit/CheckAxioms.lean lean/audit/AuditTypes.lean
```

The exact argument arrays, working directory, timestamps and exit codes are also preserved in each
`audit/rebuild/runN/invocation.json`. For another checkout, substitute its empty output paths and its pinned
Mathlib library paths; do not reuse the output directories above.

## Results

| Run | UTC start | UTC finish | Modules | Audits | Replay exit | Peak VmHWM MiB | Peak module |
|---|---|---|---:|---:|---:|---:|---|
| 1 | 2026-12-05T03:53:55.213581+00:00 | 2026-12-05T03:55:05.017671+00:00 | 33/33 | 2/2 | 0 | 1043.9 | KGen.SmallD_T0Bounds |
| 2 | 2026-12-05T03:55:05.017875+00:00 | 2026-12-05T03:56:13.262763+00:00 | 33/33 | 2/2 | 0 | 1044.2 | KGen.SmallD_T0Bounds |

- **Determinism:** all 33 `.olean` files are byte-identical between these two runs. The sorted manifest has SHA-256
  `31de7aca40915c2f33fe0ec404e247677942f48a8a3056003c080a23f6af6fb5`. It is independently computed from the new outputs, not copied from a prior report.
  Sorting the same relative filenames with `en_US.UTF-8` collation and omitting `./` reproduces the review’s exact
  aggregate `7301542534135dc15b58cafddd6f542653ed0a972c2bad5c7723bd85d9ae690d` in both runs. The matching
  alternate manifests and exact recipe are in `audit/rebuild/MANIFEST_COMPARISON.md`; only serialization differs.
- **Axiom audit:** 18/18 declarations depend exactly on `[propext, Classical.choice, Quot.sound]` in both runs;
  zero `sorryAx`. `lean/axioms.out` is a byte-for-byte copy of run 1’s `CheckAxioms.out`, and run 2 matches it.
- **Type audit:** `AuditTypes.lean` exit 0 in both runs, with zero bytes of output.
- **Kernel replay:** the installed v4.33.1 `leanchecker KGen.Main KGen.Sanity_HairyK KGen.StabilityUnique`
  against run 1 plus the same pinned Mathlib path exited 0. Exact command and stdout/stderr are in
  `audit/rebuild/leanchecker.json` and `audit/rebuild/leanchecker.out`.
- **Per-module evidence:** all 35 job results per run, including elapsed time and observed VmHWM, are in
  `audit/BUILD_PROGRESS.md` and `audit/vmhwm_submitter_rebuild.tsv`. The legacy TSV filename is retained to
  resolve the existing citation; its header explicitly identifies this forward-fix session.
- **Raw outputs:** both replay logs, console outputs, original VmHWM tables, both axiom outputs, empty type-audit
  outputs and separately generated olean manifests are committed under `audit/rebuild/run1/` and `audit/rebuild/run2/`.

VmHWM is sampled from `/proc/<pid>/status` by the unchanged replay script every 0.05 seconds and converted
from kernel KiB to MiB by dividing by 1024. These are observed per-process high-water measurements, not an
asserted portable memory ceiling. The historical README reports 944.3 MiB on the submitter host; the Neon review
reported 1022.5 / 1041.6 MiB on dominic. This lane’s measurements above show host/run variation and exceed 1000 MiB.

## Hash reproduction

Each olean manifest is sorted by path, relative to that run’s `olean/` directory, with the `./` prefix retained.
For example, from that directory:

```bash
find . -type f -name '*.olean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum
```

`audit/HASHES.sha256` covers every committed dossier file except itself, including all 41 original source/document
paths and the added evidence/tooling. Excluding only the manifest avoids a self-hash cycle. From the dossier root,
`sha256sum -c audit/HASHES.sha256` checks those exact committed bytes. Runtime setup files and compiled objects
remain outside the dossier; their checksums and raw build outputs are recorded above.

## Scope and remaining gate

No fresh Lean theorem tamper suite or comparator/export attempt was run by this fix lane. The previous review’s six rejected
tamper tests, its Q3 fallback limitation and its overall **FAIL** verdict are attributed in `audit/VERIFY_KG.md` and
preserved in `audit/REVIEW-MP220.md`. The port comparison and lexical scan are recorded below.
The five missing author documents are not reconstructed: dossier completeness and Check 9 remain blocked.


## Port and lexical checks

`python3 tools/check_port_diff.py` from the dossier root returned 0: 11 exact-origin comparisons,
17 individually hash-bound covered modules (16 direct ports plus the generalized sharpness file), and all 33
modules inventoried. Full raw diffs and their origin pins are in `audit/PORT_DIFF_LOG.md`; the captured command
output is `audit/rebuild/port-diff.out`. The checker also rejected 23 controlled in-memory negative cases,
including moving a newline between split modules while leaving their concatenation unchanged; results are in
`audit/rebuild/port-diff-tests.txt`. These are checker tests, not Lean theorem tamper tests.

The lexical scan of all 33 KGen modules plus both Lean audit files stripped nested block comments, line comments
and escaped double-quoted strings, then searched whole-word tokens. The counts were:

| Token | KGen (33 files) | Audits (2 files) |
|---|---:|---:|
| `sorry` | 0 | 0 |
| `admit` | 0 | 0 |
| `sorryAx` | 0 | 0 |
| `axiom` | 0 | 0 |
| `native_decide` | 0 | 0 |
| `ofReduceBool` | 0 | 0 |
| `implemented_by` | 0 | 0 |
| `unsafe` | 0 | 0 |

The complete file inventory and results are in `audit/rebuild/hygiene-results.json`. To reproduce the exact scan,
run the following Python code from the dossier root (the scanner used for this session is included verbatim as
functions below, with only the file-selection/output wrapper adapted for a portable command):

```python
from pathlib import Path
import re

def strip_comments_strings(text):
    """Blank nested block comments, line comments and escaped strings; keep lines."""
    chars = list(text)
    i = 0
    depth = 0
    state = "code"
    while i < len(text):
        pair = text[i:i + 2]
        ch = text[i]
        if depth:
            if pair == "/-":
                chars[i:i + 2] = "  "
                depth += 1
                i += 2
                continue
            if pair == "-/":
                chars[i:i + 2] = "  "
                depth -= 1
                i += 2
                continue
            if ch != "\n":
                chars[i] = " "
        elif state == "line":
            if ch == "\n":
                state = "code"
            else:
                chars[i] = " "
        elif state == "string":
            if ch == "\\" and i + 1 < len(text):
                chars[i] = " "
                if text[i + 1] != "\n":
                    chars[i + 1] = " "
                i += 2
                continue
            if ch == '"':
                state = "code"
            if ch != "\n":
                chars[i] = " "
        elif pair == "/-":
            chars[i:i + 2] = "  "
            depth = 1
            i += 2
            continue
        elif pair == "--":
            chars[i:i + 2] = "  "
            state = "line"
            i += 2
            continue
        elif ch == '"':
            chars[i] = " "
            state = "string"
        i += 1
    if depth or state == "string":
        raise ValueError("Unterminated comment or string")
    return "".join(chars)


files = sorted(Path("lean/KGen").rglob("*.lean")) + sorted(Path("lean/audit").glob("*.lean"))
assert len(files) == 35
tokens = ("sorry", "admit", "sorryAx", "axiom", "native_decide", "ofReduceBool", "implemented_by", "unsafe")
hits = []
for path in files:
    text = strip_comments_strings(path.read_text())
    for token in tokens:
        for match in re.finditer(r"\b" + re.escape(token) + r"\b", text):
            hits.append((str(path), text.count("\n", 0, match.start()) + 1, token))
print(hits)
assert not hits
```


## Cited-path inventory

The backticked file paths in README.md and audit/REBUILD_SUBMITTER.md were checked from the dossier root,
including the basename aliases PROOF_A1.md → proof/PROOF_A1.md and AuditTypes.lean → lean/audit/AuditTypes.lean.
All named files now resolve except exactly these five author documents:

- `proof/PROOF_A1.md`
- `proof/PLAN_KG.md`
- `proof/CRITIQUE_KG.md`
- `proof/PLAN_KG_ERRATA.md`
- `proof/KGEN.md`

The generic `proof/` citation is their absent parent directory. `<out>/CheckAxioms.out` is a runtime output
placeholder produced by replay, not an additional missing source artifact. Lean expressions, namespaces and
command arguments were distinguished from paths. The complete classified inventory is in
`audit/rebuild/path-results.json`. No other cited file dangles.
