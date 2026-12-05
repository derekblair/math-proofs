# Submitting session's clean rebuild (2026-11-30, 08:15-08:25 PST)

**Historical record:** The original outputs cited below were absent from the reviewed commit and could not be recovered.
The restored manifests, `lean/axioms.out` and `audit/vmhwm_submitter_rebuild.tsv` come from the forward-fix lane
`fix-mp-pr220` on bakkie (2026-12-04 PST), documented in `audit/BUILD_REPORT.md`. They do not authenticate the original
session's hash or memory claims. Its verifier/critique session identities remain unknown.

- Sources: the 33 `.lean` files of `lean/KGen` copied into an empty directory. Their sha256 values match `audit/HASHES.sha256`.
- Command: `python3 lean/replay_kg.py --lean <lean v4.33.1> --mathlib-path "<pinned Mathlib LEAN_PATH>" --src <dir> --out <empty dir>
  --audit lean/audit/CheckAxioms.lean lean/audit/AuditTypes.lean --wrap "<memory-gated runner> 600"`
  - Each Lean process ran one at a time with `-j1 -M 1400 -s 65536 -DElab.async=false`.
  - Each module got a `--setup` JSON from `lean/gen_setup.py`.
- Results:
  - **33/33 modules rc 0.** The only Lean output was `#print axioms` info lines kept from the ported CCKP43 and LD3 files.
  - **33/33 `.olean` sha256 identical** to `audit/OLEAN_HASHES_build.sha256` (the build's cold replay).
  - **Axioms:** `lean/audit/CheckAxioms.lean` output is verbatim in `lean/axioms.out`. All 18 listed declarations depend only on
    `[propext, Classical.choice, Quot.sound]`.
  - `AuditTypes.lean` (signature and instantiation checks, no `open Classical`): rc 0, no output.
  - **Memory:** the peak VmHWM was **944.3 MiB** (`KGen.SmallD_T0Bounds`). Every module was under 1000 MiB.
    Per-module figures are in `audit/vmhwm_submitter_rebuild.tsv`.
