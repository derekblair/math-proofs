# Submitting session's clean rebuild (2026-11-30, ~12:44-12:47 PST)

- Sources:
  - the 40 `.lean` files of `lean/KGLow` (sha256 = `audit/HASHES.sha256`);
  - the 21 KGen files it imports (`lean/KGen`, byte-identical to PR #220's sources).
  - They were copied into an empty directory.
- Command: `python3 lean/replay_kgl.py --lean <lean v4.33.1> --mathlib-path "<pinned Mathlib LEAN_PATH>" --src <dir> --out <empty dir>
  --audit lean/audit/CheckAxioms.lean lean/audit/AuditTypes.lean --wrap "<memory-gated runner> 600"`.
  Each module ran in its own Lean process, one at a time, with `-j1 -M 1400 -s 65536 -DElab.async=false` and a `--setup` JSON.
- Results:
  - **61/61 modules rc 0.** The only Lean output was `#print axioms` info lines kept from the ported CCKP43 and LD3 files.
  - **61/61 `.olean` sha256 identical** to `audit/OLEAN_HASHES_build.sha256`.
  - **Axioms:** `lean/axioms.out` (verbatim) lists 32 declarations. Every one depends only on `[propext, Classical.choice, Quot.sound]`.
  - `AuditTypes.lean`: rc 0, no output.
  - **Memory:** peak VmHWM **924.0 MiB** (`KGLow.Woodall_VineMin`). Every module stayed under 1000 MiB; per-module figures are in
    `audit/vmhwm_submitter_rebuild.tsv`.
