# PR #317: proof and PDF verification

**Proof: VERIFIED. Paper PDF: BUILT AND PRESENT IN THIS WORKTREE.**

This is the proof-plus-PDF receipt requested by Derek on 2026-12-09. It supersedes the earlier crossed-review merge gate. No further PR review gate or Comparator run was performed for this task. `REVIEW-317.md` remains a historical record, not a current gate.

Verified proof head: `df5f02113420607c88185e4f8d4ebd04685d226b`.

## Paper PDF

**PDF path:** [research/poset-coupled-suffix-peter/paper.pdf](research/poset-coupled-suffix-peter/paper.pdf)

Absolute path:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-review-317/research/poset-coupled-suffix-peter/paper.pdf
```

The frozen PR head had no paper PDF or paper source for this result: its four added files were the Lean module, dossier README, replay script and hash manifest. The missing paper was prepared from the existing dossier and formalization, then built in this worktree. It is **new and uncommitted**, together with its source and build script; it is not claimed to be present in the remote PR commit. The PDF and source are available for Bossman to include before merging.

- Title: *Fixed exterior order: exact truncation and shared weights*.
- PDF: 3 A4 pages, PDF 1.7, 179,607 bytes, unencrypted, no JavaScript.
- Editable source: [paper.html](research/poset-coupled-suffix-peter/paper.html).
- Rebuild script: [build-paper.sh](research/poset-coupled-suffix-peter/build-paper.sh).
- All three rendered pages were visually inspected: readable text and mathematical symbols, no clipping, overlap, missing glyphs or extra blank pages.
- The paper describes the proved fiber bijection and list-count identity. It explicitly distinguishes the additional global actual-extension enumeration assembly; no broader theorem is attributed to this Lean module.

Build command from the worktree root, **exit 0**:

```sh
bash research/poset-coupled-suffix-peter/build-paper.sh
```

The script uses the installed LibreOffice 26.8.3.1 with a task-local profile:

```sh
libreoffice \
  -env:UserInstallation=file:///home/derekblair/projects/math/math-proofs/worktrees/math-review-317/.verify-317/libreoffice-profile \
  --headless --nologo --norestore \
  --convert-to pdf:writer_pdf_Export \
  --outdir /home/derekblair/projects/math/math-proofs/worktrees/math-review-317/research/poset-coupled-suffix-peter \
  /home/derekblair/projects/math/math-proofs/worktrees/math-review-317/research/poset-coupled-suffix-peter/paper.html
```

The documented Tectonic symlink and bundled executable were absent; the application's detection script also reported no available Tectonic. The already installed LibreOffice supplied the build without any installation or change to the normal application profile. Build output: [.verify-317/pdf-build.log](.verify-317/pdf-build.log).

PDF validation commands, each **exit 0**:

```sh
pdfinfo research/poset-coupled-suffix-peter/paper.pdf
pdftotext -layout research/poset-coupled-suffix-peter/paper.pdf .verify-317/paper-text.txt
pdftoppm -r 100 -png research/poset-coupled-suffix-peter/paper.pdf .verify-317/pdf-preview/page
```

PDF metadata: [.verify-317/pdfinfo.log](.verify-317/pdfinfo.log). Extracted text: [.verify-317/paper-text.txt](.verify-317/paper-text.txt).

## Fresh proof build

- Proof: `lean/MathProofs/PosetCoupledSuffix.lean`.
- Toolchain: `leanprover/lean4:v4.35.0`.
- Compiler: `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- Mathlib pin in the lakefile and manifest, matching the existing golden cache: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- The proof imports `Std` only. It was compiled directly with the pinned compiler, avoiding Lake's previously observed attempt to rewrite the read-only cache's Git URL.
- Fresh isolated output root: `.verify-317/build`. **0 oleans before; 1 PR module olean after**. No previous review olean was reused.
- Fresh compilation **exit 0**, zero warnings. The axiom audit imported this newly generated module, **exit 0**.

Environment overrides for both Lean commands:

```text
LEAN_SYSROOT=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0
LEAN_PATH=/home/derekblair/projects/math/math-proofs/worktrees/math-review-317/.verify-317/build
ELAN_AUTO_INSTALL=0
```

Exact build command, run from `lean/`:

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  -o /home/derekblair/projects/math/math-proofs/worktrees/math-review-317/.verify-317/build/MathProofs/PosetCoupledSuffix.olean \
  MathProofs/PosetCoupledSuffix.lean
```

Exact axiom-audit command, also run from `lean/`:

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  /home/derekblair/projects/math/math-proofs/worktrees/math-review-317/.verify-317/Axioms317.lean
```

The harness contains an import of the fresh solution and 16 `#print axioms` commands; no proof placeholders. Detailed commands, exit codes, version/pin checks and timings are in [.verify-317/proof-commands.json](.verify-317/proof-commands.json) and [.verify-317/proof-evidence.md](.verify-317/proof-evidence.md). Fresh compiler output: [.verify-317/fresh-build.log](.verify-317/fresh-build.log).

## Zero-sorry and axiom evidence

Whole-file scans of the sole PR proof module:

| Exact `rg -n` pattern | Matches | Exit |
| --- | ---: | ---: |
| `\bsorry\b\|\bsorryAx\b` (regex alternation) | 0 | 1 |
| `\badmit\b` | 0 | 1 |
| `\bnative_decide\b` | 0 | 1 |
| `\baxiom\b` | 0 | 1 |

Here `rg` exit 1 means no matches, the expected outcome. Exact command arguments are preserved in `proof-commands.json`. The compiler emitted no sorry warnings.

Complete fresh `#print axioms` output for all **16 public theorems**, from [.verify-317/all-headline-axioms.log](.verify-317/all-headline-axioms.log):

```text
'Peter.CoupledSuffix.split_join' depends on axioms: [propext]
'Peter.CoupledSuffix.split_outside_first' depends on axioms: [propext]
'Peter.CoupledSuffix.split_outside_second' depends on axioms: [propext]
'Peter.CoupledSuffix.split_only_outside_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.CoupledSuffix.exact_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.CoupledSuffix.truncate_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.CoupledSuffix.preserve_interior_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.CoupledSuffix.budget_from_degree' depends on axioms: [propext, Quot.sound]
'Peter.CoupledSuffix.legal_split_prefix' depends on axioms: [propext, Quot.sound]
'Peter.CoupledSuffix.reconstruct_legal' depends on axioms: [propext, Quot.sound]
'Peter.CoupledSuffix.reconstruct_interior' depends on axioms: [propext]
'Peter.CoupledSuffix.uncut_after_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.CoupledSuffix.cut_after_uncut' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.CoupledSuffix.preserve_fiber_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.CoupledSuffix.preserve_fiber_statistic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.CoupledSuffix.grouped_fiber_count' depends on axioms: [propext, Quot.sound]
```

All axiom sets are subsets of `{propext, Classical.choice, Quot.sound}`. No custom axiom or `sorryAx` appears.

## Artifact identity and handoff

SHA-256:

```text
d345553b02d59c577265ecbe0651fa9333887d808ae8882a6385640720dcfc97  lean/MathProofs/PosetCoupledSuffix.lean
97f0ce495237197a7d15672d21894a8a42a415f3992416f2b0c31985c7058494  .verify-317/build/MathProofs/PosetCoupledSuffix.olean
e0d3c62163cc5891f5c93e892e62565e37e753327ca010e6ae707d8da0c67b28  research/poset-coupled-suffix-peter/paper.pdf
7b94cc8027850fe8c544788a37bc681dd8bfe4d62a56cd8cfa073e6620284d65  research/poset-coupled-suffix-peter/paper.html
2b1c0fb71132a0cd88c51c63ff591fb130304e6183cdf4b5697d733a0303ba1a  research/poset-coupled-suffix-peter/build-paper.sh
```

The exact proof head and tracked proof/pin files remain unchanged. The new deliverables are this `VERIFY.md`, the paper PDF, its HTML source, and its rebuild script; `.verify-317/` holds local evidence. No commit, push, merge, GitHub comment, installation, shared-cache permission change, or other tmux-session action was performed. `/home` remained about 1.49 TB free, above the 100 GB floor.
