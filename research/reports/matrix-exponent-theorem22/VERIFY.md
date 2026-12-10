# PR #294 — Lean and paper verification

Date: 2026-12-09. Exact Lean head: `d2ba8108a137a0a2fd3be6f31c44ffe964dd5bb8`.

**Lean: VERIFIED. Paper PDF: PRESENT in this worktree.** The paper was absent from the PR head. The exact pinned upstream PDF has now been added as a local, untracked artifact and verified against its Git blob. A local source rebuild was attempted and stopped at a missing TeX package. The delivered PDF is the existing upstream build; no local PDF-build success is claimed and no TeX package installation was performed.

This is a proof-and-artifact verification record under Derek's 2026-12-09 rule. There is no crossed-review gate. `REVIEW-294.md` records the earlier completed workflow and is not the current merge criterion.

## Fresh Lean build

The fresh compilation was completed in this worktree during this session, before the workflow change, at the same unchanged head. Initially `lean/.lake` did not exist. Only the authorized golden dependency cache was reused; no prior lane's project build artifacts were used. Source SHA-256 checks repeated after the new instruction confirm all 17 family files are byte-identical to the fresh build inputs (`lean/.lake/verify-294/proof-identity.json`). No redundant rebuild was substituted for that evidence.

Pins verified before building:

- Lean: `leanprover/lean4:v4.35.0`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679` in the Lake source, manifest and cached checkout.
- All nine cached dependency HEADs match their manifest revisions, with no tracked differences.
- Cache: `/home/derekblair/lean-cache/mathlib-56a00585/packages`, linked at `lean/.lake/packages`. No cache download or permission change.

Commands and observed results:

```sh
# From repository root:
bash lean/Mathproofs/MatrixExponent/verify.sh
# Exit 0: 17 strict module checks;
# AXIOM_AUDIT 1072 exported family declarations; standard axioms only

# From lean/, using the verifier's pin-checked local package overrides:
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
lake --no-cache --packages=.lake/matrix-exponent-packages.json build
# Exit 0: Build completed successfully (18318 jobs).
```

The default build produced **120 fresh project modules**: `Mathproofs` 101, `MathProofs` 13, `SeamC` 5 and `Main` 1. It includes all 17 MatrixExponent modules and no challenge modules. The family script independently recompiles all 17 modules into a fresh temporary object directory using `--trust=0 -DwarningAsError=true`.

Evidence:

- `lean/.lake/review-294/build.log`, `build.exit`, `build-summary.json`.
- `lean/.lake/review-294/verify.log`, `verify.exit`, `verification-summary.json`.
- `lean/.lake/review-294/dependency-cleanliness.json`.

The full build has ordinary module-system/deprecation/style warnings, zero error lines and zero `sorry` warnings. The stricter family replay passed with warnings treated as errors.

## Zero placeholders and standard axioms

Independent scans of all 17 submitted family sources and all 19 changed Lean files found **0** occurrences each of `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by` and `ofReduceBool`. The family scan was repeated after the new task instruction. This is a scoped proof claim, not a claim about deliberately unproved challenge/statement stubs elsewhere in the repository.

The fresh family audit checked **1,072 exported declarations**, including private helper names. Every dependency axiom belongs to `{propext, Classical.choice, Quot.sound}`; no custom axiom or `sorryAx` was present.

Independent command, from `lean/`, exit **0**:

```sh
lake --no-cache --packages=.lake/matrix-exponent-packages.json env lean \
  --trust=0 -DwarningAsError=true .lake/review-294/IndependentAxioms.lean
```

Actual headline output, with wrapping normalized:

```text
'Mathproofs.MatrixExponent.Network.eval_distinctNetwork' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.volume_distinctNetwork' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.distinctNetwork_upperBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same independent run checks six additional helper theorems, all standard-only. Its full `#print` of the headline supplies the explicit constant `93` and constructed network. Raw evidence: `lean/.lake/review-294/independent-axioms.log` and `.exit`; scan inventory: `lean/.lake/review-294/source-audit.json` and `lean/.lake/verify-294/proof-identity.json`.

## Paper PDF

**Path:** [research/reports/matrix-exponent-theorem22/source-paper/paper.pdf](research/reports/matrix-exponent-theorem22/source-paper/paper.pdf)

- Title: *The matrix multiplication exponent is nine fourths*; upstream author OpenAI, November 24, 2026.
- Source repository/commit: `openai/math@92b516ef8e2abf66c3db7aa31438d3010bc7956f`.
- Upstream path: `preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf`.
- Git blob: `d8fd1a42b9cc685eb564b49aca9e947dccce9fba`; local `git hash-object` matches exactly.
- SHA-256: `ddde9ab7755596c6f0210c148985f9761f2c291582e4d0a045987ad1766e5a01`.
- Size: **1,075,142 bytes**; **111 pages**; PDF 1.5; not encrypted, no JavaScript.
- `pdfinfo`, `pdftotext`, and a strict `pypdf` parse of all 111 pages succeeded. Rendered and visually inspected title page 1, relevant section pages 7–9 and final page 111; text, mathematics and pagination are legible. Evidence is under `lean/.lake/verify-294/pdf-render/` , `pdfinfo.txt`, and `pdf-validation.json`.

All 29 original TeX/BibTeX build files, the upstream README and Apache-2.0 license are retained alongside the PDF. All 31 source/README/license Git blobs match the pinned tree. Their provenance and hashes are in `source-paper/provenance.json` and `source-hashes.json`. No upstream mathematics was rewritten.

### Local build attempt

An existing bundled **Tectonic 0.17.0** was found and invoked from `source-paper/build/`:

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic \
  --only-cached --keep-logs --untrusted \
  --outdir /home/derekblair/projects/math/math-proofs/worktrees/math-review-294/lean/.lake/verify-294/pdf-build \
  main.tex
```

Exit **1**, before producing pages. Exact error:

```text
error: style:6: ! LaTeX Error: File `mathtools.sty' not found.
```

Logs: `lean/.lake/verify-294/pdf-build.log`, `pdf-build.exit`, `pdf-build/main.log`. Existing local caches and bundled runtimes were checked; no cached `mathtools`, `microtype`, TikZ/PGF bodies or full TeX bundle were found. Available Docker images contain no TeX build image. No missing package was installed or downloaded. The readable PDF above was instead retrieved from the exact pinned upstream commit and checked byte-for-byte against its advertised blob.

## Scope and handoff

The verified Lean theorem is **Part 1 only**: exact list-distinctness evaluation by a finite-slot network, with volume at most `93*(2*w*2^w)*w^2` for `w ≥ 1`, over every commutative semiring. The PDF is the complete original source paper. Including it does **not** mean the paper's full Theorem 2.2, Proposition 2.3, section-4 lower bound or exponent consequence has been proved in Lean.

The PDF/source directory and `VERIFY.md` are local untracked deliverables for Bossman to include. They are **not yet in the remote PR's exact head**; no commit, push, merge or GitHub comment was made. Lean sources and pins remain unchanged. The existing pinned PDF is the supplied artifact. A successful local source rebuild remains unavailable with the installed/cached dependencies; its exact failure is recorded above. Bossman must include the new PDF/source directory when preparing the merge, because the remote head currently lacks this paper.
