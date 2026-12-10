# VERIFY-338 — clean Lean replay and preprint PDF

**Verdict: PASS at the verified-certificate + PDF bar, with explicitly PARTIAL formalization scope.** Both dossier Lean modules freshly compile under the repository pins, with warnings treated as errors; all 15 theorem declarations use only standard axioms; the five-page paper renders successfully. This verdict does **not** certify an end-to-end Lean proof of the bounded-outside-miss poset theorem. That theorem and its probabilistic/combinatorial bridges remain written mathematics, as the dossier already discloses. A full Lean proof of that larger theorem is not present.

Verification date: 2026-12-09. PR #338, head `fb6325487cfcad103445436074fad4ba53a91c9d`, supplied base `master`. The worktree remained at that detached head. No branch switch, commit, push, PR action, or comment was made. The explicit task brief authorizes this verification despite the workshop's general paused-programme policy.

## Inputs and exact scope

Read the repository README and the dossier's complete `README.md`, `TernaryScore.lean`, and `BoundedMissScore.lean`. There is no separate PROOF file in this dossier; its README contains the written proof.

The written sufficient criterion concerns a finite poset P and an antichain A of k distinct marks. For nonnegative integer budgets r,s, each outside vertex below some mark is incomparable to at most r marks; each outside vertex above some mark is incomparable to at most s marks. Vertices incomparable to all marks impose no condition, and miss sets may overlap arbitrarily. The budget is per outside vertex, not per mark.

- If r,s >= 1 and k >= 3(r+s)-1, some pair in A has comparison probability in [1/3,2/3] under uniform linear extensions.
- If r >= 1, s=0 and k >= 3r, the same conclusion holds.
- Dually, if r=0, s >= 1 and k >= 3s, it holds.
- If r=s=0, every existing pair of distinct marks has comparison probability 1/2. Existence of a pair requires k >= 2; the paper states this explicitly.

This is a restricted sufficient criterion, not the unrestricted 1/3–2/3 conjecture and not a priority claim.

For the formal score statements, categories are E,C,L and their signs are:

| Left / right | E | C | L |
|---|---:|---:|---:|
| E | 1 | 1 | 1 |
| C | -1 | 0 | 1 |
| L | -1 | -1 | 1 |

Let a(c) count the letters different from C. For a word c of length n >= 3, W2(c) is the sum of adjacent signs with first and last edge weight 1 and every internal edge weight 2. For n >= 2, W1(c) has first edge weight 1 and every remaining edge weight 2. Empty sums are zero.

| Main declaration | Exact exported conclusion and hypotheses |
|---|---|
| `TernaryScore.unrestricted_score_bound` | W2(c) <= 2a(c), for every word of length at least 3. |
| `TernaryScore.two_score_bound` | W2(c) <= 2a(c)-2, for words of length at least 3 containing both E and L. |
| `TernaryScore.early_score_bound` | W1(c) <= 2a(c)-1, for words of length at least 2 containing E and no L. |
| `TernaryScore.inner_eq` | For any category x and list ys, `innerCost x ys = 2 * countActive ys - innerScore x ys`. |
| `BoundedMissScore.mixture_contradiction` | For arbitrary finite types Ω,I with I nonempty, real masses m(x)>=0, weights w(i)>0, real scores q(x,i), and real B: pointwise Σ_i w(i)q(x,i)<=B, B<=Σ_i w(i)/3, and all strict margins Σ_x m(x)/3 < Σ_x m(x)q(x,i) imply False. No normalization of m is assumed. |
| `BoundedMissScore.two_sided_threshold` | For any integers k,r,s: 3(r+s)-1 <= k implies 3(2(r+s)-2) <= 2k-4. |
| `BoundedMissScore.one_sided_threshold` | For any integers k,r: 3r <= k implies 3(2r-1) <= 2k-3. |

Eight supporting theorems in `TernaryScore` establish the finite-potential initial, transition, terminal, and list-induction inequalities: `initial`, `step`, `terminal`, `early_terminal`, `propagate`, `two_defect_ge`, `early_defect_ge`, and `terminal_nonnegative`. All 15 declarations, including these helpers, were audited below.

## Toolchain, cache, and clean state

The authoritative checked-in pin is `lean/lean-toolchain`: `leanprover/lean4:v4.35.0`. The installed executable reports:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

Both `lean/lakefile.lean` and `lean/lake-manifest.json` pin Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dossier README line 29, root README, and Lean README still refer to Lean 4.34.1 and an older Mathlib revision. Those descriptions were not used as the current pin, and no older-environment replay is claimed here. This documentation discrepancy is disclosed in the paper; original files were preserved.

Existing cached dependencies were read from `/home/derekblair/projects/math/math-proofs/lean/.lake/packages/`. All nine package checkout HEADs matched this worktree's manifest. Mathlib's checkout also had empty `git status --porcelain=v1`. No Mathlib rebuild, cache download, toolchain download, or installation occurred. `Cli` has no built library directory in that cache; it is a Lake-side dependency not needed by these successful direct Lean imports. An initial preparatory assertion that every package had a built library directory exited 1 for `Cli`; the corrected preparation checked every source revision and included only existing library directories, exiting 0. No proof build failed.

The task worktree initially had no `.lake` directory and no dossier-generated object files. Before either compilation, this exact cleanup loop checked and removed any matching stale local artifacts (none existed):

```python
removed = []
for base in [dossier, out]:
    for pattern in ['*.olean', '*.olean.private', '*.olean.server', '*.ilean', '*.ir']:
        for file in base.rglob(pattern):
            if file.name.startswith(('TernaryScore.', 'BoundedMissScore.', 'AxiomAudit.')):
                removed.append(str(file))
                file.unlink()
```

Here `dossier` is this report's directory and `out` is `/tmp/math-verify-338-evidence`. Both dossier files were then compiled directly from their original sources to fresh `.olean` outputs in that temporary directory. The preparation exited 0 and recorded `removed: []`. Cached Mathlib objects were preserved.

The build working directory was:

```
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-338
```

The exact LEAN_PATH for both builds was:

```sh
export LEAN_PATH=/home/derekblair/projects/math/math-proofs/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/batteries/.lake/build/lib/lean
```

## Fresh build commands and outputs

### BoundedMissScore.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-338/research/reports/2026-12-08-bounded-outside-misses -o /tmp/math-verify-338-evidence/BoundedMissScore.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-338/research/reports/2026-12-08-bounded-outside-misses/BoundedMissScore.lean
```

Exit code: **0**. Full compiler output:

```text
'BoundedMissScore.mixture_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'BoundedMissScore.two_sided_threshold' depends on axioms: [propext, Quot.sound]
'BoundedMissScore.one_sided_threshold' depends on axioms: [propext, Quot.sound]
```

### TernaryScore.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --trust=0 -DwarningAsError=true --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-338/research/reports/2026-12-08-bounded-outside-misses -o /tmp/math-verify-338-evidence/TernaryScore.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-338/research/reports/2026-12-08-bounded-outside-misses/TernaryScore.lean
```

Exit code: **0**. Full compiler output:

```text
'TernaryScore.inner_eq' depends on axioms: [propext]
'TernaryScore.two_score_bound' depends on axioms: [propext, Quot.sound]
'TernaryScore.early_score_bound' depends on axioms: [propext, Quot.sound]
'TernaryScore.unrestricted_score_bound' depends on axioms: [propext, Quot.sound]
'TernaryScore.initial' depends on axioms: [propext]
'TernaryScore.step' depends on axioms: [propext]
'TernaryScore.terminal' depends on axioms: [propext]
'TernaryScore.propagate' depends on axioms: [propext, Quot.sound]
'TernaryScore.two_defect_ge' depends on axioms: [propext, Quot.sound]
'TernaryScore.early_defect_ge' depends on axioms: [propext, Quot.sound]
```

There were zero compiler warnings or errors in either build. The original source hashes were:

- `BoundedMissScore.lean`: `9cb73d2c2dc4211eb732bb554cdd4bcc614c96c38344f658909defadfe13c5ed`
- `TernaryScore.lean`: `e229b470c184385799b03207ca83bf37cc572e9c88b81e7f299e7ca120cee1ba`

## Forbidden-source scan

Exact command:

```sh
rg -n '\b(sorry|admit|native_decide|axiom)\b' /home/derekblair/projects/math/math-proofs/worktrees/math-verify-338/research/reports/2026-12-08-bounded-outside-misses -g '*.lean'
```

Exit code: **1** (ripgrep's normal no-match result). Full output: empty. Counts in dossier Lean sources: `sorry = 0`, `admit = 0`, `native_decide = 0`, `axiom = 0`. The source files do contain `#print axioms` commands; these are inspection commands, not axiom declarations. Strict builds also produced no sorry warnings. No forbidden hit exists to report as file:line.

## Complete axiom audit

The following temporary driver imported the freshly emitted dossier objects and printed all 15 theorem dependencies, including `early_terminal` and `terminal_nonnegative`, which the original files' print lists omitted:

```lean
import BoundedMissScore
import TernaryScore

#print axioms BoundedMissScore.mixture_contradiction
#print axioms BoundedMissScore.two_sided_threshold
#print axioms BoundedMissScore.one_sided_threshold
#print axioms TernaryScore.initial
#print axioms TernaryScore.step
#print axioms TernaryScore.terminal
#print axioms TernaryScore.early_terminal
#print axioms TernaryScore.propagate
#print axioms TernaryScore.two_defect_ge
#print axioms TernaryScore.early_defect_ge
#print axioms TernaryScore.inner_eq
#print axioms TernaryScore.two_score_bound
#print axioms TernaryScore.early_score_bound
#print axioms TernaryScore.terminal_nonnegative
#print axioms TernaryScore.unrestricted_score_bound
```

For this command alone, LEAN_PATH was prefixed with `/tmp/math-verify-338-evidence:` before the dependency path above. Exact command:

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --trust=0 -DwarningAsError=true /tmp/math-verify-338-evidence/AxiomAudit.lean
```

Exit code: **0**. Full output:

```text
'BoundedMissScore.mixture_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'BoundedMissScore.two_sided_threshold' depends on axioms: [propext, Quot.sound]
'BoundedMissScore.one_sided_threshold' depends on axioms: [propext, Quot.sound]
'TernaryScore.initial' depends on axioms: [propext]
'TernaryScore.step' depends on axioms: [propext]
'TernaryScore.terminal' depends on axioms: [propext]
'TernaryScore.early_terminal' depends on axioms: [propext]
'TernaryScore.propagate' depends on axioms: [propext, Quot.sound]
'TernaryScore.two_defect_ge' depends on axioms: [propext, Quot.sound]
'TernaryScore.early_defect_ge' depends on axioms: [propext, Quot.sound]
'TernaryScore.inner_eq' depends on axioms: [propext]
'TernaryScore.two_score_bound' depends on axioms: [propext, Quot.sound]
'TernaryScore.early_score_bound' depends on axioms: [propext, Quot.sound]
'TernaryScore.terminal_nonnegative' depends on axioms: [propext]
'TernaryScore.unrestricted_score_bound' depends on axioms: [propext, Quot.sound]
```

The dependency union is exactly `{propext, Classical.choice, Quot.sound}`. No custom axiom or `sorryAx` appears.

## Statement fidelity

The formal statements match the README's advertised certificate scope. There is no silently weakened poset theorem: there is **no poset theorem in these Lean files at all**, and the README explicitly says so. The paper preserves that boundary in its abstract, theorem label, and verification section.

The words are unbounded in length, but the two-sided statements represent `x,y,mid,z` and therefore require length >= 3; the one-sided statement represents `x,y,tail` and requires length >= 2. The application gives k >= 5 or k >= 3, so these lower limits introduce no gap there. “Arbitrary-length” must be read with these admissible lower bounds, not as covering empty words or every small length.

The occurrence hypotheses really express E/L presence and absence. The potential-table default value 99 handles unused Boolean/category states; it is an explicit integer, not an assumption or an axiom, and its finite cases are kernel checked. No mathematical condition was found that trivializes the intended application.

The mixture lemma is homogeneous: no mass normalization is needed. If Ω is empty or total mass is zero, its strict-margin hypotheses are impossible. This is an appropriate edge case of an impossibility theorem, not a vacuity in the intended probability-distribution application. Nonempty I and strictly positive weights are explicit and satisfied by the adjacent-edge application. The threshold lemmas are valid over all integers; positivity is supplied separately in the written criterion.

The following steps remain written, not Lean verified: conditioning on the outside order and ordered early/late lists; the release/deadline counting and common-slot interval; central exchangeability (including R=S); transitivity of the >2/3 majority tournament; domination of conditional margins by category scores; instantiation of lengths/counts/weights and integer-to-real arithmetic; assembling the mixture contradiction into the poset theorem; the reversed one-sided case; and zero-budget exchangeability.

A separate read-only mathematical audit found the written argument and paper consistent with the source. In particular, k>r+s forces a mark with both extremal endpoints, proving R<=S; central labels can be permuted in the common interval; and the one-empty-list bound uses `2 max(r,s) <= 2(r+s)-2` when both budgets are positive. This supplementary inspection is not being used as a PR review gate or as a replacement for the actual compiler runs.

## Paper build and rendered artifact

The paper is titled “Bounded Outside Misses and Balanced Antichain Pairs”, author **Derek Blair**. It contains the exact restricted written theorem, explicit score and mixture statements, a faithful proof outline, the formalization boundary, and the fresh verification results. The three background references cited in the dossier are included; their metadata was checked at the [Olson–Sagan arXiv page](https://arxiv.org/abs/1706.04985), [Aires arXiv page](https://arxiv.org/abs/2609.30895), and [Chan–Pak publisher page](https://ems.press/journals/emss/articles/14298658). This is not an exhaustive prior-art search and establishes no novelty.

The home-local `tectonic` symlink points to a missing old desktop binary. An existing Codex-runtime Tectonic 0.17.0 executable was located and used instead. All TeX resources came from the existing cache (`--only-cached`); no installation or download was performed.

Exact compile command (same command for each typography iteration):

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --untrusted --keep-logs --outdir /tmp/math-verify-338-evidence /home/derekblair/projects/math/math-proofs/worktrees/math-verify-338/research/reports/2026-12-08-bounded-outside-misses/paper.tex
```

Compilation history: attempt 1 exited **1** because the default Latin Modern OpenType title font was missing; attempt 2 exited **1** because the Computer Modern `cmr17` metric was missing. Existing Latin Modern Type 1 fonts were then selected with `lmodern` and T1 encoding. Attempts 3 and 4 exited **0** but reported long-name line overflows, which were corrected. The final attempt exited **0** and its final TeX log has **zero overfull/underfull boxes, missing-character messages, LaTeX font warnings, or unresolved-reference warnings**. The final stdout still contains 90 host Fontconfig configuration warnings about existing system font configuration; these are not Lean warnings or document-layout warnings. They did not prevent compilation, embedding, extraction, or rendering.

The final PDF was copied without modification from `/tmp/math-verify-338-evidence/paper.pdf` into the dossier using `shutil.copyfile`. The paper source is `paper.tex` beside it. Final artifact:

- Path: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-338/research/reports/2026-12-08-bounded-outside-misses/paper.pdf`
- Page count: **5** (US Letter).
- File size: **64078 bytes**.
- SHA-256: `e6d3da5e7d88784a2a4f8817db75e150682a47f3f183715306dcc0e4f43236a1`.

Inspection commands:

```sh
pdftoppm -scale-to 1400 -png research/reports/2026-12-08-bounded-outside-misses/paper.pdf /tmp/math-verify-338-evidence/page
pdfinfo research/reports/2026-12-08-bounded-outside-misses/paper.pdf
pdftotext -layout research/reports/2026-12-08-bounded-outside-misses/paper.pdf /tmp/math-verify-338-evidence/paper.txt
```

All exited **0**. All five PNG pages were visually inspected: title, author, mathematical signs, score matrix, inequalities, scope text, page numbers, and references are visible with no clipping or overlap. Text extraction also succeeded. The page-five references occupy only part of the page; this is intentional normal preprint pagination.

Full `pdfinfo` output:

```text
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 14:02:33 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           5
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       64078 bytes
Optimized:       no
PDF version:     1.5
```

## Disk and final file state

Disk free space before the proof builds was **1,492,679,282,688 bytes**; the final check measured **1492636057600 bytes**. Both are far above the 100 GB stop floor. No build was allowed below the conservative preparatory guard of 110,000,000,000 bytes.

Exactly these deliverables were added, all uncommitted:

1. `research/reports/2026-12-08-bounded-outside-misses/paper.tex`
2. `research/reports/2026-12-08-bounded-outside-misses/paper.pdf`
3. `research/reports/2026-12-08-bounded-outside-misses/VERIFY-338.md`

No existing tracked file was modified; `git diff --exit-code` returned 0. Original Lean sources, README, pins, and frozen dossiers were preserved. Temporary drivers, objects, build records, TeX logs, extracted text, and page renders are confined to `/tmp/math-verify-338-evidence/`. This report embeds the essential commands and evidence so the verdict does not depend on retaining those temporary files. The orchestrator owns any later commit, push, or merge.
