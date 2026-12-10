# Verification of PR #339

**Verdict: PASS — six Lean checkpoints freshly verified and paper PDF built and rendered.**

This PASS applies only to the dossier's explicitly declared formal scope: six arithmetic/local Lean checkpoints plus a rendered preprint. The strict rainbow-matching graph theorem and the conditional poset corollaries are not formalized in this dossier. If the intended bar were an end-to-end Lean proof of either larger claim, that stronger bar is NOT established by this dossier.

## Identity and scope

- Date: 2026-12-09.
- Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-339`.
- Verified head: `b9854f4436eb88340003e766f79924d0522c73d6` (the requested `b9854f44`).
- Dossier: `research/reports/2026-12-08-rainbow-near-width/`.
- Source inventory: exactly one Lean file, `RainbowNearWidth.lean`, containing six theorem declarations and six `#print axioms` commands. There is no `PROOF` file; the proof narrative is in `README.md`.
- Source SHA-256: `923ce78e63e04384185bc3554674707a988e2a5883719d0438f4f6bd9019e302`, matching the README.
- Initial worktree status was clean. No source statement or proof was changed.

The informal graph claim is: if a finite simple graph has at least one edge, maximum degree at most four, a proper edge coloring, and at most two edges per color, then its maximum rainbow-matching size m satisfies |E(G)| ≤ 7m−1.

The conditional poset claim is: on the preceding signed-sunflower, pair-shuffle, padding and common-core premises, a finite poset has a balanced pair if its incomparability maximum degree D and width w satisfy either D ≥ 73 and w ≥ D−2, or D ≥ 1212 and w ≥ D−3. A balanced pair has each relative order in at least one third of the uniform linear extensions. The argument gives no-balanced-pair mark caps 70 and 1208 for outside-miss budgets three and four, respectively. It does not settle the 1/3–2/3 conjecture.

These are written mathematical claims. **The fresh Lean build establishes only the six statements listed next.** It does not certify the graph model, matching maximality/exchanges, signed-set construction, Brooks's theorem, inherited balance criteria, or their assembly into the poset conclusions. This matches the explicit scope disclosure in README line 24.

## Exact formal statements and fidelity

All variables below are natural numbers and all declarations are in `SignedWidthRainbow`.

| Declaration | Exact mathematical content | Fidelity and limitation |
| --- | --- | --- |
| `count_bound` (lines 5–8) | If old ≤ 2m, 2 inside + crossing ≤ 6m, crossing ≤ 4m, then old + inside + crossing ≤ 7m. | Matches the arithmetic counting step, README line 9. It assumes the three counting inequalities and proves the weak bound, not ≤ 7m−1. No graph is quantified over. |
| `saturation` (lines 10–13) | Under the preceding three inequalities and old + inside + crossing = 7m, conclude old = 2m ∧ 2 inside + crossing = 6m ∧ crossing = 4m. | Matches numerical saturation, README line 11. It does not exclude equality or prove endpoint degrees or old-mate locations. |
| `two_by_two` (lines 16–21) | If y₀ ≠ y₁, c₀ ≠ c₁, d₀ ≠ d₁ and xᵢ = yⱼ ∨ cᵢ = dⱼ for each i,j ∈ {0,1}, then (x₀ = y₀ ∧ x₁ = y₁ ∧ c₀ = d₁ ∧ c₁ = d₀) ∨ (x₀ = y₁ ∧ x₁ = y₀ ∧ c₀ = d₀ ∧ c₁ = d₁). | Matches the local swapped-endpoint/color pattern, README line 11. It does not construct a graph exchange. The omitted x₀ ≠ x₁ assumption follows from the conclusion and y₀ ≠ y₁, so this is slightly stronger than the application. |
| `three_by_one_impossible` (lines 23–27) | If x₀,x₁,x₂ are pairwise distinct, c₀,c₁,c₂ are pairwise distinct, and xᵢ = y ∨ cᵢ = d for all three i, then False. | Matches the impossible 3+1 crossing pattern, README line 11. Joint inconsistency is the intended assertion, not accidental vacuity. |
| `new_caps` (lines 29–35) | 7·4−1 = 27 ∧ 2·8+2·27 = 70 ∧ 2(4(8−1)) = 56 ∧ 4(3(27−1)+(8−1)) = 340 ∧ 4(4(27−1)) = 416 ∧ 2·56+2·340+416 = 1208. | Exactly the numerical evaluations in README lines 15–17. These closed identities do not assert the graph/poset caps themselves. Natural subtraction is harmless for these constants. Ordinary `decide` is used, not native evaluation. |
| `degree_translation` (lines 37–39) | (73 ≤ D → D ≤ w+2 → 71 ≤ w) ∧ (1212 ≤ D → D ≤ w+3 → 1209 ≤ w). | Matches the degree-to-width arithmetic, README lines 3 and 19. It does not assert outside-miss budgets or existence of a balanced pair. |

No hidden assumption of the desired conclusion or accidental contradiction was found. In particular, m=1, old=2, inside=1, crossing=4 satisfies the saturation premises; x₀=y₀=0, x₁=y₁=1, c₀=d₁=2, c₁=d₀=3 satisfies the two-by-two premises. The degree premises are feasible at (D,w)=(73,71) and (1212,1209). The three-by-one lemma intentionally rules out its specified impossible pattern.

The prose exchange argument is coherent: saturation forces two crossing edges per endpoint of each matching edge; the local pattern forces a shared exterior pair x,y with swapped colors; exchanges force the old mate to be xy; overlapping exterior pairs violate the degree cap; then x has degree three but becomes an endpoint of a maximum matching, where equality would require degree four. None of these global graph steps is encoded by the six local Lean statements.

For the conditional poset application, the shape (2,1) graph has maximum rainbow-matching size at most four under the inherited sunflower criterion, hence at most 27 edges when nonempty (the empty family satisfies the cap immediately). The four-budget degree caps are 28, 85, 104; their independence caps are 2, 4, 4. The clique exclusion plus Brooks refinement gives 56, 340, 416 and total 1208. This is a written, conditional derivation rather than a formal result here.

**Wording clarification:** README line 7 says “nonempty graph.” The strict integer bound requires E(G) ≠ ∅, not merely V(G) ≠ ∅. A one-vertex edgeless graph would otherwise give 0 ≤ −1. The paper states “at least one edge” explicitly. The source README is preserved.

## Toolchain, clean state and fresh build

The actual repository pin is `lean/lean-toolchain = leanprover/lean4:v4.35.0`. `lean/lakefile.lean` and `lean/lake-manifest.json` both pin Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

README line 25 instead names Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Those describe the dossier's older replay environment, not the current repository pins. The main verification explicitly selected 4.35.0. A separate replay explicitly selected the already installed 4.34.1 to check the README claim too. Both passed. There is no local `lean-toolchain` file in the dossier, so an unqualified `lean` there must not be assumed to select the repository's `lean/` pin.

This module imports only `Lean.Elab.Tactic.Omega`. No Mathlib module, cache download, Mathlib rebuild, Lake dependency update or installation was needed or performed.

Before the main build, the following exact cleanup logic ran in the repository root inside a Python wrapper (exit 0); `root = Path.cwd()` and `sources` was the complete sorted dossier `*.lean` inventory. It enumerated and removed only artifacts named for the dossier source modules, retaining the Lean sources and all dependency caches:

```python
inventory=[]
for source in sources:
    for suffix in ['.olean','.olean.private','.olean.server','.ilean']:
        for stale in root.rglob(source.stem+suffix):
            if '.git' not in stale.parts:
                inventory.append(str(stale))
                stale.unlink()
```

The removal inventory was `[]`: no stale dossier module artifacts existed. The fresh main build explicitly emitted `/tmp/math-verify-339/RainbowNearWidth.olean`. The secondary replay elaborated the unchanged source again without consuming that output. All log and transient artifact paths are under `/tmp/math-verify-339/`.

The build-volume free space was 1,493,736,841,216 bytes at preflight and 1,493,722,091,520 bytes after both Lean runs, comfortably above the 100 GB stop floor. The wrapper also asserted free space > 110,000,000,000 bytes immediately before compiling. `/tmp` is a separate tmpfs; it had 33,377,488,896 bytes free at preflight and received only small evidence/output files.

All commands below ran from:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-339/research/reports/2026-12-08-rainbow-near-width
```

```sh
/home/derekblair/.elan/bin/lean +leanprover/lean4:v4.35.0 --version
```

Exit code: **0**.

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

```sh
/home/derekblair/.elan/bin/lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true -o /tmp/math-verify-339/RainbowNearWidth.olean RainbowNearWidth.lean
```

Exit code: **0**. No warnings or errors. Full output:

```text
'SignedWidthRainbow.count_bound' depends on axioms: [propext, Quot.sound]
'SignedWidthRainbow.saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedWidthRainbow.two_by_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedWidthRainbow.three_by_one_impossible' depends on axioms: [propext, Quot.sound]
'SignedWidthRainbow.new_caps' does not depend on any axioms
'SignedWidthRainbow.degree_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```sh
rg -n --glob '*.lean' '\b(sorry|admit|native_decide|axiom)\b' .
```

Exit code: **1**. Empty output; ripgrep exit 1 means zero matches, not a build failure.

```sh
/home/derekblair/.elan/bin/lean +leanprover/lean4:v4.34.1 --version
```

Exit code: **0**.

```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
```

```sh
/home/derekblair/.elan/bin/lean +leanprover/lean4:v4.34.1 --trust=0 -DwarningAsError=true RainbowNearWidth.lean
```

Exit code: **0**. No warnings or errors. Full output:

```text
'SignedWidthRainbow.count_bound' depends on axioms: [propext, Quot.sound]
'SignedWidthRainbow.saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedWidthRainbow.two_by_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedWidthRainbow.three_by_one_impossible' depends on axioms: [propext, Quot.sound]
'SignedWidthRainbow.new_caps' does not depend on any axioms
'SignedWidthRainbow.degree_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Forbidden constructs and axiom audit

The complete-dossier token scan above found **0 `sorry`, 0 `admit`, 0 `native_decide`, and 0 `axiom` tokens/declarations**. There are therefore no offending file:line hits. The identifier `axioms` in `#print axioms` is not an `axiom` declaration. Both strict builds produced zero warnings, including zero proof-hole warnings.

The source's six `#print axioms` commands execute in each fresh source replay. The full outputs above cover every theorem declared in the dossier; they are identical under both toolchains. Dependencies are confined to `propext`, `Classical.choice`, and `Quot.sound`; `new_caps` has no axiom dependencies. No custom axiom or `sorryAx` appears.

## Paper and rendering

Created `paper.tex` and compiled `paper.pdf` in the dossier. The paper has the requested title, author line **Derek Blair**, an abstract limiting the formal scope, the graph theorem with E(G) ≠ ∅, its exchange proof outline, the conditional poset derivation, all six exact formal checkpoint statements, a Lean verification section and the three cited references.

- PDF path: `research/reports/2026-12-08-rainbow-near-width/paper.pdf`.
- Absolute path: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-339/research/reports/2026-12-08-rainbow-near-width/paper.pdf`.
- Pages: **6**, US Letter, PDF 1.5.
- File size: **68,317 bytes**.
- SHA-256: `01314d27519634d758bf5c09ce5bda55d10e0d991079f5bf68f3997b5309e071`.
- LaTeX source SHA-256: `75db9274fd5a3bce9a593c058e177a9ed2717504fe5fb452d6156364d034226a`.

Tectonic 0.17.0 was already available at the explicit runtime path below. The capability's old `~/.local/bin/tectonic` symlink was broken; locating and invoking the existing runtime binary resolved that without modifying the machine. The build used `--only-cached`: no TeX packages/fonts or other software were installed or downloaded.

Compilation history, preserving unsuccessful attempts rather than concealing them:

| Attempt | Exact command | Exit | Outcome |
| --- | --- | --- | --- |
| 1 | `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs paper.tex` | 1 | Default TU Latin Modern OpenType face `lmroman17-regular` was not cached/available. |
| 2 | Same command | 1 | T1 Latin Modern text fonts worked; the remaining AMS-A symbol font `msam10.pfb` was unavailable. Long inline hashes also caused overfull lines. |
| 3 | Same command | 0 | Replaced the optional AMS-A empty-set/checkmark glyphs with standard empty-set/plus symbols, and gave long hashes dedicated lines. Compiled successfully using existing fonts. |
| 4 (final) | Same command | 0 | Explicit section page breaks kept the verification section and references together; rebuilt and rendered the final PDF. |

The final TeX log has no overfull/underfull boxes, missing characters, unresolved references or LaTeX warnings. The bundled engine emitted warnings about the host's existing Fontconfig configuration; these did not prevent embedding the selected fonts or rendering any page. No host font configuration was changed. Compilation logs, including failed attempts, remain in `/tmp/math-verify-339/`; generated `paper.log` was moved there so only the three requested deliverables remain in the worktree.

Final compilation and inspection commands (same dossier working directory as the Lean commands):

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs paper.tex
```

Exit code: **0**.

```sh
pdfinfo paper.pdf
```

Exit code: **0**.

Full `pdfinfo` output:

```text
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 13:32:37 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           6
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       68317 bytes
Optimized:       no
PDF version:     1.5
```

```sh
pdftotext -layout paper.pdf /tmp/math-verify-339/paper.txt
```

Exit code: **0**.

```sh
pdftoppm -png -r 110 paper.pdf /tmp/math-verify-339/paper-page
```

Exit code: **0**.

```sh
sha256sum paper.pdf
```

Exit code: **0**.

```sh
stat -c '%s bytes' paper.pdf
```

Exit code: **0**.

Poppler successfully rasterized all six pages to `/tmp/math-verify-339/paper-page-1.png` through `paper-page-6.png`. Visual inspection covered the title/abstract, all mathematical displays, the local-pattern statements, axiom table, hashes, page numbers and references. The final pages are legible with no clipped text, missing glyphs or overlapping content. Text extraction also succeeded; the author, scoped statements, build command, axiom table and references are present. This establishes actual PDF rendering, not merely the existence of a file named `.pdf`.

The PDF is a scoped preprint, not a claim that the graph or poset theorems themselves were kernel-checked. The verified source was left unchanged.


## Files changed and handoff

Exactly three new uncommitted files, all under `research/reports/2026-12-08-rainbow-near-width/`:

- `paper.tex`
- `paper.pdf`
- `VERIFY-339.md`

Final build-volume free space: 1,493,673,996,288 bytes. The 100 GB floor was never approached.

No branch switch, commit, push, PR creation/merge, review submission or comment was performed. No installation or external lane was launched. The orchestrator owns harvest and any later commit/push/merge.

## Sources consulted

- Local dossier `README.md` and `RainbowNearWidth.lean` at the exact head above; local repository pin files.
- [Preceding signed-sunflower report, PR #334](https://github.com/derekblair/math-proofs/pull/334), metadata and complete two-file patch read only; head `114c8398fcc0bc745fc081458ed07ebb56ac5a07`. Its own formal scope is finite-cover/threshold arithmetic and it treats the poset/coloring bridges as written arguments. This verification did not build its out-of-dossier source or assert its hypotheses as new Lean results.
- [LeSaulnier, Stocker, Wenger and West, *Rainbow Matching in Edge-Colored Graphs* (2010)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v17i1n26): publisher metadata confirms Electronic Journal of Combinatorics 17(1), N26, DOI 10.37236/475.
- [Kostochka and Yancey, *Large Rainbow Matchings in Edge-Coloured Graphs* (2012)](https://kostochk.web.illinois.edu/docs/2012/cpc12y.pdf): author-hosted published paper confirms Combinatorics, Probability and Computing 21(1–2), 255–263, DOI 10.1017/S0963548311000605. These citations concern related color-degree work; no priority or comprehensive literature claim is made.

A parallel read-only statement audit is preserved at `/tmp/math-verify-339-fidelity.md`; its findings are incorporated above. The verdict rests on the direct fresh builds and explicit scope assessment, not on a PR review gate.
