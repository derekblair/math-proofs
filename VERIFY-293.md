# VERIFY-293: verification of math-proofs PR #293 ("Erdős #86: affine, quadratic and Fourier construction barriers")

* **Lane:** `math-verify-293` (batch 13 verify+PDF, brief `/tmp/brief-math-verify-293.md`), 2026-12-09, machine `nibbles`.
  Verifier: Claude Code (Claude Opus 5.5).
* **Worktree:** `~/projects/math/math-proofs/worktrees/math-verify-293`, detached at the PR head
  `2b3291c98307cbf6dc7bf83d615204fcc94be087`.
  * PR branch `peter/erdos86-affine-stability-20261204`; base `master`; draft.
  * Merge base with `master`: `4d1c100a70299b6366216f0eeb3a2157457daaf5`.
* **PR size:** 98 commits; 494 files changed, +20,848 / −0.
  * Lean files: 2 added (`lean/MathProofs/Erdos86/NonOdd682.lean`, `lean/MathProofs/Erdos86/NonOddVariants.lean`)
    and 1 modified (`lean/Main.lean`, +2 import lines).
  * No `preprints/`, `CONTENTS.md`, `lean/docs/` or `lean/formalization.yaml` change.
  * No existing paper (`*.tex`, `*.pdf`, `*.bib`) is in the diff.
* **Evidence policy:** every result below is quoted from recorded command output (logs kept in the lane scratchpad,
  excerpts reproduced here). Nothing is inferred from the PR's own receipts unless labelled as such.

## Verdict: **FAIL (headline)**. The Lean-verified component passes at its own scope, and the paper PDF is made at that scope.

The merge bar is "Lean proof verified + paper PDF made". For PR #293 it is **not met at the headline**: no Lean
statement in the PR expresses the title result or any of the 34 claim paragraphs of the PR description. The PR
itself says so ("no Lean or independent peer-review claim"). 25 of the 34 paragraphs disclaim Lean explicitly,
and the other 9 do not mention it.

The only Lean content is a finite side result: kernel certificates for one explicit 682-edge, non-odd-square,
C4-free subgraph of Q8 and two variants. That component **passes** at its own scope:

* fresh build exit 0;
* 0 `sorry`/`admit`/`native_decide`/`axiom`;
* only `propext`/`Quot.sound` axioms;
* `leanchecker` exit 0;
* independent replay agrees.

Its Lean statements faithfully encode the claims of `NONODD-682.md` and `q8-facet-local/README.md`, with the
modelling gaps named in §2.2.

| # | Task (brief) | Result |
|---|---|---|
| 1 | Headline claims | Title: asymptotic construction barriers for Erdős #86 (affine, quadratic, Fourier-spectral, block Hamming-weight). PR body: 34 claim paragraphs. One paragraph is the original barrier description; 33 are finite Q8 "682 vs 683" results. All are stated without Lean (§1). |
| 2 | Statement fidelity | **FAIL headline.** No Lean theorem states any headline claim, and the Lean files are not a scoped version of one. The Lean files certify an unrelated finite witness. **Component: PASS (scoped)**, with gaps G1–G5 (§2). |
| 3 | Fresh build | **PASS.** Both PR modules were built by `lake build` from an empty build directory (exit 0, exit 0). A second compile with `lean -o` into an empty scratch directory also exited 0, 0. `leanchecker` exited 0, 0. `lean/Main.lean`: its 102 local imports were built one at a time, then `lake build +Main`. All 103 builds exited 0 (§3.4). |
| 4 | `sorry`/`admit`/`native_decide`/`axiom` | **PASS: 0 hits** in the 3 changed Lean files (§4). |
| 5 | `#print axioms` | **PASS.** `certified`, `properties_A`, `properties_B`, `signature_A`, `signature_B`: `[propext]`. `degree_ge_five`, `square_free`: `[propext, Quot.sound]`. Sweep of all 36 module constants: no non-standard axiom (§5). |
| 6 | This file | `VERIFY-293.md` (worktree root, as the brief requires) |
| 7 | Paper | `preprints/erdos86-q8-nonodd-682/paper.tex` and `paper.pdf`. Scoped to the Lean-verified witness theorems (§8). |
| 8 | Commit/push | Only `VERIFY-293.md`, `preprints/erdos86-q8-nonodd-682/paper.tex` and `paper.pdf`, pushed to `peter/erdos86-affine-stability-20261204`. No proof source changed, no merge, no un-draft, no PR comment (§9). |
| 9 | Mirror rule | The paper is under `preprints/<slug>/` in the existing `paper.tex` + `paper.pdf` style. No `CONTENTS.md`/`lean/docs` entry was added (§10). |

## 1. Headline claims (exact)

### 1.1 Title and original description

The title is "Erdős #86: affine, quadratic and Fourier construction barriers". The original description is the last
paragraph of the PR body, quoted verbatim:

> Quadratic Boolean edge-selection rules, even up to a vanishing fraction of edits, cannot give a constant surplus
> above half in a square-free hypercube. Bounded parity juntas have an exact supersaturation bound, and
> Green–Sanders plus a codimension gap forces any constant surplus to use growing Fourier spectral norm in linearly
> many directions. Also: robust edit bounds for arbitrary affine seeds and the exact transitive extension
> `(n−1)2^(n−2)+floor(2^(n+1)/3)`. The standard-library controls are replayable. The unrestricted conjecture remains
> open here; no Lean or independent peer-review claim.

These claims are stated as theorems in `research/erdos86-affine-seed-stability/`. Here
ρ(G)=|E(G)|/(n2^{n−1}), R is the number of deleted seed edges, δ=R/(n2^{n−1}), and k0 is the number of empty
directions.

| Doc / theorem | Exact claim | Lean |
|---|---|---|
| `PROOF.md` Thm 1 | For every affine odd-square seed and every square-free G ⊆ Q_n: ρ(G) ≤ 1/2 − δ + 67/n + √(32δ). | none |
| `PROOF.md` Thm 2 | The transitive affine seed has largest C4-free supergraph size exactly (n−1)2^{n−2} + ⌊2^{n+1}/3⌋ (n ≥ 2). | none |
| `PROOF.md` Thm 3 | Alternating-layer seed: ρ(G) ≤ 1/2 − δ + 1/n + √(2δ). Without deletions the exact maximum is Σ_{k discarded} min{C(n,k), C(n,k+1)}. | none |
| `PROOF.md` Thm 4 | Block-affine seeds: ≤ 1/2 + 11/n without deletions, and 1/2 + O(δ^{1/3} + n^{−1/2}) with edits. | none |
| `PROOF.md` §"Every square-free affine seed" | Without deletions: ρ(G) ≤ 1/2 + k0/(2n) + (4 log₂ n + 11)/n. | none |
| `PROOF.md` Thm 6 | Arbitrary square-free affine seed, with edits: ρ(G) ≤ 1/2 + k0/(2n) − δ + 7√(δ + 1/n) + 4/n. | none |
| `PROOF.md` Thm 7 (+ quantitative/approximate) | Predicates of ≤ r linear forms: density ≤ 1/2 + C_r/n. Quadratic predicates: limsup ≤ 1/2, also with o(n2^{n−1}) edits. Rate 1/2 + O((log n)^{−1/10}). | none |
| `SPECTRAL.md` Theorem | At most C(M,η) directions have density ≥ 1/2+η and Fourier algebra norm ≤ M. At density 1/2+ε, at least (ε/2)n directions have norm > M. | none |
| `WEIGHT-BLOCKS.md` Theorem | Block Hamming-weight rules: ρ(H) ≤ 1/2 + b/(2n) + √δ. For one block, the exact maximum is (n+1)2^{n−2}. | none |

### 1.2 Finite Q8 (682 vs 683) claim paragraphs of the PR body

Every paragraph is listed, newest first, with its bold lead verbatim. "No-Lean stated" means the paragraph itself
disclaims Lean. "–" means it neither claims nor disclaims Lean. No paragraph has any Lean file behind it.

| ¶ | Bold lead (verbatim) | Linked proof doc | Lean |
|---|---|---|---|
| 1 | New necessary constraints on 683 edges. | `research/erdos86-physical-facets-parity-templates/strong-wedge/PROOF.md` | none (no-Lean stated) |
| 2 | All of normalized marker 82 is now excluded in the stated W16/B12 split-5/7 slice. | `research/q8-mixed-c9-id82-marker-complete/PROOF.md` | none (no-Lean stated) |
| 3 | The retained overlap-four facet state for marker 82 is infeasible. | `research/q8-mixed-c9-id82-retained-terminal/PROOF.md` | none (no-Lean stated) |
| 4 | Split 5/7: one exact positive facet state remains to be tested for cardinality. | `research/q8-mixed-c9-b12-parity57-and-id82/PARITY57.md` | none (no-Lean stated) |
| 5 | Every split-3/9 boundary-12 case is excluded for focal weight 16. | `research/q8-mixed-c9-w16-b12-parity39-complete/PARITY39.md` | none (no-Lean stated) |
| 6 | First boundary-12 reductions after closing boundary 14. | `research/q8-mixed-c9-w16-b12-first-exclusions/NEXT.md` | none (no-Lean stated) |
| 7 | All 92 weight-16, boundary-14 nine-crossing markers are excluded. | `research/q8-mixed-c9-w16-b14-complete/COMPLETE.md` | none (no-Lean stated) |
| 8 | Earlier low-odd checkpoint (now superseded): 17 of 54. | `research/q8-mixed-c9-w16-lowodd-first-seven/LOW-ODD.md` | none (no-Lean stated) |
| 9 | Four component types suffice for the remaining weight-16, boundary-14 geometry. | `research/q8-mixed-c9-w16-b14-components/B14.md` | none (–) |
| 10 | All 38 high-odd slots in the weight-16, boundary-14 nine-crossing subslice are excluded. | `research/q8-mixed-c9-w16-highodd-closure/HIGH-ODD.md` | none (no-Lean stated) |
| 11 | First three nine-crossing projection slots excluded. | `research/q8-mixed-c9-first-three-w16/CHECK.md` | none (no-Lean stated) |
| 12 | All 205 repair types in the mixed E=41 seven-crossing slice are excluded. | `research/q8-mixed-c7-closure/CLOSURE.md` | none (no-Lean stated) |
| 13 | Exact overlap-count prefilter for nine crossings. | `research/erdos86-q8-c9-overlap-exact/OVERLAP.md` | none (–) |
| 14 | Separate nine-crossing bounds. | `research/erdos86-q8-mixed-c9-axis-bounds/W20.md` | none (–) |
| 15 | Mixed seven-crossing slice: 100 of 205 exact repair shapes excluded. | `research/erdos86-q8-mixed-c7-58-to-99/SCOPE.md` | none (–) |
| 16 | Mixed seven-crossing slice: 58 of 205 repair shapes excluded. | `research/erdos86-q8-mixed-c7-11-to-57/SCOPE.md` | none (–) |
| 17 | The first eleven mixed seven-crossing repair shapes are excluded. | `research/erdos86-q8-mixed-c7-first-eleven/SCOPE.md` | none (no-Lean stated) |
| 18 | Mixed E41 slice: an inactive axis cannot have exactly seven crossings. | `research/erdos86-q8-mixed-crossing-seven/reduction.md` | none (no-Lean stated) |
| 19 | Mixed weights 8 and 16: every axis must now have at least seven crossings. | `research/erdos86-q8-mixed-crossing-five/README.md` | none (no-Lean stated) |
| 20 | Next slice: mixed odd-boundary weights 8 and 16. | `research/erdos86-q8-e41-mixed-short-repair/PROOF.md` | none (no-Lean stated) |
| 21 | No 683-edge candidate survives the entire 41-even-square, both-weight-eight Q8 slice. | `research/erdos86-q8-e41-both-o8-closure/README.md` | none (no-Lean stated) |
| 22 | Distance-three anchors are also excluded in the 683-edge, E41, both-weight-eight slice. | `research/erdos86-q8-distance-three-anchor-closure/README.md` | none (no-Lean stated) |
| 23 | No 683-edge Q8 candidate has adjacent anchors in the E=41 both-weight-eight slice. | `research/erdos86-q8-adjacent-anchor-closure/PROOF.md` | none (no-Lean stated) |
| 24 | Adjacent weight-eight anchors now leave only 11 or 13 joining-axis crossings. | `research/erdos86-q8-adjacent-low-facet-geometry/README.md` | none (no-Lean stated) |
| 25 | For a 683-edge square-free candidate in the E=41 adjacent-anchor weight-eight slice, crossings are at least eleven. | `research/q8-adjacent-anchors-nine-crossing-exclusion/C9.md` | none (no-Lean stated) |
| 26 | Adjacent anchors force at least nine crossing defects in the E=41, both-weight-eight branch. | `research/q8-adjacent-anchors-min-cross/SUPPORT.md` | none (no-Lean stated) |
| 27 | Both defect supports are at most 40 at E=41 with both odd-degree weights eight. | `research/q8-both-odd-eight-support40/SUPPORT40.md` | none (no-Lean stated) |
| 28 | In the E=41, both odd-weight-eight branch, each defect support has at most 41 vertices. | `research/q8-both-odd-eight-support41/PROOF.md` | none (no-Lean stated) |
| 29 | Four canonical nine-toggle types at 41 even squares. | `research/erdos86-q8-nine-canonical-shapes/PROOF.md` | none (–) |
| 30 | Exclusion of every repair of size at most seven in one 683-edge slice. | `research/erdos86-q8-seven-repair-exclusion/PROOF.md` | none (–) |
| 31 | Exact canonical-repair distance gap. | `research/erdos86-q8-canonical-repair-distance/PROOF.md` | none (–) |
| 32 | Exact binary-code restriction on the defect supports. | `research/erdos86-q8-defect-code/PROOF.md` | none (–) |
| 33 | Exactly 41 even squares. | `research/erdos86-q8-defect-support57/PROOF.md` | none (no-Lean stated) |
| 34 | Quadratic Boolean edge-selection rules, … (§1.1) | `research/erdos86-affine-seed-stability/PROOF.md`, `SPECTRAL.md` | none (no-Lean stated) |

Paragraph 1 contains the PR body's only reference to the Lean content: "The geometric inequalities and dual check,
unlike a separately checked 682-edge certificate, are not Lean-formalized."

### 1.3 The Lean-backed claims (a side result, not a headline paragraph)

* **`research/erdos86-affine-seed-stability/q8-finite/NONODD-682.md`.**
  * It claims: "An explicit square-free graph on Q8 with **682 edges and minimum degree 5** … Exactly 172 vertices
    have degree five and 84 have degree six. Its 1,792 coordinate squares meet it in one, two and three edges
    respectively 295, 12 and 1,485 times. Thus this matching lower-bound example is not odd-square."
  * It adds that the Lean certificate "only depends on `propext`; derived statements also use `Quot.sound`".
  * Its scope line reads "no claim of a higher edge count or an unrestricted solution … We make no absolute priority
    claim."
* **`research/erdos86-affine-seed-stability/q8-facet-local/README.md`.**
  * It claims two new labelled 682-edge graphs. Each "differs from zero-based source 20 by adding edge (145,147)
    and deleting respectively (19,147) or (17,145)".
  * The lane checked that zero-based source 20 of `SOURCE-50.json` is exactly the `NONODD-682.json` witness G (§7.2).
  * It gives both graphs degree histogram {4:1,5:170,6:85} and square histogram {1:295,2:12,3:1485}. Both are non-odd.
  * It says both are non-isomorphic to the earlier witness and to each other.
  * The README itself says "No … Lean formalization is claimed here". That README was added in `600b90cc7`.
    The Lean file for the variants was added later, in `5ff61a1c0` ("Record verified Q8 kernel receipt and check
    the two non-odd variants").
* **Lean history in the PR.**
  * `d23d58c91`: adds `NonOdd682.lean` ("Add a pure-kernel Lean certificate for the non-odd Q8 witness").
  * `ecc263d96`: adds the imports to `lean/Main.lean` ("Run Q8 certificate in the default Lean build target").
  * `5ff61a1c0`: adds `NonOddVariants.lean`.

## 2. Statement fidelity

### 2.1 Headline: **FAIL**

* None of the claims in §1.1 and §1.2 has a Lean counterpart: no definitions of affine or quadratic seeds, densities,
  Fourier norms, defect cocycles, or 683-edge slices exist in the PR's Lean code.
* The two Lean modules only evaluate fixed 256-entry masks.
* They are not a weaker or scoped form of any headline claim: they certify a different, finite statement, an
  existence witness for 682, which is a lower-bound fact. The headline claims are upper bounds and construction
  barriers.
* So the PR does not reach "Lean proof verified" for what it claims.

### 2.2 Component: Lean statements vs. the §1.3 claims: **PASS (scoped)**

The Lean definitions are listed in the paper, §5.

| Informal claim | Lean statement | Status |
|---|---|---|
| G is a graph on Q8 (well-defined undirected edges) | first conjunct of `certified`, `vertices.all starOK = true`. `starOK x` includes `edge x i = edge (step x i) i` for every direction i (mask consistency). | faithful |
| 682 edges | `certified`: `(vertices.map degree).sum = 1364` with consistency | faithful |
| square-free (C4-free) | `certified`.2 / `square_free`: every canonical coordinate square has `square x i j < 4` | faithful *modulo G2* |
| minimum degree 5 | `degree_ge_five : x < 256 → 5 ≤ degree x` | faithful |
| 172 × deg 5, 84 × deg 6 | — | **G3: not in Lean** (Python-verified) |
| square counts 295 / 12 / 1485 (none with 0 or 4) | `certified`: filter-length counts 295, 12, 1485 on `allCounts` | faithful for 1/2/3. "None with 0" needs `allCounts.length = 1792` (**G4**). |
| not odd-square | count of 2-edge squares = 12 > 0 | faithful |
| variants: graphs, 682 edges, C4-free, 12 two-edge squares, degree histogram {4:1,5:170,6:85} | `properties_A`, `properties_B` (`properties` = consistency ∧ degree sum 1364 ∧ `exactDegree` 4/5/6 = 1/170/85 ∧ all counts < 4 ∧ #(count = 2) = 12) | faithful *modulo G2*. Square counts 295/1485 for the variants are not in Lean (**G4**, Python-verified). |
| variants defined by the stated edge exchanges | `maskA`/`maskB` override masks at {19,145,147}/{17,145,147} | faithful. The lane decoded the masks and found `+{145,147} −{19,147}` and `+{145,147} −{17,145}` exactly (§7.1). |
| pairwise non-isomorphic | `signature_A = 3`, `signature_B = 4`, plus `degree_ge_five` vs `exactDegree m 4 = 1` | **G5:** the non-isomorphism conclusion is not a Lean theorem. It follows from these Lean-proved invariants in one line (paper, Cor. 3.3). |
| axioms "certificate only depends on `propext`; derived statements also use `Quot.sound`" | `#print axioms` | **confirmed exactly** (§5) |

Named gaps (none weakens the witness claim; all are bridging steps):

* **G1 (encoding).** The statements concern `Nat` masks and list computations, not Mathlib's
  `SimpleGraph`/hypercube. Reading a mask as an edge set is by the definitions `bit`, `step` and `edge`
  (`step x d` = x XOR 2^d for x < 256, d < 8). The lane's decoder confirms that the masks are exactly the PR's JSON
  edge lists (§7.1).
* **G2 (C4 = coordinate square).** "No coordinate square has 4 edges" equals C4-freeness because every 4-cycle of Q_n
  is a coordinate square. This lemma is not in Lean. It is proved in the paper (Lemma 2.2), and the lane's script
  re-checks C4-freeness directly by common-neighbour counts (0 pairs with ≥ 2 common neighbours, §7.1).
* **G3.** The base degree histogram {5:172, 6:84} is not a Lean conjunct. Lean has min degree ≥ 5 and degree sum
  1364, which does not by itself exclude degree 7.
* **G4.** `allCounts.length = 1792` is not a conjunct. It is an elementary enumeration fact (28 × 64), and the lane's
  script recomputes 1792 squares and the full histograms.
* **G5.** Non-isomorphism is not a Lean theorem (see the table).

Non-vacuity: `certified`, `properties_*` and `signature_*` are closed statements about explicit data, with no
hypotheses. The hypotheses of `degree_ge_five` and `square_free` (x < 256, i < j < 8, bits zero) are satisfiable
and exactly describe the vertices and the canonical corners.

## 3. Fresh build

### 3.1 Environment

| Item | Value |
|---|---|
| Toolchain pin | `lean/lean-toolchain` = `leanprover/lean4:v4.35.0` (installed under `~/.elan`; used through the elan proxy, not floated) |
| Lean | `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` |
| Lake | `Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)` |
| Mathlib pin | `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lean/lakefile.lean` and `lean/lake-manifest.json`) |
| Dependency revs after fetch | `mathlib 56a00585…`, `plausible dfa4f381…`, `LeanSearchClient d6b4c7be…`, `importGraph a41f0e9a…`, `proofwidgets df72b022…`, `aesop 4a174c49…`, `Qq dce0ad79…`, `batteries 66e46918…`, `Cli c24fe607…`: all equal to the manifest |
| Machine | 16 cores, 30 GB RAM (memory shared with a concurrent sibling lane; builds kept sequential) |

### 3.2 Clean state

```
$ ls -d lean/.lake
ls: cannot access 'lean/.lake': No such file or directory
$ find <worktree> <scratchpad> \( -name 'NonOdd682.*' -o -name 'NonOddVariants.*' -o -name 'Main.olean' \) -not -name '*.lean' -print
(no output; exit 0)
```

### 3.3 Commands, exit codes and log tails (run sequentially from `lean/`)

| # | Command | Exit | Wall / peak RSS |
|---|---|---|---|
| 1 | `lake exe cache get` | **0** | 51.7 s |
| 2 | `/usr/bin/time -v lake build MathProofs.Erdos86.NonOdd682` | **0** | 2:01.36 / 8,419,928 KB |
| 3 | `/usr/bin/time -v lake build MathProofs.Erdos86.NonOddVariants` | **0** | 1:44.91 / 11,738,808 KB |
| 4 | `lake env lean <scratch>/audit/AxiomAudit.lean` (§5) | **0** | 20.1 s / 6,138,560 KB |
| 5 | `lake env bash -c "LEAN_PATH=<scratch>/olean:$LEAN_PATH lean -R . -o <scratch>/olean/MathProofs/Erdos86/NonOdd682.olean -i <…>.ilean MathProofs/Erdos86/NonOdd682.lean"` (empty output dir) | **0** | 27.5 s / 11,628,836 KB |
| 6 | same for `MathProofs/Erdos86/NonOddVariants.lean`, importing the scratch `NonOdd682.olean` | **0** | 67.9 s / 11,295,928 KB |
| 7 | `leanchecker MathProofs.Erdos86.NonOdd682` (scratch oleans first on `LEAN_PATH`) | **0** | 25.5 s / 11,301,468 KB |
| 8 | `leanchecker MathProofs.Erdos86.NonOddVariants` | **0** | 66.5 s / 10,808,332 KB |
| 9 | `leanchecker MathProofs.Erdos86.DoesNotExist` (negative control) | 1 | `uncaught exception: Could not find any oleans for: MathProofs.Erdos86.DoesNotExist` |

Step 1 log excerpt. Mathlib was not rebuilt; nothing was downloaded; the dependencies were cloned at the pinned revs.

```
info: mathlib: fetching revision '56a005855ea17e0b0958f73ec801ae140b0a1679' from https://github.com/leanprover-community/mathlib4.git
info: mathlib: checking out revision '56a005855ea17e0b0958f73ec801ae140b0a1679'
...
Decompressing 9030 already-cached file(s) (1 already decompressed)
No files to download
Decompressed 9030 already-cached file(s)
Completed successfully in 9915 ms!
```

Step 2 log tail. The log has exactly one `Built` line, for this module. Mathlib and the other dependencies came from
the cache of step 1 and were not recompiled.

```
⚠ [9047/9047] Built MathProofs.Erdos86.NonOdd682 (116s)
warning: MathProofs/Erdos86/NonOdd682.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: MathProofs/Erdos86/NonOdd682.lean:86:0: 'MathProofs.Erdos86.NonOdd682.certified' depends on axioms: [propext]
info: MathProofs/Erdos86/NonOdd682.lean:87:0: 'MathProofs.Erdos86.NonOdd682.degree_ge_five' depends on axioms: [propext, Quot.sound]
info: MathProofs/Erdos86/NonOdd682.lean:88:0: 'MathProofs.Erdos86.NonOdd682.square_free' depends on axioms: [propext, Quot.sound]
Build completed successfully (9047 jobs).
	Exit status: 0
```

The single warning is Lake's module-system advisory about `import Mathlib`. It is not a proof warning: no `sorry`,
no linter error, and the direct `lean` compile in step 5 emits no warning at all. The GitHub CI log for this head
shows the same line.

Step 3 log tail:

```
⚠ [9047/9048] Replayed MathProofs.Erdos86.NonOdd682
...
ℹ [9048/9048] Built MathProofs.Erdos86.NonOddVariants (99s)
info: MathProofs/Erdos86/NonOddVariants.lean:72:0: 'MathProofs.Erdos86.NonOddVariants.properties_A' depends on axioms: [propext]
info: MathProofs/Erdos86/NonOddVariants.lean:73:0: 'MathProofs.Erdos86.NonOddVariants.properties_B' depends on axioms: [propext]
info: MathProofs/Erdos86/NonOddVariants.lean:74:0: 'MathProofs.Erdos86.NonOddVariants.signature_A' depends on axioms: [propext]
info: MathProofs/Erdos86/NonOddVariants.lean:75:0: 'MathProofs.Erdos86.NonOddVariants.signature_B' depends on axioms: [propext]
Build completed successfully (9048 jobs).
	Exit status: 0
```

Steps 5–6 output (complete):

```
'MathProofs.Erdos86.NonOdd682.certified' depends on axioms: [propext]
'MathProofs.Erdos86.NonOdd682.degree_ge_five' depends on axioms: [propext, Quot.sound]
'MathProofs.Erdos86.NonOdd682.square_free' depends on axioms: [propext, Quot.sound]
wall=27.46 s maxrss=11628836 KB
exit=0
'MathProofs.Erdos86.NonOddVariants.properties_A' depends on axioms: [propext]
'MathProofs.Erdos86.NonOddVariants.properties_B' depends on axioms: [propext]
'MathProofs.Erdos86.NonOddVariants.signature_A' depends on axioms: [propext]
'MathProofs.Erdos86.NonOddVariants.signature_B' depends on axioms: [propext]
wall=67.85 s maxrss=11295928 KB
exit=0
```

Steps 7–8 printed nothing; `leanchecker` is silent on success. Each ended `exit=0`.

### 3.4 `lean/Main.lean` (changed by the PR)

The PR adds two imports to `lean/Main.lean` (`git diff 4d1c100a7 HEAD -- lean/Main.lean`):

```diff
 import Mathproofs
+import MathProofs.Erdos86.NonOdd682
+import MathProofs.Erdos86.NonOddVariants

 def main : IO Unit :=
   IO.println "Mathproofs: Erdős–Straus formalizations (ESIdentity, ESBarrier)."
```

**Method.** Main's import closure was computed from this head's own `import` lines. It has 105 modules: `Main`,
the two PR modules (already built in §3.3) and 102 other local modules. The brief's memory caution asks for one
module at a time. So a lane script (Appendix C) ran one `lake build +<module>` per module in topological order,
each under `/usr/bin/time`, and would have stopped at the first failure. It then ran `lake build +Main`. A sibling
lane was using up to about 16 GB of the 30 GB at the time; nothing was run in parallel with it.

**Result: all 103 invocations exited 0.**

| Quantity (from `11-main-seq-build.log` / `11-main-seq-summary.tsv`) | Value |
|---|---|
| `lake build` invocations | 103 (102 imports + `Main`) |
| `=== [k] exit=0` lines / non-zero exits | 103 / 0 |
| `Built` lines (one per module compiled from source) | 103 |
| `error` lines / `declaration uses 'sorry'` lines | 0 / 0 |
| Sum of per-invocation wall times | 696.2 s |
| Slowest module | `Mathproofs.Combinatorics.Girth5Floor3v`, 66.3 s |
| Largest peak RSS of one invocation | 8,162,188 KB (`Mathproofs.NumberTheory.ESFiberTiling`) |
| `lake build +Main` | 6.5 s wall, peak RSS 6,525,660 KB, exit 0 |

Every `warning:` line comes from a module the PR does not change, except the one Lake module-system advisory for
`NonOdd682.lean` quoted in §3.3. The warnings are linter, deprecation and module-system advisories in
pre-existing library modules.

Log tail of the last step:

```
=== [Main] lake build +Main
...
⚠ [9149/9151] Replayed MathProofs.Erdos86.NonOdd682
warning: MathProofs/Erdos86/NonOdd682.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: MathProofs/Erdos86/NonOdd682.lean:86:0: 'MathProofs.Erdos86.NonOdd682.certified' depends on axioms: [propext]
info: MathProofs/Erdos86/NonOdd682.lean:87:0: 'MathProofs.Erdos86.NonOdd682.degree_ge_five' depends on axioms: [propext, Quot.sound]
info: MathProofs/Erdos86/NonOdd682.lean:88:0: 'MathProofs.Erdos86.NonOdd682.square_free' depends on axioms: [propext, Quot.sound]
ℹ [9150/9151] Replayed MathProofs.Erdos86.NonOddVariants
info: MathProofs/Erdos86/NonOddVariants.lean:72:0: 'MathProofs.Erdos86.NonOddVariants.properties_A' depends on axioms: [propext]
info: MathProofs/Erdos86/NonOddVariants.lean:73:0: 'MathProofs.Erdos86.NonOddVariants.properties_B' depends on axioms: [propext]
info: MathProofs/Erdos86/NonOddVariants.lean:74:0: 'MathProofs.Erdos86.NonOddVariants.signature_A' depends on axioms: [propext]
info: MathProofs/Erdos86/NonOddVariants.lean:75:0: 'MathProofs.Erdos86.NonOddVariants.signature_B' depends on axioms: [propext]
✔ [9151/9151] Built Main (2.3s)
Build completed successfully (9151 jobs).
=== [Main] exit=0
```

Summary file tail:

```
101	SeamC.A401673	5.7	maxrss_kb=2108300
102	Mathproofs	6.0	maxrss_kb=6515056
Main	Main	6.5	maxrss_kb=6525660
MAIN_EXIT=0
```

The lakefile's default target is `lean_exe mathproofs` (root `Main`). The executable was not linked locally; see §11.

## 4. `sorry` / `admit` / `native_decide` / `axiom` scan: **0 hits**

```
$ grep -n -E "\b(sorry|admit|native_decide|axiom)\b" MathProofs/Erdos86/NonOdd682.lean MathProofs/Erdos86/NonOddVariants.lean Main.lean
(grep exit=1)
```

A broader scan for `sorryAx|unsafe|implemented_by|extern|opaque|partial|csimp|ofReduceBool|trustCompiler|skipKernelTC|run_cmd|run_tac|elab|macro|syntax|instance|attribute|#eval|decide|set_option|import` hits only:

* `import` lines;
* `decide` inside Boolean definitions and the tactic `decide +kernel` (5 uses: `certified`, `properties_A`,
  `properties_B`, `signature_A`, `signature_B`);
* `set_option maxRecDepth 100000 in` / `set_option maxHeartbeats 0 in`, which are resource limits only.

`decide +kernel` has the kernel evaluate `Decidable.decide p` to `true`. Unlike `native_decide` it introduces no
`Lean.ofReduceBool`/`Lean.trustCompiler` axiom, as §5 confirms. No build produced a `declaration uses 'sorry'` warning.

```
39e2c2541263bea9035690df83bb2920be3110d0a4079da0b054401085f0695a  MathProofs/Erdos86/NonOdd682.lean      (90 lines)
d075defbc54c9dc5e285da76652c2efffa38924331af2e4a835b547849baa2d6  MathProofs/Erdos86/NonOddVariants.lean (77 lines)
7cbf90c0acd7867afa353f46ba5d8e9f704c5f61a6e715d6b8237a0f928f4847  Main.lean                              (6 lines)
```

## 5. Axioms: **standard only**

The axiom lines in the build logs (§3.3) are the files' own `#print axioms` commands. A separate audit file
(Appendix A) imports the freshly built oleans. It prints the statements and axioms of every theorem and sweeps every
constant whose home module is one of the two PR modules, using `Lean.collectAxioms`. Complete output (exit 0):

```
MathProofs.Erdos86.NonOdd682.certified : MathProofs.Erdos86.NonOdd682.vertices.all MathProofs.Erdos86.NonOdd682.starOK =
    true ∧
  MathProofs.Erdos86.NonOdd682.vertices.all MathProofs.Erdos86.NonOdd682.squaresOK = true ∧
    (List.map MathProofs.Erdos86.NonOdd682.degree MathProofs.Erdos86.NonOdd682.vertices).sum = 1364 ∧
      (List.filter (fun a => a == 1) MathProofs.Erdos86.NonOdd682.allCounts).length = 295 ∧
        (List.filter (fun a => a == 2) MathProofs.Erdos86.NonOdd682.allCounts).length = 12 ∧
          (List.filter (fun a => a == 3) MathProofs.Erdos86.NonOdd682.allCounts).length = 1485
@MathProofs.Erdos86.NonOdd682.degree_ge_five : ∀ {x : ℕ}, x < 256 → 5 ≤ MathProofs.Erdos86.NonOdd682.degree x
@MathProofs.Erdos86.NonOdd682.square_free : ∀ {x i j : ℕ},
  x < 256 →
    i < 8 →
      j < 8 →
        i < j →
          MathProofs.Erdos86.NonOdd682.bit x i = 0 →
            MathProofs.Erdos86.NonOdd682.bit x j = 0 → MathProofs.Erdos86.NonOdd682.square x i j < 4
MathProofs.Erdos86.NonOddVariants.properties_A : MathProofs.Erdos86.NonOddVariants.properties
  MathProofs.Erdos86.NonOddVariants.maskA
MathProofs.Erdos86.NonOddVariants.properties_B : MathProofs.Erdos86.NonOddVariants.properties
  MathProofs.Erdos86.NonOddVariants.maskB
MathProofs.Erdos86.NonOddVariants.signature_A : MathProofs.Erdos86.NonOddVariants.degreeSignature
    MathProofs.Erdos86.NonOddVariants.maskA =
  3
MathProofs.Erdos86.NonOddVariants.signature_B : MathProofs.Erdos86.NonOddVariants.degreeSignature
    MathProofs.Erdos86.NonOddVariants.maskB =
  4
'MathProofs.Erdos86.NonOdd682.certified' depends on axioms: [propext]
'MathProofs.Erdos86.NonOdd682.degree_ge_five' depends on axioms: [propext, Quot.sound]
'MathProofs.Erdos86.NonOdd682.square_free' depends on axioms: [propext, Quot.sound]
'MathProofs.Erdos86.NonOddVariants.properties_A' depends on axioms: [propext]
'MathProofs.Erdos86.NonOddVariants.properties_B' depends on axioms: [propext]
'MathProofs.Erdos86.NonOddVariants.signature_A' depends on axioms: [propext]
'MathProofs.Erdos86.NonOddVariants.signature_B' depends on axioms: [propext]
def MathProofs.Erdos86.NonOddVariants.properties : (ℕ → ℕ) → Prop :=
fun m =>
  (MathProofs.Erdos86.NonOdd682.vertices.all fun v =>
        MathProofs.Erdos86.NonOdd682.directions.all fun d =>
          decide
            (MathProofs.Erdos86.NonOddVariants.edgeFor m v d =
              MathProofs.Erdos86.NonOddVariants.edgeFor m (MathProofs.Erdos86.NonOdd682.step v d) d)) =
      true ∧
    (List.map (MathProofs.Erdos86.NonOddVariants.degreeFor m) MathProofs.Erdos86.NonOdd682.vertices).sum = 1364 ∧
      MathProofs.Erdos86.NonOddVariants.exactDegree m 4 = 1 ∧
        MathProofs.Erdos86.NonOddVariants.exactDegree m 5 = 170 ∧
          MathProofs.Erdos86.NonOddVariants.exactDegree m 6 = 85 ∧
            ((MathProofs.Erdos86.NonOddVariants.squareCountsFor m).all fun k => decide (k < 4)) = true ∧
              (List.filter (fun k => decide (k = 2)) (MathProofs.Erdos86.NonOddVariants.squareCountsFor m)).length = 12
MathProofs.Erdos86.NonOdd682: 18 constants (theorems 5, defs 13, axioms 0, opaques 0, other 0; unsafe 0, partial 0)
MathProofs.Erdos86.NonOdd682: theorems = [MathProofs.Erdos86.NonOdd682.square_free,
 MathProofs.Erdos86.NonOdd682.canonical.eq_1,
 MathProofs.Erdos86.NonOdd682.certified,
 MathProofs.Erdos86.NonOdd682.certified._proof_1_1,
 MathProofs.Erdos86.NonOdd682.degree_ge_five]
MathProofs.Erdos86.NonOdd682: union of axioms over all constants = [Quot.sound, propext]
MathProofs.Erdos86.NonOdd682: constants with a non-standard axiom = 0 []
MathProofs.Erdos86.NonOddVariants: 18 constants (theorems 8, defs 10, axioms 0, opaques 0, other 0; unsafe 0, partial 0)
MathProofs.Erdos86.NonOddVariants: theorems = [MathProofs.Erdos86.NonOddVariants.signature_A,
 MathProofs.Erdos86.NonOddVariants.properties_A,
 MathProofs.Erdos86.NonOddVariants.signature_B._proof_1_1,
 MathProofs.Erdos86.NonOddVariants.signature_B,
 MathProofs.Erdos86.NonOddVariants.signature_A._proof_1_1,
 MathProofs.Erdos86.NonOddVariants.properties_B._proof_1_1,
 MathProofs.Erdos86.NonOddVariants.properties_A._proof_1_1,
 MathProofs.Erdos86.NonOddVariants.properties_B]
MathProofs.Erdos86.NonOddVariants: union of axioms over all constants = [propext]
MathProofs.Erdos86.NonOddVariants: constants with a non-standard axiom = 0 []
wall=20.10 s maxrss=6138560 KB exit=0
exit=0
```

The printed statements match the source text of `NonOdd682.lean:60–66, 69, 76–78` and
`NonOddVariants.lean:44–50, 54, 60, 66, 70`. The `_proof_1_1` constants are the auxiliary kernel-checked
`decide +kernel` proofs.

## 6. Kernel replay

`leanchecker` re-checks every declaration of each compiled module (steps 7–8 of §3.3: exit 0, exit 0). This includes
the large `decide +kernel` terms, replayed by a separate kernel run from the oleans of step 5–6. The negative
control (step 9) shows the checker fails when a module is absent.

## 7. Independent replays

### 7.1 Lane-written cross-check (Appendix B)

This is standalone Python with no repo imports, run as `python3 -I crosscheck.py <worktree>`. It parses
`edgeMasks`/`maskA`/`maskB` from the Lean sources. It checks them against the PR's JSON witnesses and recomputes
every quantity from first principles. Complete output (exit 0):

```
sha256 NONODD-682.json        02e5acdb2bb5793f8cc8dd2e3d306d4e2bbdb60464e87b84c02fb59894eb4b48
sha256 PRIOR-NONODD-682.json  02e5acdb2bb5793f8cc8dd2e3d306d4e2bbdb60464e87b84c02fb59894eb4b48
sha256 NEW-682.json           3dea2f5d362d79238002bebedfff378d9c3daf43dc540280efd062363b88a18d
Lean edgeMasks == NONODD-682.json edge set: True
Lean edgeMasks == PRIOR-NONODD-682.json edge set: True
NEW-682.json graphs: 2
Lean maskA == NEW-682[0]: True  == NEW-682[1]: False
Lean maskB == NEW-682[0]: False  == NEW-682[1]: True
maskA vs base: added [(145, 147)] deleted [(19, 147)]
maskB vs base: added [(145, 147)] deleted [(17, 145)]
[base NonOdd682] edges=682 degsum=1364 mindeg=5 degree-hist={5: 172, 6: 84} squares=1792 square-hist={1: 295, 2: 12, 3: 1485} C4-pairs=0 signature(5;4x5,1x6)=7
[variant maskA] edges=682 degsum=1364 mindeg=4 degree-hist={4: 1, 5: 170, 6: 85} squares=1792 square-hist={1: 295, 2: 12, 3: 1485} C4-pairs=0 signature(5;4x5,1x6)=3
[variant maskB] edges=682 degsum=1364 mindeg=4 degree-hist={4: 1, 5: 170, 6: 85} squares=1792 square-hist={1: 295, 2: 12, 3: 1485} C4-pairs=0 signature(5;4x5,1x6)=4
pairwise non-isomorphic by invariants: True
ALL ASSERTIONS PASSED
exit=0
```

`C4-pairs=0` means no two vertices have ≥ 2 common neighbours. That is C4-freeness from the definition, without
using the coordinate-square reduction. It closes G2 computationally for these three graphs.

The log file of this run also has three trailing lines from an ad-hoc follow-up command about G0. They are
re-derived, with more, by the second script below.

### 7.2 Lane-written check of the paper's extra facts and transcriptions (Appendix B)

`python3 -I extra_facts.py <worktree>` checks the facts that the paper labels "computed, not formalized" (Remark 3.4)
and the construction facts of its Section 4. It also compares the paper's Appendix A mask table and variant
overrides with the Lean source. Complete output:

```
G: edges 682
G: edges per direction 0..7: [85, 85, 87, 81, 85, 85, 89, 85]
G: even squares 12 edge counts [(2, 12)]
G: even squares by (shape, uses direction 1): {('adjacent', True): 10, ('opposite', True): 2}
G: even squares (i, j, corner): [(0, 1, 16), (0, 1, 144), (1, 2, 17), (1, 2, 145), (1, 3, 17), (1, 3, 145), (1, 4, 1), (1, 4, 129), (1, 5, 17), (1, 5, 145), (1, 6, 17), (1, 6, 145)]
G0 = G - {17,19} + {145,147}: edges 682 square hist {1: 301, 3: 1491} degree hist {4: 2, 5: 168, 6: 86} C4-pairs 0
G0 odd-square: True
G and G0 differ only in direction-1 edges: True
connector sets (lower endpoints of direction-1 edges): |C| = 85 |C0| = 85 C != C0: True C0 complement size: 43
paper Appendix A table == Lean edgeMasks: True ( 256 entries )
paper overrides A == Lean maskA overrides: True {19: 75, 145: 219, 147: 62}
paper overrides B == Lean maskB overrides: True {17: 54, 145: 91, 147: 190}
ALL EXTRA CHECKS PASSED
exit=0
```

Here G0 is the odd-square graph from which `NONODD-682.md` builds G. The connector sets C and C0 are the lower
endpoints of the direction-1 edges of G and G0. |C| = |C0| = 85 ≠ 64 and C ≠ C0 are the hypotheses of the paper's
Proposition 4.1.

A one-off check confirms that the README's "zero-based source 20" is the base witness G (`16-source20.log`):

```
SOURCE-50.json type list len 50
SOURCE-50[20] edges 682 == NONODD-682.json edge set: True
sha256 SOURCE-50.json 9a0db27ddc37dac54c0b144691e74e149d5871afba9e5b9703a15147e158f081
exit=0
```

`python3 -I listing_check.py <worktree>` checks that every `def`/`theorem` shown in the paper's Lean listings
occurs verbatim in the two Lean sources. Whitespace is normalised, and the documented typesetting of `∧`, `≤`, `→`,
`^` is undone first. Complete output:

```
OK   def bit (x d : Nat) : Nat := (x / 2 ^ d) % 2
OK   def step (x d : Nat) : Nat := if bit x d = 0 then x + 2 ^ d else x - 2 ^ d
OK   def edge (x d : Nat) : Nat := bit (edgeMasks[x]!) d
OK   def degree (x : Nat) : Nat := ((List.range 8).map (edge x)).sum
OK   def square (x i j : Nat) : Nat := edge x i + edge x j + edge (step x i) j + edge (step x j) i
OK   def directions : List Nat := List.range 8
OK   def vertices : List Nat := List.range 256
OK   def canonical (x i j : Nat) : Bool := decide (i < j ∧ bit x i = 0 ∧ bit x j = 0)
OK   def starOK (x : Nat) : Bool := decide (5 ≤ degree x) && directions.all (fun i => decide (edge x i = edge (step
OK   def squaresOK (x : Nat) : Bool := directions.all (fun i => directions.all (fun j => if canonical x i j then de
OK   def squareCounts (x : Nat) : List Nat := directions.flatMap (fun i => (directions.filter (canonical x i)).map 
OK   def allCounts : List Nat := vertices.flatMap squareCounts
OK   theorem certified : vertices.all starOK = true ∧ vertices.all squaresOK = true ∧ (vertices.map degree).sum = 1
OK   theorem degree_ge_five {x : Nat} (hx : x < 256) : 5 ≤ degree x
OK   theorem square_free {x i j : Nat} (hx : x < 256) (hi : i < 8) (hj : j < 8) (hij : i < j) (hxi : bit x i = 0) (
OK   def properties (m : Nat → Nat) : Prop := vertices.all (fun v => directions.all (fun d => decide (edgeFor m v d
OK   theorem properties_A : properties maskA
OK   theorem properties_B : properties maskB
OK   theorem signature_A : degreeSignature maskA = 3
OK   theorem signature_B : degreeSignature maskB = 4
blocks=3 declarations=20 verbatim=20 leftover TeX macros=[]
exit=0
```

### 7.3 Provenance replay (the PR's own generator, on a scratch copy)

The PR's `gauge_components.py` and `alternate_max.py` write into their directory. They were copied with
`check_controls.py`, `exact_radius.py`, `pack_facets.py`, `sources.json`, `type-b-sources.json` and `orbit-masks.json`
to a scratch directory and run there, so the worktree was not modified:

```
$ python3 gauge_components.py
source 0 component size 13
source 1 component size 6
source 2 component size 11
source 3 component size 19
(exit 0)
$ python3 alternate_max.py
LITERAL NON-ODD WITNESS 29 1 1 {3: 1485, 1: 295, 2: 12}
(exit 0)
$ sha256sum NONODD-682.json <worktree>/research/erdos86-affine-seed-stability/q8-finite/NONODD-682.json
02e5acdb2bb5793f8cc8dd2e3d306d4e2bbdb60464e87b84c02fb59894eb4b48  NONODD-682.json
02e5acdb2bb5793f8cc8dd2e3d306d4e2bbdb60464e87b84c02fb59894eb4b48  .../q8-finite/NONODD-682.json
```

The witness regenerates byte for byte from the four Minamoto-cited odd-square seeds: 49 gauge states, state 29,
split direction 1.

### 7.4 GitHub CI (cross-reference only, not first-hand)

`gh run list --branch peter/erdos86-affine-stability-20261204` lists two runs for head `2b3291c98`, both
`completed success`:

* `47481073130` (push);
* `47481074930` (pull_request; it builds the PR merged into the then-current `master`).

The CI log of `47481074930` contains the same seven `depends on axioms` lines, then `Built Main`,
`Built mathproofs:exe` and `Build completed successfully (18308 jobs)`. The run cited by `NONODD-682.md`,
`47264806042` (commit `ecc263d96`), is also `success`.

## 8. Paper

The PR contained no paper (`*.tex`/`*.pdf`/`*.bib`), so a new one was written.

* **Files.** `preprints/erdos86-q8-nonodd-682/paper.tex` (442 lines) and `preprints/erdos86-q8-nonodd-682/paper.pdf`
  (8 pages).
* **Title.** "A non-odd-square 682-edge C4-free subgraph of the 8-cube, with a kernel-checked certificate".
* **Scope: exactly the Lean-verified component (§1.3, §2.2), nothing more.**
  * Theorem 3.1 (base witness) and Theorem 3.2 (two variants) state the Lean-certified facts.
  * Corollary 3.3 (pairwise non-isomorphic) is proved by hand from Lean-proved invariants (G5).
  * Remark 3.4 is explicitly labelled "computed, not formalized" (G3 and the variants' 295/1485 counts).
  * Lemma 2.2 (every 4-cycle of Q_n is a coordinate square) is proved in the text (G2).
  * The "From the Lean statements" paragraph and the "Trust base" paragraph name the bridging steps: G1 (encoded
    masks, not Mathlib `SimpleGraph`), G4 (the 1792 count is not a Lean conjunct) and the hand proofs.
  * Section 4 records the research-branch provenance of the witness and proves Proposition 4.1 by hand. It is
    marked as not needed for the verification.
  * Section 7 (Scope) disclaims ex(Q8,C4) = 682 vs 683, any upper bound, the asymptotic Erdős #86 question, and
    priority. It states that the PR's other results are outside the paper and its certificate.
  * The abstract carries the same limits.
* **Content checks (recorded in §7.2).**
  * All 20 `def`/`theorem` declarations in the paper's listings are verbatim Lean source.
  * The Appendix A mask table (256 entries) and the variant overrides equal the Lean source.
  * Every number in Remark 3.4 and Section 4 was recomputed.
  * Bibliographic metadata was checked against the arXiv API for Zhou–Ma–Yang–Ren–Yang–Li, arXiv:2611.27284v2
    (682 ≤ ex(Q8,C4) ≤ 683; ex(Q7,C4) = 304) and Minamoto, arXiv:2603.29127v5 (odd-square maximum 682 for Q8).
  * The Erdős #86 statement and citation form were checked against erdosproblems.com/86.
* **Build route.**
  * Tectonic 0.17.0, run offline (`--only-cached --untrusted`) from its local bundle cache. Nothing was installed.
  * `SOURCE_DATE_EPOCH=1796774400` (2026-12-09T00:00:00Z) only fixes PDF metadata timestamps; the printed date is
    set by `\date`.
  * Built in a scratch directory. `cmp` confirmed that `paper.tex` there is byte-identical to the committed one, and
    only `paper.pdf` was copied in, so no `.aux`/`.log`/`.out` files enter the repo.
* **Visual check.** All 8 pages were rendered with `pdftoppm -r 70` and inspected:
  * title, abstract, theorem environments, proofs and QED marks;
  * code listings (they break across pages, with no text in the margins);
  * the axiom table, the references and the 16×16 mask table.
  * No missing glyphs and no overfull lines were seen.

Recorded output (`14-paper.log`):

```
$ SOURCE_DATE_EPOCH=1796774400 tectonic --only-cached --untrusted --keep-logs paper.tex   (scratch dir; Tectonic 0.17.0)
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.out" changed ...
note: Running xdvipdfmx ...
note: Writing `paper.pdf` (88.197265625 KiB)
note: Writing `paper.log` (15.6787109375 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
exit=0 (recorded above)

$ grep -c -i -E "overfull|underfull|missing character|undefined|Token not allowed|LaTeX Warning|Font Warning" paper.log
0
Output written on paper.xdv (8 pages, 44752 bytes).

$ pdfinfo paper.pdf
Title:           A non-odd-square 682-edge C4-free subgraph of the 8-cube with a kernel-checked certificate
Author:          Derek Blair
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
Pages:           8
Page size:       612 x 792 pts (letter)
File size:       90314 bytes
PDF version:     1.5

$ pdffonts paper.pdf
name                                 type              encoding         emb sub uni object ID
------------------------------------ ----------------- ---------------- --- --- --- ---------
IHAIZV+LMRoman17-Regular             Type 1C           Custom           yes yes yes      4  0
BZIVMZ+LMMathItalic12-Regular        Type 1C           Custom           yes yes yes      5  0
IXFAWU+LMRoman12-Regular             Type 1C           WinAnsi          yes yes yes      6  0
TQTHRL+LMRoman12-Regular             Type 1C           Custom           yes yes yes      7  0
YEUUOC+LMRoman10-Regular             Type 1C           Custom           yes yes yes      8  0
AKHCZK+LMRoman10-Bold                Type 1C           Custom           yes yes yes      9  0
VDVGTR+LMMathItalic10-Regular        Type 1C           Custom           yes yes yes     10  0
CAFSZL+LMRoman10-Regular             Type 1C           WinAnsi          yes yes yes     11  0
DDIEWW+LMRoman7-Regular              Type 1C           WinAnsi          yes yes yes     12  0
FKPJSN+LMMono10-Regular              Type 1C           Custom           yes yes yes     15  0
PVTTLK+LMRoman12-Bold                Type 1C           Custom           yes yes yes     16  0
JAGKKY+LMMathItalic8-Regular         Type 1C           Custom           yes yes yes     17  0
NOMARO+LMMathSymbols8-Regular        Type 1C           Custom           yes yes yes     18  0
KPXLOM+LMRoman8-Regular              Type 1C           WinAnsi          yes yes yes     19  0
UTACNV+LMMathSymbols10-Regular       Type 1C           Custom           yes yes yes     21  0
FZDNHS+LMRoman10-Italic              Type 1C           Custom           yes yes yes     24  0
DZGKAF+LMMathExtension10-Regular     Type 1C           Custom           yes yes yes     29  0
GJMHKB+LMRoman6-Regular              Type 1C           WinAnsi          yes yes yes     30  0
NITCSQ+LMRoman10-Regular             Type 1C           Custom           yes yes yes     47  0

$ pdffonts paper.pdf | awk "NR>2 && \$(NF-4)!=\"yes\"" | wc -l   (fonts not embedded)
0

$ pdftotext paper.pdf - | grep -c $'\xEF\xBF\xBD'   (U+FFFD replacement glyphs)
0
$ pdftotext paper.pdf - | wc -w
4026

$ sha256sum paper.tex paper.pdf
7a8cb84d5c18da982ef612f760435fc110b3d7940077e1b19f1dc898ec38e889  paper.tex
60b1df4fb4375f43e7d79f6f6f9f206f3303c2337426082b9ba99c180b921186  paper.pdf
442 paper.tex
```

## 9. Changes made by this lane

* **Files added (only these three):**
  * `VERIFY-293.md` (this file);
  * `preprints/erdos86-q8-nonodd-682/paper.tex`;
  * `preprints/erdos86-q8-nonodd-682/paper.pdf`.
* **Proof sources: not changed.** No Lean file, lakefile, manifest, toolchain pin, research file or catalogue was
  modified. No build fix was needed. The three Lean files still have the SHA-256 values listed in §4.
* **Pre-commit state.** `git status --porcelain` before staging was exactly:
  ```
  ?? VERIFY-293.md
  ?? preprints/erdos86-q8-nonodd-682/
  ```
  The `lean/.lake` build directory created by the builds is git-ignored (`.gitignore:2:/lean/.lake`). Every other
  lane artifact (logs, audit file, scripts, scratch oleans, the provenance replay and the TeX build directory) lives
  outside the repository, in the lane scratchpad.
* **Commit and push.**
  * One commit on top of the PR head `2b3291c98307cbf6dc7bf83d615204fcc94be087`.
  * Before pushing, the lane checked that the remote branch head is still that commit.
  * Pushed fast-forward (no force) to `peter/erdos86-affine-stability-20261204`.
  * The PR was not merged, not taken out of draft and not commented on.

## 10. Placement (mirror rule)

* The brief asks for `VERIFY-293.md` in the worktree root, so it is there.
* The paper follows the brief's mirror rule ("preprints/ per paper") and the existing preprint layout:
  `preprints/<slug>/paper.tex` + `paper.pdf`, as in `preprints/a186424/` or `preprints/c051-a266439/`. The slug is
  `preprints/erdos86-q8-nonodd-682/`.
* No new top-level directory was created.
* The headline is FAIL and the component is a side result, so this lane did **not** add a `CONTENTS.md` catalogue
  entry, a `lean/docs/<family>.md` scope page or a `lean/formalization.yaml` record. Whether and how to catalogue it
  is left to the orchestrator.
* For comparison, earlier verify lanes kept `VERIFY-NNN.md` and `paper.*` inside the PR's research dossier (e.g.
  `research/kmedian-regular-hypercube/`). This brief's explicit "worktree root" and "preprints/" instructions take
  precedence here.

## 11. Not covered by this verification

* The asymptotic barrier theorems (§1.1) and the finite 683-edge exclusions (§1.2) were read as stated but not
  re-proved or replayed. They have no Lean artifacts, so they cannot meet the Lean bar either way.
* The `mathproofs` executable was not linked locally. Linking needs every imported module, Mathlib included,
  compiled to native code: CI ran 18,308 jobs for it, against 9,151 for the `Main` module alone. CI did link it
  (§7.4). The Lean module `Main` itself was compiled (§3.4).
* `lean4lean` and `nanoda` were not run. `leanchecker` (§6) is the kernel replay used here.

## Appendix A: `AxiomAudit.lean` (lane-written, not committed as a separate file)

```lean
import MathProofs.Erdos86.NonOdd682
import MathProofs.Erdos86.NonOddVariants

open Lean Elab Command

#check @MathProofs.Erdos86.NonOdd682.certified
#check @MathProofs.Erdos86.NonOdd682.degree_ge_five
#check @MathProofs.Erdos86.NonOdd682.square_free
#check @MathProofs.Erdos86.NonOddVariants.properties_A
#check @MathProofs.Erdos86.NonOddVariants.properties_B
#check @MathProofs.Erdos86.NonOddVariants.signature_A
#check @MathProofs.Erdos86.NonOddVariants.signature_B

#print axioms MathProofs.Erdos86.NonOdd682.certified
#print axioms MathProofs.Erdos86.NonOdd682.degree_ge_five
#print axioms MathProofs.Erdos86.NonOdd682.square_free
#print axioms MathProofs.Erdos86.NonOddVariants.properties_A
#print axioms MathProofs.Erdos86.NonOddVariants.properties_B
#print axioms MathProofs.Erdos86.NonOddVariants.signature_A
#print axioms MathProofs.Erdos86.NonOddVariants.signature_B

#print MathProofs.Erdos86.NonOddVariants.properties

run_cmd do
  let env ← getEnv
  let mods : List Name := [`MathProofs.Erdos86.NonOdd682, `MathProofs.Erdos86.NonOddVariants]
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"module {modName} not found"
    let consts : Array Name := (env.header.moduleData[idx.toNat]!).constNames
    let mut nThm : Nat := 0
    let mut nDef : Nat := 0
    let mut nAx : Nat := 0
    let mut nOpq : Nat := 0
    let mut nOther : Nat := 0
    let mut nUnsafe : Nat := 0
    let mut nPartial : Nat := 0
    let mut union : NameSet := {}
    let mut bad : Array Name := #[]
    let mut thmNames : Array Name := #[]
    for c in consts do
      let some ci := env.find? c | continue
      match ci with
      | .thmInfo _ => nThm := nThm + 1; thmNames := thmNames.push c
      | .defnInfo d =>
        nDef := nDef + 1
        if d.safety == .unsafe then nUnsafe := nUnsafe + 1
        if d.safety == .partial then nPartial := nPartial + 1
      | .axiomInfo _ => nAx := nAx + 1
      | .opaqueInfo _ => nOpq := nOpq + 1
      | _ => nOther := nOther + 1
      let axs : Array Name ← Lean.collectAxioms c
      for a in axs do
        union := union.insert a
        if !([`propext, `Classical.choice, `Quot.sound].contains a) then
          bad := bad.push c
    let unionList : List Name := union.toList
    logInfo m!"{modName}: {consts.size} constants (theorems {nThm}, defs {nDef}, axioms {nAx}, opaques {nOpq}, other {nOther}; unsafe {nUnsafe}, partial {nPartial})"
    logInfo m!"{modName}: theorems = {thmNames.toList}"
    logInfo m!"{modName}: union of axioms over all constants = {unionList}"
    logInfo m!"{modName}: constants with a non-standard axiom = {bad.size} {bad.toList}"
```

## Appendix B: lane-written Python checks (not committed as separate files)

All three scripts take the worktree root as their only argument and run with `python3 -I`, the system Python 3
standard library only. They read the repository files by path and import nothing from the repository.

### B.1 `crosscheck.py` (§7.1)

```python
#!/usr/bin/env python3
"""Independent cross-check for PR #293 Lean certificates.

Reads the Lean sources and the PR's JSON witnesses by path (no imports from the
repo), decodes the Lean vertex masks, and recomputes every certified quantity
from first principles, including general C4-freeness by common-neighbour
counting (which does not rely on "every C4 of Q_n is a coordinate square").
"""
import hashlib
import json
import re
import sys
from collections import Counter
from itertools import combinations, permutations

root = sys.argv[1]
L1 = open(f"{root}/lean/MathProofs/Erdos86/NonOdd682.lean").read()
L2 = open(f"{root}/lean/MathProofs/Erdos86/NonOddVariants.lean").read()
J_prior = f"{root}/research/erdos86-affine-seed-stability/q8-finite/NONODD-682.json"
J_prior2 = f"{root}/research/erdos86-affine-seed-stability/q8-facet-local/PRIOR-NONODD-682.json"
J_new = f"{root}/research/erdos86-affine-seed-stability/q8-facet-local/NEW-682.json"

def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()

body = re.search(r"def edgeMasks : Array Nat := #\[(.*?)\]", L1, re.S).group(1)
masks = [int(t) for t in re.findall(r"\d+", body)]
assert len(masks) == 256, len(masks)
assert all(0 <= m < 256 for m in masks)

def overrides(name):
    m = re.search(rf"def {name} \(v : Nat\) : Nat :=\s*(.*?)edgeMasks\[v\]!", L2, re.S).group(1)
    return {int(v): int(x) for v, x in re.findall(r"if v = (\d+) then (\d+)", m)}

ovA, ovB = overrides("maskA"), overrides("maskB")

def mask_fn(ov):
    return [ov.get(v, masks[v]) for v in range(256)]

def edges_of(ms):
    # symmetric check exactly as Lean's starOK / properties first conjunct
    for x in range(256):
        for d in range(8):
            assert (ms[x] >> d) & 1 == (ms[x ^ (1 << d)] >> d) & 1, (x, d)
    return {tuple(sorted((x, x ^ (1 << d)))) for x in range(256) for d in range(8) if (ms[x] >> d) & 1}

def load(p):
    return {tuple(sorted(e)) for e in json.load(open(p))}

def analyse(E, label):
    assert all(0 <= u < v < 256 and bin(u ^ v).count("1") == 1 for u, v in E)
    N = [set() for _ in range(256)]
    for u, v in E:
        N[u].add(v); N[v].add(u)
    deg = [len(N[x]) for x in range(256)]
    dh = Counter(deg)
    # general C4-freeness: no two distinct vertices share >= 2 neighbours
    c4 = sum(1 for a, b in combinations(range(256), 2) if len(N[a] & N[b]) >= 2)
    sq = Counter()
    nsq = 0
    for i, j in combinations(range(8), 2):
        for x in range(256):
            if (x >> i) & 1 or (x >> j) & 1:
                continue
            u, v = x ^ (1 << i), x ^ (1 << j)
            w = u ^ (1 << j)
            sq[sum(e in E for e in ((x, u), (x, v), (u, w), (v, w)))] += 1
            nsq += 1
    sig = sum(1 for v in range(256)
              if deg[v] == 5 and sum(deg[w] == 5 for w in N[v]) == 4 and sum(deg[w] == 6 for w in N[v]) == 1)
    print(f"[{label}] edges={len(E)} degsum={sum(deg)} mindeg={min(deg)} degree-hist={dict(sorted(dh.items()))} "
          f"squares={nsq} square-hist={dict(sorted(sq.items()))} C4-pairs={c4} signature(5;4x5,1x6)={sig}")
    return dict(edges=len(E), dh=dh, sq=sq, c4=c4, sig=sig, N=N, deg=deg)

print("sha256 NONODD-682.json       ", sha(J_prior))
print("sha256 PRIOR-NONODD-682.json ", sha(J_prior2))
print("sha256 NEW-682.json          ", sha(J_new))

E0 = edges_of(masks)
EA = edges_of(mask_fn(ovA))
EB = edges_of(mask_fn(ovB))
prior = load(J_prior)
prior2 = load(J_prior2)
news = [{tuple(sorted(e)) for e in G} for G in json.load(open(J_new))]
print("Lean edgeMasks == NONODD-682.json edge set:", E0 == prior)
print("Lean edgeMasks == PRIOR-NONODD-682.json edge set:", E0 == prior2)
print("NEW-682.json graphs:", len(news))
print("Lean maskA == NEW-682[0]:", EA == news[0], " == NEW-682[1]:", EA == news[1])
print("Lean maskB == NEW-682[0]:", EB == news[0], " == NEW-682[1]:", EB == news[1])
print("maskA vs base: added", sorted(EA - E0), "deleted", sorted(E0 - EA))
print("maskB vs base: added", sorted(EB - E0), "deleted", sorted(E0 - EB))

R0 = analyse(E0, "base NonOdd682")
RA = analyse(EA, "variant maskA")
RB = analyse(EB, "variant maskB")

# Lean `certified`: degree sum 1364, counts of 1/2/3-edge squares 295/12/1485
assert sum(R0["deg"]) == 1364 and R0["sq"][1] == 295 and R0["sq"][2] == 12 and R0["sq"][3] == 1485
assert R0["sq"][4] == 0 and min(R0["deg"]) >= 5 and R0["c4"] == 0
for R in (RA, RB):
    assert sum(R["deg"]) == 1364 and R["dh"] == Counter({4: 1, 5: 170, 6: 85})
    assert R["sq"][4] == 0 and R["sq"][2] == 12 and R["c4"] == 0
assert RA["sig"] == 3 and RB["sig"] == 4

# Non-isomorphism: base has min degree 5, variants have a degree-4 vertex;
# A and B differ in the (isomorphism-invariant) signature.  Also confirm no
# hypercube automorphism maps A to B (stronger statement is graph non-isomorphism).
print("pairwise non-isomorphic by invariants:",
      min(R0["deg"]) == 5 and RA["dh"][4] == 1 and RB["dh"][4] == 1 and RA["sig"] != RB["sig"])
print("ALL ASSERTIONS PASSED")
```

### B.2 `extra_facts.py` (§7.2)

```python
#!/usr/bin/env python3
"""Lane-written check of the extra (non-Lean) facts quoted in the paper, Remark 3.4 and Section 4,
and of the paper's transcription of the Lean masks (Appendix A and the variant overrides).

Usage: python3 -I extra_facts.py <worktree-root>
Reads the Lean sources and preprints/erdos86-q8-nonodd-682/paper.tex by path; imports nothing from the repo.
"""
import re
import sys
from collections import Counter
from itertools import combinations

root = sys.argv[1]
L1 = open(f"{root}/lean/MathProofs/Erdos86/NonOdd682.lean").read()
L2 = open(f"{root}/lean/MathProofs/Erdos86/NonOddVariants.lean").read()
TEX = open(f"{root}/preprints/erdos86-q8-nonodd-682/paper.tex").read()

masks = [int(t) for t in re.findall(r"\d+", re.search(r"def edgeMasks : Array Nat := #\[(.*?)\]", L1, re.S).group(1))]
assert len(masks) == 256


def overrides(name):
    m = re.search(rf"def {name} \(v : Nat\) : Nat :=\s*(.*?)edgeMasks\[v\]!", L2, re.S).group(1)
    return {int(v): int(x) for v, x in re.findall(r"if v = (\d+) then (\d+)", m)}


ovA, ovB = overrides("maskA"), overrides("maskB")


def edges_of(ms):
    for x in range(256):
        for d in range(8):
            assert (ms[x] >> d) & 1 == (ms[x ^ (1 << d)] >> d) & 1
    return {(min(x, x ^ (1 << d)), max(x, x ^ (1 << d))) for x in range(256) for d in range(8) if (ms[x] >> d) & 1}


def direction(e):
    return (e[0] ^ e[1]).bit_length() - 1


def squares(E):
    """Yield (i, j, corner, [edges of the square in G])."""
    for i, j in combinations(range(8), 2):
        for x in range(256):
            if (x >> i) & 1 or (x >> j) & 1:
                continue
            u, v = x ^ (1 << i), x ^ (1 << j)
            w = u ^ (1 << j)
            sq = [(x, u), (x, v), (u, w), (v, w)]
            yield i, j, x, [e for e in sq if e in E]


def stats(E):
    deg = Counter()
    for a, b in E:
        deg[a] += 1
        deg[b] += 1
    dh = Counter(deg[x] for x in range(256))
    sh = Counter(len(s) for _, _, _, s in squares(E))
    N = [set() for _ in range(256)]
    for a, b in E:
        N[a].add(b)
        N[b].add(a)
    c4 = sum(1 for a, b in combinations(range(256), 2) if len(N[a] & N[b]) >= 2)
    return dh, sh, c4


G = edges_of(masks)
print("G: edges", len(G))
print("G: edges per direction 0..7:", [sum(1 for e in G if direction(e) == d) for d in range(8)])

even = [(i, j, x, s) for i, j, x, s in squares(G) if len(s) % 2 == 0]
kinds = Counter()
for i, j, x, s in even:
    assert len(s) == 2
    shared = set(s[0]) & set(s[1])
    kinds[("adjacent" if shared else "opposite", 1 in (i, j))] += 1
print("G: even squares", len(even), "edge counts", sorted(Counter(len(s) for *_, s in even).items()))
print("G: even squares by (shape, uses direction 1):", dict(sorted(kinds.items())))
print("G: even squares (i, j, corner):", [(i, j, x) for i, j, x, _ in even])

G0 = (G - {(17, 19)}) | {(145, 147)}
assert (17, 19) in G and (145, 147) not in G
assert direction((17, 19)) == 1 and direction((145, 147)) == 1
dh0, sh0, c40 = stats(G0)
print("G0 = G - {17,19} + {145,147}: edges", len(G0), "square hist", dict(sorted(sh0.items())),
      "degree hist", dict(sorted(dh0.items())), "C4-pairs", c40)
print("G0 odd-square:", all(k % 2 == 1 for k in sh0))
print("G and G0 differ only in direction-1 edges:", all(direction(e) == 1 for e in G ^ G0))

C = {e[0] for e in G if direction(e) == 1}
C0 = {e[0] for e in G0 if direction(e) == 1}
print("connector sets (lower endpoints of direction-1 edges): |C| =", len(C), "|C0| =", len(C0),
      "C != C0:", C != C0, "C0 complement size:", 128 - len(C0))

# Paper transcription checks
tab = re.search(r"\\section\{The mask table of.*?\\midrule(.*?)\\bottomrule", TEX, re.S).group(1)
rows = [r for r in tab.split("\\\\") if "&" in r]
paper_masks = []
for r in rows:
    cells = [c.strip() for c in r.split("&")]
    start = int(re.sub(r"\D", "", cells[0]))
    assert start == len(paper_masks), (start, len(paper_masks))
    paper_masks += [int(c) for c in cells[1:]]
print("paper Appendix A table == Lean edgeMasks:", paper_masks == masks, "(", len(paper_masks), "entries )")
pa = {int(v): int(x) for v, x in re.findall(r"M_A\((\d+)\)\s*=\s*(\d+)", TEX)}
pb = {int(v): int(x) for v, x in re.findall(r"M_B\((\d+)\)\s*=\s*(\d+)", TEX)}
print("paper overrides A == Lean maskA overrides:", pa == ovA, pa)
print("paper overrides B == Lean maskB overrides:", pb == ovB, pb)

ok = (len(G) == 682 and len(even) == 12 and kinds == Counter({("adjacent", True): 10, ("opposite", True): 2})
      and len(G0) == 682 and all(k % 2 == 1 for k in sh0) and c40 == 0 and len(C) == len(C0) == 85 and C != C0
      and paper_masks == masks and pa == ovA and pb == ovB)
print("ALL EXTRA CHECKS PASSED" if ok else "SOME EXTRA CHECK FAILED")
sys.exit(0 if ok else 1)
```

### B.3 `listing_check.py` (§7.2)

```python
#!/usr/bin/env python3
"""Check that every def/theorem shown in the paper's leancode listings is verbatim Lean source
(modulo whitespace and the documented typesetting of the Unicode connectives)."""
import re, sys
root = sys.argv[1]
src = open(f"{root}/lean/MathProofs/Erdos86/NonOdd682.lean").read() + "\n" + \
      open(f"{root}/lean/MathProofs/Erdos86/NonOddVariants.lean").read()
tex = open(f"{root}/preprints/erdos86-q8-nonodd-682/paper.tex").read()
norm = lambda t: re.sub(r"\s+", " ", t).strip()
nsrc = norm(src)
def detex(t):
    for a, b in [(r"\AND{}", "∧"), (r"\LE{}", "≤"), (r"\TO{}", "→"), (r"\caret{}", "^"), (r"\ind", " "), (r"\iind", " "),
                 (r"\vspace{3pt}", " "), (r"\_", "_"), (r"\{", "{"), (r"\}", "}"), (r"\%", "%"), (r"\#", "#"), (r"\&", "&")]:
        t = t.replace(a, b)
    return t
blocks = re.findall(r"\\begin\{leancode\}(.*?)\\end\{leancode\}", tex, re.S)
leftover_macros = set()
total = ok = 0
for b in blocks:
    t = detex(b)
    leftover_macros |= set(re.findall(r"\\[A-Za-z]+", t))
    decls = re.split(r"(?=\b(?:def|theorem) )", t)
    for d in decls:
        d = norm(d)
        if not d:
            continue
        total += 1
        hit = d in nsrc
        ok += hit
        print(("OK   " if hit else "MISS ") + d[:110])
print(f"blocks={len(blocks)} declarations={total} verbatim={ok} leftover TeX macros={sorted(leftover_macros)}")
sys.exit(0 if ok == total and not leftover_macros else 1)
```

## Appendix C: `build_main_seq.sh` (lane-written, not committed as a separate file; §3.4)

`main-deps-order.txt` holds the 102 local modules of Main's import closure in topological order. It runs from
`MathProofs.SeamB.A186424.Solution` to `Mathproofs`, and excludes `Main` and the two PR modules.

```bash
#!/usr/bin/env bash
# Sequential (one module per lake invocation) build of Main.lean's local imports,
# in topological order, then Main itself. Verification lane math-verify-293.
set -u
S=/tmp/claude-1000/s/332834268312/scratchpad
W=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-293/lean
LOG=$S/logs/11-main-seq-build.log
SUM=$S/logs/11-main-seq-summary.tsv
export PATH=$HOME/.elan/bin:$PATH
cd "$W" || exit 99
: > "$LOG"; : > "$SUM"
n=0
while read -r m; do
  [ -z "$m" ] && continue
  n=$((n+1))
  echo "=== [$n] lake build +$m" >> "$LOG"
  start=$(date +%s.%N)
  /usr/bin/time -f 'maxrss_kb=%M' -o "$S/logs/.rss" lake build "+$m" >> "$LOG" 2>&1
  rc=$?
  end=$(date +%s.%N)
  printf '%s\t%s\t%.1f\t%s\n' "$n" "$m" "$(echo "$end - $start" | bc)" "$(cat $S/logs/.rss)" >> "$SUM"
  echo "=== [$n] exit=$rc" >> "$LOG"
  if [ $rc -ne 0 ]; then echo "FAILED at $m (exit $rc)" >> "$SUM"; exit $rc; fi
done < "$S/main-deps-order.txt"
echo "=== [Main] lake build +Main" >> "$LOG"
start=$(date +%s.%N)
/usr/bin/time -f 'maxrss_kb=%M' -o "$S/logs/.rss" lake build +Main >> "$LOG" 2>&1
rc=$?
end=$(date +%s.%N)
printf '%s\t%s\t%.1f\t%s\n' "Main" "Main" "$(echo "$end - $start" | bc)" "$(cat $S/logs/.rss)" >> "$SUM"
echo "=== [Main] exit=$rc" >> "$LOG"
echo "MAIN_EXIT=$rc" >> "$SUM"
exit $rc
```
