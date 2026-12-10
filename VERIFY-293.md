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

## Verdict history

| Date | Lane | Verdict |
|---|---|---|
| 2026-12-09 | `math-verify-293` | **FAIL (headline)**; component PASS (682-edge non-odd C4-free Q8 witness certificates). Record: the original verdict below and §1–§11, kept as written apart from dated forward notes. |
| 2026-12-10 | `math-formalize-293` | **PARTIAL.** Lean definitions and statements for all 24 headline barrier claims of PROOF.md, SPECTRAL.md and WEIGHT-BLOCKS.md. 7 of the 24 are proved: PROOF.md Theorem 3 (all four claims) and WEIGHT-BLOCKS.md (all three claims). A Lean proof that the square-free predicate is exactly C4-freeness is also added. The other 17 statements (PROOF.md Theorems 1, 2, 4–7; SPECTRAL.md) and the 33 finite Q8 "682 vs 683" paragraphs remain without Lean proof. Record: §12. |
| 2026-12-10 | `math-formalize2-293` | **PARTIAL.** PROOF.md Theorem 2 (the exact extension optimum for the transitive seed) is now proved against its unchanged statement, so 8 of the 24 headline statements are proved. The rank step of Theorem 1 (`B + Bᵀ = J + I`, rank at least `d − 1`, `2·rank B ≥ d − 1`) is proved as a standalone lemma; Theorem 1 itself is not. 16 statements (PROOF.md Theorems 1, 4–7; SPECTRAL.md) and the 33 finite Q8 paragraphs remain without Lean proof. Record: §13. |
| 2026-12-10 | `math-formalize3-293` | **PARTIAL.** PROOF.md Theorem 1 (stability of the affine odd-square seed of any tournament) and all three claims of Theorem 4 (block-affine seeds: no deletions, the explicit bound, and the rate, with `C = 70`) are now proved against their unchanged statements, so 12 of the 24 headline statements are proved. The proofs replace the notes' sorted-outdegree estimates by a Kraft-type inequality and a quadratic mass bound, reach smaller constants, and then weaken them to the stated ones. 12 statements (the unnumbered theorem and Theorems 6–7 of PROOF.md; SPECTRAL.md) and the 33 finite Q8 paragraphs remain without Lean proof. Record: §14. |

## Original verdict (`math-verify-293`, 2026-12-09): **FAIL (headline)**. The Lean-verified component passes at its own scope, and the paper PDF is made at that scope.

> *Status note, 2026-12-10.* This section is the verify lane's verdict on the PR as submitted, kept as written. The
> formalize lane has since added Lean statements of the headline claims and proofs of some of them. See the verdict
> history above, §12, §13 and §14.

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

> *Update, 2026-12-10 (§12.4).* The Lean column describes the PR as submitted. Every row of this table is now stated
> in Lean, in `lean/MathProofs/Erdos86/Barriers/Statements.lean`. The `PROOF.md` Thm 3 and `WEIGHT-BLOCKS.md` rows are
> proved in full; the other rows are statements only.
>
> *Update, 2026-12-10 (§13).* The `PROOF.md` Thm 2 row is now proved as well (`transitive_exact`). For Thm 1, only
> the rank step of its proof is proved, as a standalone lemma.
>
> *Update, 2026-12-10 (§14).* The `PROOF.md` Thm 1 and Thm 4 rows are now proved as well: `affine_stability`, and
> `block_affine_noDeletions`, `block_affine_explicit` and `block_affine_rate`.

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
* *Update, 2026-12-10 (§12).* `lean/MathProofs/Erdos86/Barriers/Statements.lean` now states every headline barrier
  claim of §1.1 as a Lean proposition, and 7 of the 24 are proved. The finite claims of §1.2 are still not stated in
  Lean.
* *Update, 2026-12-10 (§13).* 8 of the 24 are now proved: `Theorem2` was added.
* *Update, 2026-12-10 (§14).* 12 of the 24 are now proved: `Theorem1` and the three `Theorem4` propositions were
  added.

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

> *Update, 2026-12-10.* The formalize lane revised this paper to cover the barrier theorems now proved in Lean
> (§12.8). The facts below describe the 2026-12-09 version (8 pages); the revised version has 14 pages.
>
> *Update, 2026-12-10 (§13.7).* A second revision adds PROOF.md Theorem 2 and the rank step of Theorem 1. It has 16
> pages.
>
> *Update, 2026-12-10 (§14.7).* A third revision adds PROOF.md Theorems 1 and 4. It has 19 pages.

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

> *Note.* This section describes the verify lane. The formalize lanes did change Lean files; see §12.2, §13.2 and §14.2.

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

> *Update, 2026-12-10 (§12).* The asymptotic barrier theorems of §1.1 are now stated in Lean, and PROOF.md Theorem 3
> and all three WEIGHT-BLOCKS.md claims are proved. The formalize lane's default-target `lake build` also linked the
> `mathproofs` executable locally (§12.6).
>
> *Update, 2026-12-10 (§13).* PROOF.md Theorem 2 is now proved too, and so is the rank step of the proof of Theorem 1.
>
> *Update, 2026-12-10 (§14).* PROOF.md Theorems 1 and 4 are now proved as well.

* The asymptotic barrier theorems (§1.1) and the finite 683-edge exclusions (§1.2) were read as stated but not
  re-proved or replayed. They have no Lean artifacts, so they cannot meet the Lean bar either way.
* The `mathproofs` executable was not linked locally. Linking needs every imported module, Mathlib included,
  compiled to native code: CI ran 18,308 jobs for it, against 9,151 for the `Main` module alone. CI did link it
  (§7.4). The Lean module `Main` itself was compiled (§3.4).
* `lean4lean` and `nanoda` were not run. `leanchecker` (§6) is the kernel replay used here.

## 12. Formalization lane `math-formalize-293` (2026-12-10): **PARTIAL**

> *Forward note, 2026-12-10.* A second tranche, `math-formalize2-293`, has since proved `Theorem2` and the rank step
> of Theorem 1. §13 records it, and §13.8 supersedes the gap table of §12.9. This section is kept as the record of
> the first tranche. A third tranche, `math-formalize3-293`, has since proved `Theorem1` and the three `Theorem4`
> propositions; §14 records it, and §14.8 is the current gap table.

* **Lane:** `math-formalize-293` (brief `/tmp/brief-math-formalize-293.md`), 2026-12-10, machine `nibbles`.
  Formalizer: Claude Code (Claude Opus 5.5).
* **Start state:**
  * the worktree was clean, detached at `3a9bfada44e99f7ab3ccdf4a822333d87eb39ea3` (the verify lane's commit);
  * `git ls-remote` showed the same head for `peter/erdos86-affine-stability-20261204`;
  * PR #293 was open and draft.
* **Task (brief).** Formalize the headline claims, in priority order:
  1. faithful Lean definitions and statements of PROOF.md Theorems 1–7, SPECTRAL.md and WEIGHT-BLOCKS.md;
  2. proofs, the most tractable first;
  3. the finite Q8 682-vs-683 claims, only after a headline theorem is proved.

  If full formalization is infeasible, deliver the largest faithful increment, name the remaining gap and report
  PARTIAL.

### 12.1 Verdict: **PARTIAL**

**Done:**
* Lean definitions of:
  * the hypercube `Q_n`, coordinate squares, square-freeness, density and the deletion fraction;
  * every seed family and every edge-rule class the notes use (§12.3).
* A Lean proof that the square-free predicate is exactly C4-freeness in Mathlib's sense, and that the edge
  encoding gives the hypercube (`C4Free`).
* Lean statements (`Prop` definitions) of all 24 headline claims of PROOF.md, SPECTRAL.md and WEIGHT-BLOCKS.md
  (§12.4).
* Lean proofs of 7 of them:
  * all four claims of PROOF.md Theorem 3, the alternating-layer seed: it is square-free, it has half the edges, the
    stability bound, and the exact extension maximum;
  * all three claims of WEIGHT-BLOCKS.md: the density bound, the approximate (sequence) statement, and the
    single-block exact maximum.
* A fresh build, `#print axioms`, a constant sweep and a `leanchecker` replay of all of it. All are clean
  (§12.6–§12.7).

**Not done** (the remaining gap, §12.9):
* 17 of the 24 statements have no Lean proof:
  * PROOF.md Theorem 1 and Theorem 2;
  * Theorem 4 (3 claims) and the unnumbered square-free affine seed theorem;
  * Theorem 6 (2 claims) and Theorem 7 (5 claims);
  * all 4 SPECTRAL.md claims.
* The 33 finite Q8 "682 vs 683" paragraphs of §1.2 are not stated in Lean.

**Headline status.** The PR title names affine, quadratic and Fourier construction barriers, and §1 also counts the
block Hamming-weight barrier of `WEIGHT-BLOCKS.md` as a headline claim. In Lean:
* the block Hamming-weight barrier is fully proved;
* of the affine barriers, only Theorem 3 (the alternating-layer seed) is proved;
* the quadratic and Fourier-spectral barriers are stated only.

The original FAIL verdict on the PR as submitted stands as history. With this lane's additions, the branch reaches
"Lean proof verified" for the components listed above, and not for the rest.

### 12.2 Changes made by this lane

| Commit | Content |
|---|---|
| `3ea33bdd9` | `Cube.lean`, `Seeds.lean`, `Statements.lean`, `WeightBlocksExact.lean`; 4 import lines in `lean/Main.lean` |
| `e4c3795c1` | `LayerSeed.lean`, `LayerDensity.lean` (PROOF.md Theorem 3); 2 import lines |
| `1b5cc6877` | `WeightBlocksDensity.lean` (WEIGHT-BLOCKS.md density bound); 1 import line |
| `78a027b94` | `C4Free.lean` (square-free iff C4-free); `Statements.lean` module doc; 1 import line |
| `f161bf1d2` | `WeightBlocks_approximate`: statement (`Statements.lean`) and proof (`WeightBlocksDensity.lean`) |
| this commit | this §12, the verdict history, dated notes in §1.1, §2.1, §8, §9 and §11, Appendices D–E; revised `paper.tex` and `paper.pdf` |

All Lean files are new, in `lean/MathProofs/Erdos86/Barriers/` (2,256 lines):

| Module | Lines | Contents |
|---|---|---|
| `Cube` | 154 | `cubeEdges`, `IsFullSquare`, `SquareFree`, `density`; counting lemmas (Pascal, edges per direction) |
| `Seeds` | 123 | seed families and edge-rule classes (§12.3) |
| `Statements` | 232 | the 24 claims as `Prop`s (§12.4) |
| `WeightBlocksExact` | 204 | `weightBlocks_singleBlockExact` |
| `LayerSeed` | 417 | `layerSeed_squareFree`, `layerSeed_half`, `layerSeed_exact` (Hall's theorem for level matchings) |
| `LayerDensity` | 315 | `layerSeed_density` |
| `WeightBlocksDensity` | 574 | `weightBlocks_density`, `density_le_blockWeight_edit`, `weightBlocks_approximate` |
| `C4Free` | 237 | `toGraph`, `flipCoord`, `cubeGraph_adj_iff`, `squareFree_iff_cycleGraph_free` |

* **`lean/Main.lean`.** 8 import lines were added after `import MathProofs.Erdos86.NonOddVariants`. The default
  target therefore builds every module. CI runs `leanprover/lean-action@v1` with `lake-package-directory: lean`, so
  it builds them too.
* **Nothing else changed.** No lakefile, manifest, toolchain pin, research file or catalogue file was touched, and
  nothing was installed.
* **Pushes.** Every push fast-forwarded `peter/erdos86-affine-stability-20261204`, and only after `git ls-remote`
  showed the remote head equal to the new commit's parent. The PR was not merged, stayed draft, and was not
  commented on.

### 12.3 Definitions and their fidelity

A vertex of `Q_n` is a `Finset (Fin n)`, the set of coordinates equal to one. The edge joining `x` and `x ∪ {i}`
(with `i ∉ x`) is the pair `(i, x)`: its direction and lower endpoint. A graph is a
`Finset (Fin n × Finset (Fin n))`. The notes write `m = 2^(n-1)`, `R = #(E(S) \ E(G))`, `δ = R/(nm)` and
`ρ(G) = #E(G)/(nm)`.

| Notes | Lean | Fidelity |
|---|---|---|
| edges of `Q_n` | `cubeEdges n = univ.filter (fun e => e.1 ∉ e.2)` | in bijection with the cube's edges. `cubeGraph_adj_iff`: in `toGraph (cubeEdges n)`, `u` and `v` are adjacent iff `v = flipCoord i u` for some `i` |
| square-free, C4-free | `SquareFree E`: no `i ≠ j` and `x ∌ i, j` with `(i, x)`, `(j, x)`, `(j, insert i x)`, `(i, insert j x)` all in `E` | `squareFree_iff_cycleGraph_free`: for `E ⊆ cubeEdges n`, `SquareFree E ↔ (cycleGraph 4).Free (toGraph E)` (Mathlib: no injective homomorphic copy of the 4-cycle) |
| `ρ(G)` | `density E = E.card / (n * 2 ^ (n - 1))` in `ℝ` | exact. For `n = 0`, Lean's `x / 0 = 0` gives 0; every statement that divides by `n` assumes `0 < n` |
| `δ` | `deletionFraction S G = (S \ G).card / (n * 2 ^ (n - 1))` | exact |
| affine seed, `f_i(x) = b_i + Σ_{j≠i} a_ij x_j = 1` | `affineSeed a b`: `(i, x)` is kept iff `b i + Σ_{j ∈ x} a i j = 1` in `ZMod 2` | evaluated at the lower endpoint, where `x_i = 0`; this is the notes' convention `a_ii = 0` |
| tournament, `a_ij + a_ji = 1` | `IsTournament a`: `a i i = 0`, and `a i j + a j i = 1` for `i ≠ j` | exact |
| transitive tournament | `IsTransitiveTournament a`: `a i j = if σ i < σ j then 1 else 0` for a bijection `σ` | exact |
| alternating-layer seed | `layerSeed n p`: the edges `(i, x)` with `x.card % 2 = p % 2` | exact; `p : ℕ`, and only its parity matters |
| block-affine seed | `IsBlockAffineSeed S`: `S = affineSeed (blockAffineMatrix blk T) b`, with `blk` surjective, `T` a tournament on the blocks and `a_ij = 1` inside a block | as in PROOF.md:206–214 |
| `k₀` (identically empty directions) | `(emptyDirections S).card` | exact |
| block Hamming-weight description | `IsBlockWeightDescription blk H`: `H ⊆ cubeEdges n`, and for each direction `i` membership of `(i, x)` is `g_i (blockWeights blk x)` at every lower endpoint `x ∌ i` | bit `i` is excluded from its own block automatically. "`b` nonempty blocks" is `Function.Surjective blk` |
| Boolean function of `r` linear forms (Theorem 7) | `DirFunOfLinearForms G r i` | a Boolean function of at most `r` `F₂`-linear forms of `x` |
| quadratic Boolean predicate (Theorem 7) | `DirQuadratic G i`, through `quadForm` (`c₀ + Σ c_j x_j + Σ_{j<k} Q_jk x_j x_k`) | degree at most 2 over `F₂` |
| membership in `k` affine cosets (SPECTRAL) | `DirFunOfCosets G k i` | at most `k` cosets, of any codimension |
| Fourier algebra norm (SPECTRAL) | `algebraNorm G i`: the sum over `S ⊆ [n] \ {i}` of the absolute values of `fourierCoeff G i S` | the normalized `ℓ¹` Fourier norm of the direction-`i` predicate, as a function of the other `n - 1` bits |

### 12.4 Statements (`Statements.lean`) and status

Two idioms are used throughout:
* A claim of the form `O(·)` carries an explicit universal constant `∃ C`.
* A claim of the form "limsup ≤ 1/2" about graphs `G t ⊆ Q_(dim t)` reads: for every `ε > 0`, eventually
  `density (G t) ≤ 1/2 + ε`. Since densities lie in `[0, 1]`, this is equivalent to limsup ≤ 1/2.

| Lean `Prop` | Source | Status |
|---|---|---|
| `Theorem1` | PROOF.md:30–35 (Theorem 1) | stated only |
| `Theorem2` | PROOF.md:105–111 (Theorem 2; maximum over all affine constants `b`) | stated only |
| `Theorem3_seedSquareFree` | PROOF.md:169–173 | **proved**: `layerSeed_squareFree` (`LayerSeed`) |
| `Theorem3_half` | PROOF.md:169–172 | **proved**: `layerSeed_half` (`LayerSeed`) |
| `Theorem3_density` | PROOF.md:175–179 (Theorem 3) | **proved**: `layerSeed_density` (`LayerDensity`) |
| `Theorem3_exact` | PROOF.md:180–181 | **proved**: `layerSeed_exact` (`LayerSeed`) |
| `Theorem4_noDeletions` | PROOF.md:216–218 (Theorem 4) | stated only |
| `Theorem4_explicit` | PROOF.md:257–262 ("the explicit bound") | stated only |
| `Theorem4_rate` | PROOF.md:218–219 | stated only |
| `Theorem5` | PROOF.md:271–281 (unnumbered theorem) | stated only |
| `Theorem6` | PROOF.md:341–348 (Theorem 6) | stated only |
| `Theorem6_particular` | PROOF.md:349–353 | stated only |
| `Theorem7_linearForms` | PROOF.md:422–425 (Theorem 7) | stated only |
| `Theorem7_quadratic` | PROOF.md:425–428 | stated only |
| `Theorem7_constantGrowth` | PROOF.md:519 | stated only |
| `Theorem7_quadraticRate` | PROOF.md:520–523 | stated only |
| `Theorem7_approximate` | PROOF.md:562–575 | stated only |
| `Spectral_main` | SPECTRAL.md:13–16 | stated only |
| `Spectral_bounded` | SPECTRAL.md:16–18 | stated only |
| `Spectral_linear` | SPECTRAL.md:19–22 | stated only |
| `Spectral_cosets` | SPECTRAL.md:24–27 | stated only |
| `WeightBlocks_density` | WEIGHT-BLOCKS.md:17–21 | **proved**: `weightBlocks_density` (`WeightBlocksDensity`) |
| `WeightBlocks_approximate` | WEIGHT-BLOCKS.md:22–24 and 64–65 | **proved**: `weightBlocks_approximate` (`WeightBlocksDensity`) |
| `WeightBlocks_singleBlockExact` | WEIGHT-BLOCKS.md:24–26 | **proved**: `weightBlocks_singleBlockExact` (`WeightBlocksExact`) |

Fidelity notes:
* **Checked against the source text.** Each `Prop` was compared with the quoted text, including its hypotheses:
  * `Theorem2` maximizes over all affine constants `b`, as the notes do.
  * `Theorem5` quantifies over every square-free affine seed, with no odd-square or block hypothesis
    (PROOF.md:271–274).
  * `Theorem7_approximate` does not require the quadratic description `H t` to be square-free.
  * `WeightBlocks_density` does not require `H` to be square-free, and `G` may add edges outside `H`, as the notes
    allow (WEIGHT-BLOCKS.md:62–63).
* **`WeightBlocks_approximate`** follows the notes' "In particular" sentence. Its hypotheses are `b t / dim t → 0`
  and `#(G t Δ H t) / (n 2^(n-1)) → 0`, plus a block description and square-freeness for every `t`. No separate
  hypothesis `dim t → ∞` is imposed.
* **Not separately stated:**
  * the "In particular" and "Thus" sentences of PROOF.md:36–41, 112–114, 220–221, 282–284 and 354–357. Each
    follows at once from the quantitative statement it accompanies;
  * intermediate lemmas, for example odd squares ⇔ tournament (PROOF.md:23–25), the quadratic bias lemma (used at
    PROOF.md:569) and the supersaturation variant (PROOF.md:525–560);
  * PROOF.md §"Exact controls" (327–333), which describes numerical replays and makes no mathematical claim.

### 12.5 Proofs: method and deviations from the notes

* **`layerSeed_squareFree`, `layerSeed_half`.**
  * A square with lower corner of weight `k` uses the transitions `k → k+1` and `k+1 → k+2` twice each, and the seed
    keeps exactly one of these transitions.
  * Half the edges: transition `k → k+1` has `n·C(n-1, k)` edges, and the alternating sum vanishes for `n ≥ 2`.
* **`layerSeed_exact`.**
  * Upper bound: without deletions, the added edges in a discarded transition form a matching between levels `k` and
    `k+1`.
  * Construction: such matchings stay square-free. Hall's theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`)
    on the biregular inclusion graph gives a matching of size `min(C(n,k), C(n,k+1))` (`exists_level_matching`).
* **`layerSeed_density`.**
  * Each ordered pair of added edges at a common vertex is charged to the deleted edge of the square they span, the
    other direction and an orientation bit. This gives `Σ_v a_v(a_v − 1) ≤ 2nR`; the notes use `R(n−1) ≥ Σ C(a_v, 2)`.
  * Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) then gives `A² ≤ 2^(n-1)(A + nR)` and the stated bound.
  * `n = 1` is handled separately: the density is at most 1 and the right-hand side is at least 3/2.
  * The same algebra yields `√δ` in place of `√(2δ)`; Lean proves the bound in the notes' form `√(2δ)`.
* **`weightBlocks_density`.**
  * Slice the cube by the outside assignment and the inside weight of each block (`sum_slice`) and apply Pascal's
    rule (`pascal_sum`).
  * Count the full squares of `H` through an injective code into `H \ G` (`sqCode`, `card_fullSquares_le`).
  * Apply Cauchy–Schwarz per block (`block_count_le`) and across blocks (`Real.sum_sqrt_mul_sqrt_le`).
  * The proof carries `s` where the notes carry `s − 1`. This is harmless because `Σ s = n`; the theorem proved is
    exactly the stated bound.
  * The proof does not use the hypotheses `Function.Surjective blk` and `G ⊆ cubeEdges n`; both are bound as `_`.
    They are kept so that the statement matches the notes.
* **`weightBlocks_approximate`.** The per-graph bound `density_le_blockWeight_edit` gives
  `ρ(G) ≤ 1/2 + (b/n)/2 + √e + e`, with `e` the symmetric-difference fraction. It follows from `#G ≤ #H + #(G \ H)`
  and `weightBlocks_density`. An `atTop` filter argument (`tendsto_order`) finishes the proof.
* **`weightBlocks_singleBlockExact`.**
  * Upper bound: Pascal's rule; two directions that both select weights `k` and `k+1` would make a full square.
  * Construction: one complete direction, plus the even-lower-weight rule in every other direction.
* **`squareFree_iff_cycleGraph_free`.**
  * Four coordinate flips that return to the start, with no immediate backtracking, are `i, j, i, j` (`four_flips`).
  * In each direction, the cycle's two edges are the two `j`-translates of a common lower endpoint
    (`pair_of_flip`), so the cycle is a coordinate square.
  * Conversely, a full square gives an explicit copy of `cycleGraph 4`.

### 12.6 Fresh build, scan and kernel replay (commands, exit codes, logs)

All commands ran sequentially from `lean/`, with `PATH=$HOME/.elan/bin:$PATH` and the repo-pinned toolchain
(`leanprover/lean4:v4.35.0`, Mathlib `56a00585…`, as in §3.1). Logs are kept in the lane scratchpad: the final runs
are `logs/28-*` to `logs/40-*`, and earlier runs of the same commands are `logs/17-*` to `logs/27-*`.

**Clean state (F0).** Before the final run, the build outputs of the 8 modules were deleted. These are
`.lake/build/lib/lean/MathProofs/Erdos86/Barriers` (40 files) and `.lake/build/ir/MathProofs/Erdos86/Barriers` (48
files); both are git-ignored and hold only these modules' outputs. `logs/29-clean-state.log` then records:

```
$ ls .lake/build/lib/lean/MathProofs/Erdos86/Barriers .lake/build/ir/MathProofs/Erdos86/Barriers
ls: cannot access '.lake/build/lib/lean/MathProofs/Erdos86/Barriers': No such file or directory
ls: cannot access '.lake/build/ir/MathProofs/Erdos86/Barriers': No such file or directory
```

| # | Command | Exit | Wall / peak RSS | Log line |
|---|---|---|---|---|
| F1 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.Cube` | **0** | 2.31 s / 1,857,236 KB | `[1097/1097] Built MathProofs.Erdos86.Barriers.Cube (886ms)` |
| F2 | same, `.Seeds` | **0** | 2.27 s / 1,956,732 KB | `[1285/1285] Built …Seeds (918ms)` |
| F3 | same, `.Statements` | **0** | 2.62 s / 2,488,280 KB | `[2076/2076] Built …Statements (1.2s)` |
| F4 | same, `.WeightBlocksExact` | **0** | 2.92 s / 2,522,352 KB | `[2077/2077] Built …WeightBlocksExact (1.3s)` |
| F5 | same, `.LayerSeed` | **0** | 3.32 s / 2,669,580 KB | `[2189/2189] Built …LayerSeed (1.7s)` |
| F6 | same, `.LayerDensity` | **0** | 3.42 s / 2,688,752 KB | `[2207/2207] Built …LayerDensity (1.7s)` |
| F7 | same, `.WeightBlocksDensity` | **0** | 3.62 s / 2,603,448 KB | `[2095/2095] Built …WeightBlocksDensity (2.1s)` |
| F8 | same, `.C4Free` | **0** | 6.18 s / 1,961,744 KB | `[1196/1196] Built …C4Free (5.3s)` |
| F9 | `/usr/bin/time lake build` (default target: `Main` and the `mathproofs` executable) | **0** | 6.17 s / 1,174,924 KB | `Build completed successfully (18304 jobs).` |
| F10 | `leanchecker MathProofs.Erdos86.Barriers.<M>`, for each of the 8 modules | **0** ×8 | 1.84–2.17 s / ≤ 2,281,932 KB | (silent on success) |
| F11 | `leanchecker MathProofs.Erdos86.Barriers.DoesNotExist` (negative control) | 1 | 1.41 s / 147,536 KB | `uncaught exception: Could not find any oleans for: MathProofs.Erdos86.Barriers.DoesNotExist` |
| F12 | `lake env lean <scratch>/audit/AxiomAuditBarriers.lean`, under `systemd-run … -p MemoryMax=8G` (Appendix D; §12.7) | **0** | 1.98 s / 2,654,584 KB | (§12.7) |
| F13 | `grep -n -w -E "sorry\|admit\|native_decide\|axiom\|implemented_by\|extern\|unsafe\|opaque"` over the 8 modules and `lean/Main.lean` | 1 (no match) | – | (no output) |
| F14 | `grep -n -E "set_option\|maxHeartbeats\|maxRecDepth"` over the 8 modules | 1 (no match) | – | (no output) |

Notes on the table:
* **One `Built` line per module.** Each of F1–F8 shows exactly one `Built MathProofs.Erdos86.Barriers.*` line, for
  the module named. Their only warnings are Lake's module-system advisory (`imports … from package mathlib, which is
  designed for use with the module system; consider adding 'module'`), which the PR's own modules also get (§3.3).
  None of these logs has another warning or an error.
* **F9.** It recompiled the 8 object files, whose outputs F0 had deleted
  (`Built MathProofs.Erdos86.Barriers.<M>:c.o`). It rebuilt neither `Main` nor the executable, because Lake found
  their recorded inputs unchanged. Every warning line of the F9 log that names one of the 8 modules is the
  module-system advisory (17 lines) or its `⚠ … Replayed` header (7 lines). The other warning lines come from
  modules this lane did not change.
* **Executable link.** The executable was linked by this lane's first default-target build after `C4Free` was added
  (`logs/21-*`): exit 0, 196.90 s, peak 6,588,156 KB, `✔ [18304/18304] Built mathproofs:exe (2.0s)`. Every later
  source change was an addition: the `WeightBlocks_approximate` statement and two theorems (67 lines, nothing
  removed). The next default-target build (`logs/25-*`: exit 0, 7.00 s) rebuilt only `Main` (2.1 s), with no object
  file and no executable, so those additions left the generated C code unchanged.
* **Kernel replay (F10–F11).** Each `leanchecker` call ran on the final oleans, named the module explicitly and ran
  under `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0` with `timeout 900`. The environment was
  `lake env bash -c "PATH=$TC/bin:$PATH LEAN_PATH=$TC/lib/lean:$LEAN_PATH leanchecker …"`, with
  `TC=~/.elan/toolchains/leanprover--lean4---v4.35.0`. This is a non-`--fresh` replay of each module's own
  declarations, as in §6.
* **Memory.** Builds ran one at a time. Across all of this lane's logs, the largest peak RSS of a single-module build
  was 2,692,344 KB (`logs/24-build-LayerDensity.log`). The largest of any command was 6,701,052 KB, for the
  default-target build of `logs/25-*`.
* **CI (cross-reference only, not first-hand).** GitHub "Lean Action CI" (`lake build` of the default target)
  reported `success` on both the push and the pull-request run for every commit of this lane:

  | Commit | Push run | Pull-request run |
  |---|---|---|
  | `3ea33bdd9` | 48507906003 | 48507913999 |
  | `e4c3795c1` | 48509713500 | 48509720821 |
  | `1b5cc6877` | 48511472910 | 48511484013 |
  | `78a027b94` | 48512348157 | 48512357648 |
  | `f161bf1d2` | 48514515778 | 48514526654 |

### 12.7 Axioms: **standard only**

The audit file (Appendix D) imports the oleans freshly built in §12.6. It does four things:
* checks with `example` that each theorem has its statement `Prop` as type;
* prints the proved statements and the core definitions;
* prints the axioms of the 9 headline and bridge theorems;
* sweeps every constant whose home module is one of the 8 modules, using `Lean.collectAxioms`.

Complete output (F12):

```
def MathProofs.Erdos86.Barriers.Theorem3_seedSquareFree : Prop :=
∀ (n p : ℕ), SquareFree (layerSeed n p)
def MathProofs.Erdos86.Barriers.Theorem3_half : Prop :=
∀ (n p : ℕ), 2 ≤ n → 2 * (layerSeed n p).card = (cubeEdges n).card
def MathProofs.Erdos86.Barriers.Theorem3_exact : Prop :=
∀ (n p : ℕ),
  IsGreatest {c | ∃ G, layerSeed n p ⊆ G ∧ G ⊆ cubeEdges n ∧ SquareFree G ∧ (G \ layerSeed n p).card = c}
    (∑ k ∈ Finset.range n with k % 2 ≠ p % 2, min (n.choose k) (n.choose (k + 1)))
def MathProofs.Erdos86.Barriers.Theorem3_density : Prop :=
∀ (n p : ℕ),
  0 < n →
    ∀ G ⊆ cubeEdges n,
      SquareFree G →
        density G ≤ 1 / 2 - deletionFraction (layerSeed n p) G + 1 / ↑n + √(2 * deletionFraction (layerSeed n p) G)
def MathProofs.Erdos86.Barriers.WeightBlocks_density : Prop :=
∀ (n b : ℕ) (blk : Fin n → Fin b) (H G : Finset (Fin n × Finset (Fin n))),
  0 < n →
    Function.Surjective blk →
      IsBlockWeightDescription blk H →
        G ⊆ cubeEdges n → SquareFree G → density H ≤ 1 / 2 + ↑b / (2 * ↑n) + √(deletionFraction H G)
def MathProofs.Erdos86.Barriers.WeightBlocks_approximate : Prop :=
∀ (dim b : ℕ → ℕ) (blk : (t : ℕ) → Fin (dim t) → Fin (b t))
  (H G : (t : ℕ) → Finset (Fin (dim t) × Finset (Fin (dim t)))),
  Filter.Tendsto (fun t => ↑(b t) / ↑(dim t)) Filter.atTop (nhds 0) →
    (∀ (t : ℕ),
        Function.Surjective (blk t) ∧
          IsBlockWeightDescription (blk t) (H t) ∧ G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t)) →
      Filter.Tendsto (fun t => ↑(G t \ H t ∪ H t \ G t).card / (↑(dim t) * 2 ^ (dim t - 1))) Filter.atTop (nhds 0) →
        ∀ (ε : ℝ), 0 < ε → ∀ᶠ (t : ℕ) in Filter.atTop, density (G t) ≤ 1 / 2 + ε
def MathProofs.Erdos86.Barriers.WeightBlocks_singleBlockExact : Prop :=
∀ (n : ℕ),
  2 ≤ n →
    IsGreatest {c | ∃ H, IsBlockWeightDescription (fun x => 0) H ∧ SquareFree H ∧ H.card = c} ((n + 1) * 2 ^ (n - 2))
def MathProofs.Erdos86.Barriers.SquareFree : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Prop :=
fun {n} E => ∀ (i j : Fin n) (x : Finset (Fin n)), i ≠ j → i ∉ x → j ∉ x → ¬IsFullSquare E i j x
def MathProofs.Erdos86.Barriers.IsFullSquare : {n : ℕ} →
  Finset (Fin n × Finset (Fin n)) → Fin n → Fin n → Finset (Fin n) → Prop :=
fun {n} E i j x => (i, x) ∈ E ∧ (j, x) ∈ E ∧ (j, insert i x) ∈ E ∧ (i, insert j x) ∈ E
def MathProofs.Erdos86.Barriers.density : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → ℝ :=
fun {n} E => ↑E.card / (↑n * 2 ^ (n - 1))
def MathProofs.Erdos86.Barriers.deletionFraction : {n : ℕ} →
  Finset (Fin n × Finset (Fin n)) → Finset (Fin n × Finset (Fin n)) → ℝ :=
fun {n} S G => ↑(S \ G).card / (↑n * 2 ^ (n - 1))
def MathProofs.Erdos86.Barriers.layerSeed : (n : ℕ) → ℕ → Finset (Fin n × Finset (Fin n)) :=
fun n p => {e ∈ cubeEdges n | e.2.card % 2 = p % 2}
def MathProofs.Erdos86.Barriers.IsBlockWeightDescription : {n b : ℕ} →
  (Fin n → Fin b) → Finset (Fin n × Finset (Fin n)) → Prop :=
fun {n b} blk H =>
  H ⊆ cubeEdges n ∧ ∀ (i : Fin n), ∃ g, ∀ (x : Finset (Fin n)), i ∉ x → ((i, x) ∈ H ↔ g (blockWeights blk x))
def MathProofs.Erdos86.Barriers.blockWeights : {n b : ℕ} → (Fin n → Fin b) → Finset (Fin n) → Fin b → ℕ :=
fun {n b} blk x β => {j ∈ x | blk j = β}.card
@squareFree_iff_cycleGraph_free : ∀ {n : ℕ} {E : Finset (Fin n × Finset (Fin n))},
  E ⊆ cubeEdges n → (SquareFree E ↔ (SimpleGraph.cycleGraph 4).Free (toGraph E))
@cubeGraph_adj_iff : ∀ {n : ℕ} {u v : Finset (Fin n)}, (toGraph (cubeEdges n)).Adj u v ↔ ∃ i, v = flipCoord i u
'MathProofs.Erdos86.Barriers.layerSeed_squareFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_approximate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_singleBlockExact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.squareFree_iff_cycleGraph_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.cubeGraph_adj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.Erdos86.Barriers.Cube: 30 constants (theorems 25, defs 5, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.Seeds: 19 constants (theorems 1, defs 18, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.Statements: 34 constants (theorems 10, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.WeightBlocksExact: 26 constants (theorems 24, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.LayerSeed: 31 constants (theorems 29, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.LayerDensity: 39 constants (theorems 36, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.WeightBlocksDensity: 49 constants (theorems 45, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.C4Free: 20 constants (theorems 18, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
total constants swept: 248
wall=1.98 s maxrss=2654584 KB
exit=0
```

How to read this output:
* **The `example` lines.** They elaborate silently, which confirms each theorem's type. The 24 `defs` of
  `Statements` are exactly the 24 propositions of §12.4.
* **Axioms.** The union `{propext, Classical.choice, Quot.sound}` is the standard classical base that Mathlib
  uses. There is no `sorryAx`, no `Lean.ofReduceBool` and no user `axiom`.
* **Reproducibility.** The same audit, run before the clean rebuild (`logs/27-*`), gave identical output: `diff`
  against `logs/32-*` differs only in the timing line (`wall=1.92 s maxrss=2655508 KB`).

### 12.8 Paper revision

`preprints/erdos86-q8-nonodd-682/paper.tex` was revised in place: 442 → 801 lines, 8 → 14 pages.

* **Front matter.**
  * New title: "Kernel-checked results on C4-free subgraphs of hypercubes: a non-odd-square 682-edge subgraph of Q8
    and two construction barriers".
  * New date: "December 9, 2026; revised December 10, 2026".
  * The PDF title metadata and the build comment's `SOURCE_DATE_EPOCH` were updated to match.
* **New Section 7, "Two construction barriers in every dimension".** It contains:
  * the setting and Definition 7.1;
  * Theorem 7.2 (PROOF.md Theorem 3), Theorem 7.3 (WEIGHT-BLOCKS.md) and Proposition 7.4 (square-free ⇔ C4-free);
  * proof sketches;
  * verbatim listings of the definitions, the 7 proved propositions and the theorems;
  * the verification facts of §12.6–§12.7, with a theorem-to-result table;
  * the list of the 17 propositions stated but not proved (Section 7.6).
* **Rewritten parts.** The abstract, the introduction, "Provenance and scope", the §6 trust base (a cross-reference
  to Proposition 7.4) and Section 8 (Scope). Sections 2–6 and Appendix A are otherwise unchanged.
* **No overclaim.**
  * The paper claims exactly the Section 3 certificate and the Lean-proved Theorems 7.2, 7.3 and Proposition 7.4.
  * Section 7.6 lists every unproved proposition by name and says the note neither claims nor uses them.
  * The Scope section says the barriers concern graphs close to two specific seed classes, not general C4-free
    graphs.
* **Listings check** (script in Appendix E). All 46 declarations shown in the 6 listings are verbatim Lean source,
  up to whitespace and the documented typesetting of Unicode symbols. Both `logs/37-*` and the re-run on the final
  worktree, `logs/40-*` (`python3 -I listing_check2.py <worktree>`), report
  `blocks=6 declarations=46 verbatim=46 leftover TeX macros=[]` and exit 0.
* **Negative control** (`logs/39-*`). A scratch copy of the final `paper.tex` had exactly one edit: `2 \LE{} n`
  became `3 \LE{} n` in the listing of `Theorem3_half` (line 594; `diff` shows only that line). On that copy the
  checker printed `MISS def Theorem3_half : Prop := ∀ n p : ℕ, 3 ≤ n → 2 * (layerSeed n p).card = (cubeEdges n).card`
  and `blocks=6 declarations=46 verbatim=45 leftover TeX macros=[]`, and exited 1.
* **Build.** Tectonic 0.17.0, offline (`--only-cached --untrusted`), in a scratch directory; nothing was installed.
  * `SOURCE_DATE_EPOCH=1796860800` (2026-12-10T00:00:00Z).
  * `cmp` confirmed that the scratch `paper.tex` is byte-identical to the worktree copy. Only `paper.pdf` was copied
    back.
  * The first build of the revision (`logs/34-*`) reported 7 distinct overfull `\hbox` warnings, at paper.tex
    lines 122, 668, 671, 714, 718 (two) and 720, all caused by unbreakable typewriter text. They were fixed by
    rewording and by ragged-right lists of Lean names; the final build (`logs/36-*`) has none.
* **Visual check.** All 14 pages were rendered with `pdftoppm -r 70` and inspected:
  * title, abstract, section and theorem layout, displayed formulas and proofs;
  * the Lean listings, with their Unicode symbols typeset as mathematics;
  * both tables, the references and the mask table.

  One layout issue was found and fixed: the first item of Theorem 7.3 had started on the theorem's heading line.
  After the fix, pages 8–9 were re-checked. No clipped text and no missing glyphs were seen.

Recorded output (`logs/36-*`, `logs/38-*`):

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex   (scratch dir; Tectonic 0.17.0)
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.aux" changed ...
note: Running xdvipdfmx ...
note: Writing `paper.log` (15.708984375 KiB)
note: Writing `paper.pdf` (132.5283203125 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
exit=0

$ grep -c -i -E "overfull|underfull|missing character|undefined|Token not allowed|LaTeX Warning|Font Warning" paper.log
0
Output written on paper.xdv (14 pages, 82764 bytes).

$ cmp paper.tex <repo>/preprints/erdos86-q8-nonodd-682/paper.tex
exit=0
$ pdfinfo paper.pdf
Title:           Kernel-checked results on C4-free subgraphs of hypercubes: a non-odd-square 682-edge subgraph of Q8 and two construction barriers
Author:          Derek Blair
CreationDate:    Wed Dec  9 16:00:00 2026 PST
Pages:           14
Page size:       612 x 792 pts (letter)
File size:       135709 bytes
PDF version:     1.5
$ pdffonts paper.pdf | wc -l (incl. 2 header lines)
26
$ pdffonts paper.pdf | awk "NR>2 && \$(NF-4)!=\"yes\"" | wc -l   (fonts not embedded)
0
$ pdftotext paper.pdf - | grep -c $'\xEF\xBF\xBD'   (U+FFFD replacement glyphs)
0
$ pdftotext paper.pdf - | wc -w
7622
$ sha256sum paper.tex paper.pdf; wc -l paper.tex
61dd27f2f425d26bd64c70e8d9c327ea4de04a50cb0e726353bd023528ee6d62  paper.tex
4a1dfcdeb5235e36908ba36fdf3b49b5f9af878402f674970a777aef9eac72d5  paper.pdf
801 paper.tex
```

* **Fonts.** The 24 `pdffonts` entries are 21 distinct fonts: Latin Modern Roman, Mono, Math Italic, Math Symbols
  and Math Extension in several sizes, plus `MSBM10` for `ℕ`, `ℝ` and `𝔽₂`. Every entry is embedded and subset.
* **Creation date.** `CreationDate` is 2026-12-10T00:00:00Z, shown in the machine's Pacific time zone.

### 12.9 Remaining gap (exact)

> *Forward note, 2026-12-10.* Superseded by §13.8. `Theorem2` is now proved (`transitive_exact`, §13). The first
> ingredient listed below for Theorem 1, the rank bound, is proved as a standalone lemma (`TournamentRank`).
> `Theorem1` and the three `Theorem4` propositions are now proved as well (§14), and §14.8 supersedes §13.8.

None of the following has a Lean proof. Each is stated faithfully in `Statements.lean` (§12.4) and can be proved
against that statement unchanged.

| Claim(s) | Lean `Prop`(s) | What a proof needs, per the notes |
|---|---|---|
| PROOF.md Theorem 1 | `Theorem1` | rank over `F₂` of tournament submatrices (`B + Bᵀ = J + I` has rank at least `d_i − 1`); a small-weight binomial sum bound; the sorted-outdegree bound; the charging `Σ d_i A_i ≤ 16R(n−1)` |
| Theorem 2 | `Theorem2` | König's theorem on the binomial-tree candidate graph; the recursion `b_n = a_(n-1)`; an optimal extension for every `n`, with the maximum taken over all `b` |
| Theorem 4 (3 claims) | `Theorem4_noDeletions`, `Theorem4_explicit`, `Theorem4_rate` | block-tournament representatives; the rank/low-weight argument of Theorem 1; charging; the cutoff `K` and its optimization |
| the unnumbered theorem | `Theorem5` | the out-clique union bound with rank at least `(s_i − 1)/2`; the `log₂ n` term |
| Theorem 6 (2 claims) | `Theorem6`, `Theorem6_particular` | pairwise independence over `F₂` and Chebyshev's inequality (`Var(Y_i) ≤ d_i/4`); the choice `K = ⌈√(n + δn²)⌉` |
| Theorem 7 (5 claims) | `Theorem7_linearForms`, `Theorem7_quadratic`, `Theorem7_constantGrowth`, `Theorem7_quadraticRate`, `Theorem7_approximate` | finite multicolor Ramsey; the quadratic bias lemma; supersaturation; the quantitative constants |
| SPECTRAL.md (4 claims) | `Spectral_main`, `Spectral_bounded`, `Spectral_linear`, `Spectral_cosets` | the Green–Sanders quantitative idempotent theorem. It is not in Mathlib at the pinned version: a search of its sources for "Green–Sanders" or "quantitative idempotent" finds nothing |
| §1.2, 33 finite Q8 paragraphs | none | a Lean statement of each finite claim, plus a kernel-checkable certificate for each exclusion it asserts |

The brief's item 3 (the finite Q8 claims, after a headline theorem) was not started. Each claim needs a new
statement layer and a large certificate, and the brief puts it last.

### 12.10 Placement and process

* **Placement.** The Lean files sit in `lean/MathProofs/Erdos86/Barriers/`, next to the PR's own
  `lean/MathProofs/Erdos86/NonOdd682.lean`, and are wired into `lean/Main.lean` the same way. The preprint was
  revised in place under its existing slug `preprints/erdos86-q8-nonodd-682/`. No new top-level structure was
  created.
* **Catalogue.** As in §10, no `CONTENTS.md`, `lean/docs/` or `lean/formalization.yaml` entry was added. With a
  PARTIAL verdict, a catalogue entry would need to be scoped to the proved components; that is left to the
  orchestrator.
* **Process.** Only the repo-pinned toolchain was used, with no floating pin and no install. Builds ran one at a
  time. `leanchecker` was always given an explicit module and a capped cgroup. Every push was fast-forward only. No
  merge, no un-draft and no PR comment.

## 13. Formalization lane `math-formalize2-293` (2026-12-10): **PARTIAL**

> *Forward note, 2026-12-10.* A third tranche, `math-formalize3-293`, has since proved `Theorem1` and the three
> `Theorem4` propositions. §14 records it, and §14.8 supersedes the gap table of §13.8. This section is kept as the
> record of the second tranche.

* **Lane:** `math-formalize2-293`, the second formalization tranche (brief `/tmp/brief-math-formalize2-293.md`),
  2026-12-10, machine `nibbles`. Formalizer: Claude Code (Claude Opus 5.5). It continued in the same worktree and
  session after the coordinator harvested §12 as PARTIAL.
* **Start state:**
  * the worktree was clean, detached at `6885acc39` (§12's commit);
  * `git ls-remote` showed the same head for `peter/erdos86-affine-stability-20261204`;
  * PR #293 was open and draft, and CI had reported `success` for `6885acc39` (push run 48520063407, pull-request
    run 48520072696).
* **Task (brief), in order:**
  1. prove `Theorem2` (PROOF.md Theorem 2, the exact transitive extension) against the existing `Statements.lean`
     proposition, unchanged;
  2. if that lands, prove the rank lemma of Theorem 1 (`B + Bᵀ = J + I` has rank at least `d_i − 1`) as a
     standalone lemma;
  3. otherwise, deliver the largest faithful increment and name the exact remaining gap, without weakening any
     statement. SPECTRAL.md (Green–Sanders) is out of scope for this tranche.

### 13.1 Verdict: **PARTIAL**

**Done:**
* **`Theorem2` is proved:** `transitive_exact : Theorem2`, in the new module `TransitiveExact`. The proposition is
  the one listed in §12.4, unchanged. `git diff --exit-code 6885acc39 HEAD` over `Statements.lean`, `Seeds.lean`,
  `Cube.lean` and `C4Free.lean` exits 0 (`logs/51-*`). 8 of the 24 headline statements are now proved.
* **The rank step of Theorem 1 is proved** as standalone lemmas, in the new module `TournamentRank`. Let `B` be the
  adjacency matrix over `F₂` of a tournament on `d` vertices. Then:
  * `B + Bᵀ = J + I`;
  * `rank(J + I) ≥ d − 1`;
  * `2·rank B ≥ d − 1`. This also holds for the tournament that any `a` with `IsTournament a` induces on any
    `S ⊆ Fin n`.

  These are the matrix facts of PROOF.md:56–59.
* All checks are clean (§13.4–§13.6):
  * single-module and default-target builds;
  * `#print axioms`;
  * a sweep of all 381 constants of the 10 barrier modules;
  * `leanchecker` replays of both new modules.

  CI results are in §13.5.
* `paper.tex` and `paper.pdf` were revised to claim exactly this (§13.7).

**Not done** (the remaining gap, §13.8):
* 16 of the 24 statements still have no Lean proof:
  * PROOF.md Theorem 1 (`Theorem1`); only its rank step is proved;
  * Theorem 4 (3 claims) and the unnumbered square-free affine seed theorem;
  * Theorem 6 (2 claims) and Theorem 7 (5 claims);
  * all 4 SPECTRAL.md claims, which were out of scope for this tranche.
* The 33 finite Q8 "682 vs 683" paragraphs of §1.2 are still not stated in Lean.

**Headline status.** In Lean, now:
* the block Hamming-weight barrier is fully proved (§12);
* of the affine barriers, two are proved: Theorem 3 (the alternating-layer seed, §12) and Theorem 2 (the
  transitive tournament seed, this lane). Theorem 1 (every affine odd-square seed), Theorem 4, the unnumbered
  theorem and Theorem 6 are stated only;
* the quadratic (Theorem 7) and Fourier-spectral (SPECTRAL.md) barriers are stated only.

So the PR's headline (affine, quadratic and Fourier construction barriers) is still not proved in Lean. The
verdict stays **PARTIAL**.

### 13.2 Changes made by this lane

| Commit | Content |
|---|---|
| `57091c1ad` | `TransitiveExact.lean` (`transitive_exact : Theorem2`); 1 import line in `lean/Main.lean` |
| `b8b20a022` | `TournamentRank.lean` (the rank step of Theorem 1); 1 import line |
| this commit | this §13, the verdict-history row, dated forward notes (status note, §12, §12.9) and Appendix F; revised `paper.tex` and `paper.pdf` |

Both Lean files are new, in `lean/MathProofs/Erdos86/Barriers/` (833 lines):

| Module | Lines | Contents |
|---|---|---|
| `TransitiveExact` | 741 | `F₂` and counting helpers; lemmas on the transitive matrix (`linForm_succ`); seed counts (`card_affineSeed`); the upper bound (`seed_blocks`, `eq_of_forall_eq_zero`, `pair_fiber_card_le`, `card_le`); the construction (`addedEdges`, `squareFree_seed_union`, `card_addedEdges_ge`); `transitive_exact` |
| `TournamentRank` | 92 | `rank_add_le`, `rank_allOnes_add_one_ge`, `tournament_add_transpose`, `tournament_rank_ge`, `induced_tournament_rank_ge` |

SHA-256 (`logs/50-*`):

```
cad4fd7e8a505d13340ab700e4c87ec9a5acb40fbf77e708e70d6e269b424fe4  lean/MathProofs/Erdos86/Barriers/TournamentRank.lean
55c12a39b84870dcc5632a51f1ed7e693a12bca9296ce27fe17ca6a855819548  lean/MathProofs/Erdos86/Barriers/TransitiveExact.lean
5e77b2bae896ee3e07b8c3629dca919af2e7aea7fe7a85c9e57df6d1a0fa83b8  lean/Main.lean
```

* **`lean/Main.lean`.** Two import lines were added after the `C4Free` import:
  `import MathProofs.Erdos86.Barriers.TransitiveExact` and `import MathProofs.Erdos86.Barriers.TournamentRank`.
  The default target, and so CI, builds both modules.
* **Nothing else changed in Lean.** `git diff --stat 6885acc39 HEAD` lists only these three files: 835 insertions,
  no deletions (`logs/51-*`).
  * No lakefile, manifest, toolchain pin, research file or catalogue file was touched.
  * Nothing was installed.
  * Each of the 41 declarations of the new modules (36 and 5) has a docstring, and no line is longer than 99
    characters.
* **Pushes.** As in §12.2, each push fast-forwarded the branch: `6885acc39..57091c1ad`, then
  `57091c1ad..b8b20a022`. Each was made only after `git ls-remote` showed the remote head equal to the new
  commit's parent. The PR was not merged, stayed draft, and was not commented on.

### 13.3 Proofs: method and deviations from the notes

**`transitive_exact` (PROOF.md:103–164).** The notes:
* order the coordinates and dispose of the case where the top direction is all present;
* normalize the other affine constants to zero by a translation;
* identify the addable edges with a rooted binomial tree;
* solve the recursion `a_n = 2^(n−1) + b_(n−1)`, `b_n = a_(n−1)` with König's theorem.

The Lean proof takes a different, self-contained route. It counts directly, for every `b` at once:
* **Setting.**
  * `σ` is the bijection of `IsTransitiveTournament`, `σ l` is the *level* of direction `l`, and `t` is the
    direction on the top level `n − 1`.
  * `f_l(x) = b_l + Σ_{j∈x} a_lj` (`linForm`). For the transitive matrix this is `b_l` plus the number of bits of
    `x` above level `σ l`, so `f_t = b_t` is constant.
* **Seed count** (`dir_card_seed`, `dir_card_seed_top`, `card_affineSeed`). Flipping bit `t` toggles every `f_i`
  with `i ≠ t`, so each such direction has `2^(n−2)` seed edges. Direction `t` has `2^(n−1)` seed edges if
  `b_t = 1` and none if `b_t = 0`.
* **Blocking** (`not_both_of_seed`, `seed_blocks`, `forall_eq_zero_of_nonseed`). Suppose `(i, x) ∈ G \ S(a, b)`
  and `σ l > σ i`. Then `f_l(x) = 0`. Otherwise the `(i, l)`-square at `x \ {l}` is full: both its `l`-edges and its
  other `i`-edge are seed edges. With `l = t`, this rules out every non-seed edge when `b_t = 1`.
* **Uniqueness** (`linForm_succ`, `eq_of_forall_eq_zero`). For directions `p` and `q` on consecutive levels,
  `f_p(x) = f_q(x) + x_q + b_p + b_q`. So if every `f_l` with level `≥ K` vanishes at `x`, the bits of `x` at or
  below level `K` determine the rest.
* **Fibres** (`pair_fiber_card_le`, `pair_card_le`, `bottom_card_le`).
  * The non-seed edges of `G` on levels `k, k+1` with a common trace below level `k` lie in one `(p, q)`-square.
  * That square has one seed `p`-edge, so at most two of its other three edges are in `G`.
  * Hence levels `k, k+1` carry at most `2^(k+1)` non-seed edges, and level 0 carries at most one.
* **Upper bound** (`pair_induction_le`, `nonseed_card_le`, `card_le`). Induction over the pairs of levels gives
  `|G \ S| ≤ 2^(n+1)/3` (natural-number division) when `b_t = 0`, and `G = S` when `b_t = 1`. In both cases
  `|G| ≤ (n−1)·2^(n−2) + 2^(n+1)/3` for `n ≥ 2`.
* **Construction** (`addedEdges`, `mem_addedEdges`, `disjoint_seed_added`, `squareFree_seed_union`,
  `pair_card_ge`, `bottom_card_ge`, `card_addedEdges_ge`).
  * Take `b = 0`. Add each edge `(l, y)` whose bits all lie below level `σ l` and which satisfies a parity rule.
  * The rule: if `σ l ≡ n − 1 (mod 2)`, then `y` contains the direction one level below `l` or `|y|` is even. On the
    other levels, `|y|` is odd.
  * The added edges are not seed edges, and the union is square-free. There are at least `2^(n+1)/3` added edges
    (`pair_induction_ge`).
* **Assembly.** `IsGreatest` needs two facts. The construction, with `b = 0`, is a member of the set. `card_le`
  bounds every member, for every `b`.

Deviations from the notes:
* **König's theorem is not used.** The pinned Mathlib (`56a00585`) does not contain it (`logs/56-*`).
  * Its only "König" results are König's infinity lemma (`Mathlib/Order/KonigLemma.lean`, with a topological
    version) and the cardinal inequality `Cardinal.sum_lt_prod`.
  * `SimpleGraph.IsVertexCover` (`Mathlib/Combinatorics/SimpleGraph/VertexCover.lean`) is not related to matchings
    anywhere in Mathlib.
  * Hall's theorem is available, but it was not needed.
* **Not formalized, because the counting proof replaces them:** the translation normalization, the binomial-tree
  recursion and the two sequences `a_n` and `b_n`.
* **The density remark after Theorem 2** (`1/2 + 5/(6n) + O(1/(n2^n))`, PROOF.md:112–114) is not stated in Lean. It
  follows from the exact count by division; §12.4 lists it among the sentences that are not separately stated.

**Rank step of Theorem 1 (PROOF.md:56–60).**
* `tournament_add_transpose`: compare entries. On the diagonal, `0 + 0 = 0`, which equals `1 + 1` in `ZMod 2`. Off
  the diagonal, `B i j + B j i = 1`.
* `rank_add_le`: the range of `A + B` lies in the sum of the ranges (`LinearMap.range_add_le`,
  `Matrix.mulVecLin_add`). Then apply `Submodule.finrank_mono` and `Submodule.finrank_add_le_finrank_add_finrank`.
* `rank_allOnes_add_one_ge`: over `ZMod 2`, `1 = (J + 1) + J`. Also `rank 1 = card ι` (`Matrix.rank_one`) and
  `rank J ≤ 1` (`Matrix.rank_vecMulVec_le`).
* `tournament_rank_ge`: `rank(B + Bᵀ) ≤ rank B + rank Bᵀ = 2·rank B` (`Matrix.rank_transpose`).
* `induced_tournament_rank_ge`: the previous lemma, applied on the subtype of `S` with `B j k = a j k`.

Relation to the notes. PROOF.md:56–60 makes three statements:
* the coefficient matrix of `x ↦ (f_j(x))_{j∈O_i}`, restricted to the columns `O_i`, is the adjacency `B` of the
  induced tournament;
* `B + Bᵀ = J + I` has rank at least `d_i − 1`;
* hence the full affine map has rank at least `(d_i − 1)/2`.

The lemmas prove the matrix facts, with `S = O_i` and `d_i = |O_i|`. They do not prove the final inference, that
the affine map's rank is at least that of its `O_i`-column submatrix. Nor do they prove any later step of Theorem 1.

### 13.4 Builds, scans and kernel replay (commands, exit codes, logs)

All Lean commands ran one after another from `lean/`, with `PATH=$HOME/.elan/bin:$PATH` and the repo-pinned
toolchain, as in §12.6. The scans ran from the worktree root. The logs are `logs/41-*` to `logs/51-*` and
`logs/56-*`, kept in the lane scratchpad. In T1 and T6, the `Built` line for the new module shows that Lake compiled
it from source in that run.

| # | Command | Exit | Wall / peak RSS | Log line |
|---|---|---|---|---|
| T1 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.TransitiveExact` | **0** | 4.53 s / 2,683,500 KB | `✔ [2116/2116] Built MathProofs.Erdos86.Barriers.TransitiveExact (2.9s)` |
| T2 | `/usr/bin/time lake build` (default target) | **0** | 25.50 s / 6,685,936 KB | `Built …TransitiveExact:c.o`, `Built Main (17s)`, `Built mathproofs:exe (3.2s)`, `Build completed successfully (18306 jobs).` |
| T3 | `leanchecker MathProofs.Erdos86.Barriers.TransitiveExact` | **0** | 2.51 s / 2,225,052 KB | (silent on success) |
| T4 | `lake env lean <scratch>/audit/AxiomAuditBarriers2.lean`, an earlier state of Appendix F without the `TournamentRank` lines | **0** | 2.19 s / 2,669,624 KB | `transitive_exact` depends on `[propext, Classical.choice, Quot.sound]`; 374 constants swept, non-standard 0 |
| T5 | `grep -n -E "\b(sorry\|admit\|native_decide\|axiom\|unsafe\|implemented_by\|extern\|partial)\b"` over `TransitiveExact.lean` and `lean/Main.lean` | 1 (no match) | – | (no output) |
| T6 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.TournamentRank` | **0** | 2.45 s / 2,411,848 KB | `⚠ [1900/1900] Built MathProofs.Erdos86.Barriers.TournamentRank (1.0s)` |
| T7 | `/usr/bin/time lake build` (default target) | **0** | 9.33 s / 6,746,048 KB | `Built …TournamentRank:c.o`, `Built Main (3.3s)`, `Built mathproofs:exe (970ms)`, `Build completed successfully (18308 jobs).` |
| T8 | `leanchecker MathProofs.Erdos86.Barriers.TournamentRank` | **0** | 1.97 s / 2,076,352 KB | (silent on success) |
| T9 | `lake env lean <scratch>/audit/AxiomAuditBarriers2.lean` (final; Appendix F) | **0** | 2.20 s / 2,833,784 KB | (§13.6) |
| T10 | the T5 `grep`, over both new modules and `lean/Main.lean` | 1 (no match) | – | (no output) |
| T11 | `grep -n -w -E "sorry\|admit\|native_decide\|axiom\|implemented_by\|extern\|unsafe\|opaque\|partial"` over both new modules and `lean/Main.lean` | 1 (no match) | – | (no output) |
| T12 | `grep -n -E "set_option\|maxHeartbeats\|maxRecDepth"` over both new modules | 1 (no match) | – | (no output) |
| T13 | `git diff --exit-code 6885acc39 HEAD -- lean/MathProofs/Erdos86/Barriers/Statements.lean …/Seeds.lean …/Cube.lean …/C4Free.lean` | **0** | – | (no output) |

Notes on the table:
* **Warnings.** Every warning line in T1 and T6 is Lake's module-system advisory, as in §12.6.
  * T1 has 13 such lines, for tranche-1 modules replayed as dependencies: `Cube` 7, `Seeds` 1, `Statements` 2 and
    `C4Free` 3. `TransitiveExact` imports only project modules and gets no advisory.
  * T6 has 10 such lines: `Cube` 7, `Seeds` 1 and `TournamentRank` 2. The last two are for its imports
    `Mathlib.Algebra.Field.ZMod` and `Mathlib.LinearAlgebra.Matrix.Rank`.
  * In T2 and T7, the only lines that name a new module are these advisories and the `Built` lines. The other
    warning lines come from modules this lane did not change, as for F9 in §12.6.
* **Kernel replay (T3, T8)** used the same setup as §12.6:
  * an explicit module name;
  * `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0` and `timeout 900`;
  * a non-`--fresh` replay.

  The negative control of §12.6 (F11) was not repeated.
* **T5 and T10** match whole words with `\b`. T11 repeats the scan with `opaque` added. T13 shows that the
  statement layer is unchanged.
* **Memory and disk.** Builds ran one at a time.
  * The largest peak RSS of a single-module build was 2,683,500 KB (T1). The largest of any command was 6,746,048 KB
    (T7).
  * At the end of the lane, 508 GB were free on `/` (the floor is 100 GB). About 19 of the 30 GB of memory were
    available.

### 13.5 CI (cross-reference only, not first-hand)

GitHub "Lean Action CI" (`leanprover/lean-action@v1`, which runs `lake build` of the default target) reported
`success` on both the push run and the pull-request run of each commit. Times are UTC.

| Commit | Push run | Pull-request run |
|---|---|---|
| `57091c1ad` | 48530681042, `success` (10:59:13–11:13:01) | 48530690211, `success` (10:59:16–11:18:41) |
| `b8b20a022` | 48531149530, `success` (11:01:50–11:16:19) | 48531158866, `success` (11:01:53–11:26:18) |

These runs took 14–25 minutes, against about 2 minutes for the runs of §12.6. Their logs show why: the `.lake`
cache restore found nothing (`Cache not found for input keys: lake-Linux-X64-…`). So, after downloading the Mathlib
cache, each runner compiled the repository's own modules from source. The four logs, fetched with
`gh run view <id> --log`, show the new modules being built:

| Run | Lines |
|---|---|
| 48530681042 | `Built MathProofs.Erdos86.Barriers.TransitiveExact (6.8s)`, `Built Main (2.8s)`, `Built mathproofs:exe (2.7s)`, `Build completed successfully (18306 jobs).` |
| 48530690211 | `Built …TransitiveExact (11s)`, `Built Main (3.0s)`, `Built mathproofs:exe (4.9s)`, `Build completed successfully (18360 jobs).` |
| 48531149530 | `Built …TournamentRank (2.1s)`, `Built …TransitiveExact (8.7s)`, `Built Main (2.7s)`, `Built mathproofs:exe (2.6s)`, `Build completed successfully (18308 jobs).` |
| 48531158866 | `Built …TournamentRank (4.2s)`, `Built …TransitiveExact (14s)`, `Built Main (3.6s)`, `Built mathproofs:exe (4.4s)`, `Build completed successfully (18362 jobs).` |

The pull-request runs build GitHub's merge of the branch into `master`. That is why their job counts are higher.

### 13.6 Axioms: **standard only**

The audit file is in Appendix F. It is Appendix D with these additions:
* imports of `TransitiveExact` and `TournamentRank`;
* `example : Theorem2 := transitive_exact`;
* `#print` of `Theorem2`, `IsTransitiveTournament`, `affineSeed`, `linForm`, `cubeEdges` and `IsTournament`;
* `#check` of the four `TournamentRank` lemmas shown in the paper;
* `#print axioms` of `transitive_exact` and of the five `TournamentRank` theorems;
* the two new modules in the constant sweep.

Result:
* Each of the 15 theorems whose axioms are printed depends on exactly `propext`, `Classical.choice` and
  `Quot.sound`. These are the 9 theorems of §12.7, `transitive_exact`, and the five `TournamentRank` theorems.
* The sweep covers 381 constants in the 10 modules: 248 in the 8 modules of §12, as before, plus 126 in
  `TransitiveExact` and 7 in `TournamentRank`.
* It finds no axiom, opaque, unsafe or partial declaration, and no dependency on a non-standard axiom.
* `#print Theorem2` shows the statement of §12.4, unchanged.

Complete output (T9, `logs/49-*`):

```
def MathProofs.Erdos86.Barriers.Theorem3_seedSquareFree : Prop :=
∀ (n p : ℕ), SquareFree (layerSeed n p)
def MathProofs.Erdos86.Barriers.Theorem3_half : Prop :=
∀ (n p : ℕ), 2 ≤ n → 2 * (layerSeed n p).card = (cubeEdges n).card
def MathProofs.Erdos86.Barriers.Theorem3_exact : Prop :=
∀ (n p : ℕ),
  IsGreatest {c | ∃ G, layerSeed n p ⊆ G ∧ G ⊆ cubeEdges n ∧ SquareFree G ∧ (G \ layerSeed n p).card = c}
    (∑ k ∈ Finset.range n with k % 2 ≠ p % 2, min (n.choose k) (n.choose (k + 1)))
def MathProofs.Erdos86.Barriers.Theorem3_density : Prop :=
∀ (n p : ℕ),
  0 < n →
    ∀ G ⊆ cubeEdges n,
      SquareFree G →
        density G ≤ 1 / 2 - deletionFraction (layerSeed n p) G + 1 / ↑n + √(2 * deletionFraction (layerSeed n p) G)
def MathProofs.Erdos86.Barriers.WeightBlocks_density : Prop :=
∀ (n b : ℕ) (blk : Fin n → Fin b) (H G : Finset (Fin n × Finset (Fin n))),
  0 < n →
    Function.Surjective blk →
      IsBlockWeightDescription blk H →
        G ⊆ cubeEdges n → SquareFree G → density H ≤ 1 / 2 + ↑b / (2 * ↑n) + √(deletionFraction H G)
def MathProofs.Erdos86.Barriers.WeightBlocks_approximate : Prop :=
∀ (dim b : ℕ → ℕ) (blk : (t : ℕ) → Fin (dim t) → Fin (b t))
  (H G : (t : ℕ) → Finset (Fin (dim t) × Finset (Fin (dim t)))),
  Filter.Tendsto (fun t => ↑(b t) / ↑(dim t)) Filter.atTop (nhds 0) →
    (∀ (t : ℕ),
        Function.Surjective (blk t) ∧
          IsBlockWeightDescription (blk t) (H t) ∧ G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t)) →
      Filter.Tendsto (fun t => ↑(G t \ H t ∪ H t \ G t).card / (↑(dim t) * 2 ^ (dim t - 1))) Filter.atTop (nhds 0) →
        ∀ (ε : ℝ), 0 < ε → ∀ᶠ (t : ℕ) in Filter.atTop, density (G t) ≤ 1 / 2 + ε
def MathProofs.Erdos86.Barriers.WeightBlocks_singleBlockExact : Prop :=
∀ (n : ℕ),
  2 ≤ n →
    IsGreatest {c | ∃ H, IsBlockWeightDescription (fun x => 0) H ∧ SquareFree H ∧ H.card = c} ((n + 1) * 2 ^ (n - 2))
def MathProofs.Erdos86.Barriers.Theorem2 : Prop :=
∀ (n : ℕ),
  2 ≤ n →
    ∀ (a : Fin n → Fin n → ZMod 2),
      IsTransitiveTournament a →
        IsGreatest {c | ∃ b G, affineSeed a b ⊆ G ∧ G ⊆ cubeEdges n ∧ SquareFree G ∧ G.card = c}
          ((n - 1) * 2 ^ (n - 2) + 2 ^ (n + 1) / 3)
def MathProofs.Erdos86.Barriers.IsTransitiveTournament : {n : ℕ} → (Fin n → Fin n → ZMod 2) → Prop :=
fun {n} a => ∃ σ, ∀ (i j : Fin n), a i j = if σ i < σ j then 1 else 0
def MathProofs.Erdos86.Barriers.affineSeed : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) → (Fin n → ZMod 2) → Finset (Fin n × Finset (Fin n)) :=
fun {n} a b => {e ∈ cubeEdges n | b e.1 + linForm (a e.1) e.2 = 1}
def MathProofs.Erdos86.Barriers.linForm : {n : ℕ} → (Fin n → ZMod 2) → Finset (Fin n) → ZMod 2 :=
fun {n} c x => ∑ j ∈ x, c j
def MathProofs.Erdos86.Barriers.cubeEdges : (n : ℕ) → Finset (Fin n × Finset (Fin n)) :=
fun n => {e | e.1 ∉ e.2}
def MathProofs.Erdos86.Barriers.SquareFree : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Prop :=
fun {n} E => ∀ (i j : Fin n) (x : Finset (Fin n)), i ≠ j → i ∉ x → j ∉ x → ¬IsFullSquare E i j x
def MathProofs.Erdos86.Barriers.IsFullSquare : {n : ℕ} →
  Finset (Fin n × Finset (Fin n)) → Fin n → Fin n → Finset (Fin n) → Prop :=
fun {n} E i j x => (i, x) ∈ E ∧ (j, x) ∈ E ∧ (j, insert i x) ∈ E ∧ (i, insert j x) ∈ E
def MathProofs.Erdos86.Barriers.density : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → ℝ :=
fun {n} E => ↑E.card / (↑n * 2 ^ (n - 1))
def MathProofs.Erdos86.Barriers.deletionFraction : {n : ℕ} →
  Finset (Fin n × Finset (Fin n)) → Finset (Fin n × Finset (Fin n)) → ℝ :=
fun {n} S G => ↑(S \ G).card / (↑n * 2 ^ (n - 1))
def MathProofs.Erdos86.Barriers.layerSeed : (n : ℕ) → ℕ → Finset (Fin n × Finset (Fin n)) :=
fun n p => {e ∈ cubeEdges n | e.2.card % 2 = p % 2}
def MathProofs.Erdos86.Barriers.IsBlockWeightDescription : {n b : ℕ} →
  (Fin n → Fin b) → Finset (Fin n × Finset (Fin n)) → Prop :=
fun {n b} blk H =>
  H ⊆ cubeEdges n ∧ ∀ (i : Fin n), ∃ g, ∀ (x : Finset (Fin n)), i ∉ x → ((i, x) ∈ H ↔ g (blockWeights blk x))
def MathProofs.Erdos86.Barriers.blockWeights : {n b : ℕ} → (Fin n → Fin b) → Finset (Fin n) → Fin b → ℕ :=
fun {n b} blk x β => {j ∈ x | blk j = β}.card
@squareFree_iff_cycleGraph_free : ∀ {n : ℕ} {E : Finset (Fin n × Finset (Fin n))},
  E ⊆ cubeEdges n → (SquareFree E ↔ (SimpleGraph.cycleGraph 4).Free (toGraph E))
@cubeGraph_adj_iff : ∀ {n : ℕ} {u v : Finset (Fin n)}, (toGraph (cubeEdges n)).Adj u v ↔ ∃ i, v = flipCoord i u
@TournamentRank.rank_allOnes_add_one_ge : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι],
  Fintype.card ι - 1 ≤ ((Matrix.of fun x x_1 => 1) + 1).rank
@TournamentRank.tournament_add_transpose : ∀ {ι : Type u_1} [inst : DecidableEq ι] (B : ι → ι → ZMod 2),
  (∀ (i : ι), B i i = 0) →
    (∀ (i j : ι), i ≠ j → B i j + B j i = 1) → Matrix.of B + (Matrix.of B).transpose = (Matrix.of fun x x_1 => 1) + 1
@TournamentRank.tournament_rank_ge : ∀ {ι : Type u_1} [inst : Fintype ι] [DecidableEq ι] (B : ι → ι → ZMod 2),
  (∀ (i : ι), B i i = 0) → (∀ (i j : ι), i ≠ j → B i j + B j i = 1) → Fintype.card ι - 1 ≤ 2 * (Matrix.of B).rank
@TournamentRank.induced_tournament_rank_ge : ∀ {n : ℕ} (a : Fin n → Fin n → ZMod 2),
  IsTournament a → ∀ (S : Finset (Fin n)), S.card - 1 ≤ 2 * (Matrix.of fun j k => a ↑j ↑k).rank
def MathProofs.Erdos86.Barriers.IsTournament : {m : ℕ} → (Fin m → Fin m → ZMod 2) → Prop :=
fun {m} a => (∀ (i : Fin m), a i i = 0) ∧ ∀ (i j : Fin m), i ≠ j → a i j + a j i = 1
'MathProofs.Erdos86.Barriers.layerSeed_squareFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_approximate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_singleBlockExact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.squareFree_iff_cycleGraph_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.cubeGraph_adj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.transitive_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.rank_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.rank_allOnes_add_one_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.tournament_add_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.tournament_rank_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.induced_tournament_rank_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
MathProofs.Erdos86.Barriers.Cube: 30 constants (theorems 25, defs 5, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.Seeds: 19 constants (theorems 1, defs 18, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.Statements: 34 constants (theorems 10, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.WeightBlocksExact: 26 constants (theorems 24, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.LayerSeed: 31 constants (theorems 29, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.LayerDensity: 39 constants (theorems 36, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.WeightBlocksDensity: 49 constants (theorems 45, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.C4Free: 20 constants (theorems 18, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.TransitiveExact: 126 constants (theorems 122, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.TournamentRank: 7 constants (theorems 7, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
total constants swept: 381
```

### 13.7 Paper revision

`preprints/erdos86-q8-nonodd-682/paper.tex` was revised again in place: 801 → 941 lines (182 insertions, 42
deletions), 14 → 16 pages.

* **Front matter.** The title, and the PDF title metadata, now end "… a non-odd-square 682-edge subgraph of Q8 and
  three construction barriers". The date line is unchanged.
* **Abstract, introduction, "Provenance and scope".**
  * They now name three barriers instead of two, and state the transitive-seed result exactly.
  * The rank lemma is described as one step of the proof that affine odd-square seeds are stable.
  * The provenance paragraph cites Theorems 2 and 3 of PROOF.md and names the rank step of its Theorem 1.
* **Section 7, now "Three construction barriers in every dimension".**
  * Definition 7.1(c) defines `f_i`, the affine seed `S(a, b)`, tournaments and transitive tournaments.
  * New Theorem 7.3 is PROOF.md Theorem 2. It is followed by the density consequence `ρ(G) ≤ 1/2 + 5/(6n)`,
    labelled as a direct calculation that is not separately formalized.
  * New Lemma 7.5 is the rank step of PROOF.md Theorem 1. It is followed by the statement that the rest of that
    proof is not formalized and that Theorem 1 is not claimed.
  * Renumbering: the WEIGHT-BLOCKS.md theorem is now Theorem 7.4, and the bridge is Proposition 7.6.
  * Proofs: "The Lean proofs follow the notes" now exempts Theorem 7.3, whose Lean proof counts directly instead of
    using König's theorem. The proof sketches of Theorem 7.3 and Lemma 7.5 follow the Lean route of §13.3.
  * New listings:
    * the definitions `linForm`, `affineSeed`, `IsTournament` and `IsTransitiveTournament`;
    * the proposition `Theorem2`, and `theorem transitive_exact : Theorem2`;
    * the statements of the four `TournamentRank` lemmas.
  * Verification (§7.5):
    * the first-revision bullets now say explicitly that they cover the eight modules of `f161bf1d2`;
    * a new "Second revision" paragraph gives this lane's commits, the unchanged statements, the builds, the axioms
      (381 constants), the scans and the kernel replays;
    * Table 2 has five new rows.
  * Trust base: `ZMod 2`, equivalences and matrix rank are added to the trusted Mathlib definitions.
  * Section 7.6: `Theorem2` is removed from the unproved list. Theorem 1's entry says that Lemma 7.5 proves one step
    of its proof. The paragraph on missing tools no longer names König's theorem.
* **Section 8 (Scope).** It now names the three barrier theorems, Lemma 7.5 and Proposition 7.6. It adds: "Lemma 7.5
  is one step of the proof of PROOF.md, Theorem 1; that theorem is not claimed."
* **No overclaim.**
  * The paper claims exactly the Section 3 certificate, Theorems 7.2–7.4, Lemma 7.5 and Proposition 7.6.
  * Table 2 ties each result of Section 7 to a named Lean theorem.
  * Section 7.6 lists all 16 unproved propositions by name.
* **Listings check.** The checker is `listing_check3.py`: Appendix E's `listing_check2.py` with four more symbol
  substitutions, shown in the diff below. Its SHA-256 is
  `cddcd2f16f5549be08087bbdc165141a5fbab6790cb41a139d30c65688cd3973`. On the final worktree (`logs/52-*`) it
  reports `blocks=7 declarations=56 verbatim=56 leftover TeX macros=[]` and exits 0.

  ```
  $ diff listing_check2.py listing_check3.py
  17c17,18
  <         (r"\BETA{}", "β"), (r"\BS{}", "\\"),
  ---
  >         (r"\BETA{}", "β"), (r"\BS{}", "\\"), (r"\EQUIV{}", "≃"), (r"\TR{}", "ᵀ"),
  >         (r"\IOTA{}", "ι"), (r"\SIGMA{}", "σ"),
  ```
* **Negative control** (`logs/55-*`). A scratch copy of the final `paper.tex` had exactly one edit: `2 *` became
  `3 *` in the listing of `induced_tournament_rank_ge`. On that copy the checker printed
  `MISS theorem induced_tournament_rank_ge …` and `blocks=7 declarations=56 verbatim=55 leftover TeX macros=[]`,
  and exited 1.
* **Build.** The setup is as in §12.8:
  * Tectonic 0.17.0, offline (`--only-cached --untrusted`), in a scratch directory;
  * `SOURCE_DATE_EPOCH=1796860800`;
  * `cmp` confirmed that the scratch `paper.tex` equals the worktree copy, and only `paper.pdf` was copied back.
* **First build of this revision.** It failed in `xdvipdfmx`, with exit 1:

  ```
  warning: Tectonic unable to generate PK font "lmss8.pfb" (dpi 600) on-the-fly
  warning: Could not locate a virtual/physical font for TFM "rm-lmss8".
  error: the xdvipdfmx engine had an unrecoverable error
  caused by: Cannot proceed without .vf or "physical" font for PDF output...
  ```

  * The transpose had been written `B^{\mathsf T}`, which needs the Latin Modern Sans font. That font is not in the
    offline cache. The transpose is now written `B^{\top}`.
  * The same run reported one overfull `\hbox` (10.5 pt, in the module paragraph of §7.4). It was fixed by
    rewording.
  * The final run of the same log (`logs/53-*`) overwrote that run's log. The lines above are quoted from the
    session transcript.
  * The final build has no warning.
* **Visual check.** All 16 pages were rendered with `pdftoppm -r 70` and inspected one at a time:
  * the title and abstract;
  * Sections 1–6, unchanged apart from the introduction and provenance paragraphs;
  * all of Section 7: definitions, theorem layout, proofs, the Lean listings with their symbols, and Table 2;
  * Sections 7.6 and 8, the references and the mask table.

  No layout problem, clipped text or missing glyph was seen in the final build.

Recorded output (`logs/53-*`, `logs/54-*`):

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex   (scratch dir texbuild2; Tectonic 0.17.0)
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.aux" changed ...
note: Running xdvipdfmx ...
note: Writing `paper.log` (15.71875 KiB)
note: Writing `paper.pdf` (147.85546875 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
exit=0
$ grep -c -i -E "overfull|underfull|missing character|undefined|Token not allowed|LaTeX Warning|Font Warning" paper.log
0
Output written on paper.xdv (16 pages, 98144 bytes).
$ sha256sum paper.tex paper.pdf
f492249db254facb12a7b0ae999b6f909b6ea082f3e5462d838c73ade3daefa2  paper.tex
d4a9b33648c6ccdd22c9e8bc7383a60125c0c48755ef770523e2ec46f12ddcdc  paper.pdf
$ wc -l paper.tex
941
$ pdfinfo paper.pdf (selected)
Title:           Kernel-checked results on C4-free subgraphs of hypercubes: a non-odd-square 682-edge subgraph of Q8 and three construction barriers
Author:          Derek Blair
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 16:00:00 2026 PST
Pages:           16
Page size:       612 x 792 pts (letter)
PDF version:     1.5
$ pdffonts | awk emb!=yes count
0
$ pdftotext paper.pdf - | grep -c U+FFFD
0
```

* **Fonts.** `pdffonts` lists 24 entries for 21 distinct fonts, all embedded and subset. The fonts are Latin Modern
  Roman, Mono, Math Italic, Math Symbols and Math Extension in several sizes, plus `MSBM10`.
* **Size.** The file is 151,404 bytes. `pdftotext paper.pdf - | wc -w` gives 9,374.

### 13.8 Remaining gap (exact; supersedes §12.9)

> *Forward note, 2026-12-10.* Superseded by §14.8. `Theorem1` (`affine_stability`) and the three `Theorem4`
> propositions (`block_affine_noDeletions`, `block_affine_explicit`, `block_affine_rate`) are now proved (§14).

None of the following has a Lean proof. Each is stated in `Statements.lean` (§12.4), which is unchanged, and can
be proved against that statement.

| Claim(s) | Lean `Prop`(s) | What a proof needs, per the notes |
|---|---|---|
| PROOF.md Theorem 1 | `Theorem1` | **Done:** the rank step (`TournamentRank`). **Still needed** (PROOF.md:43–102): the rank of the affine map `x ↦ (f_j(x))_{j∈O_i}` is at least that of its `O_i`-column submatrix; the output of an affine map of rank `r` is uniform on an affine subspace; the small-weight bound `2^(−(d_i−1)/2) Σ_{k≤d_i/16} C(d_i, k) ≤ 2·2^(−d_i/8)`, via `(17/16)^8 < 2`; the sorted-outdegree bound (the `k`-th smallest outdegree is at least `(k−1)/2`) and the geometric sum `≤ 64m`; the charging `Σ d_i A_i ≤ 16R(n−1)`; the mass bound `X < 2 + √(32R(n−1)/m)`; the seed size `≤ (n+1)m/2`; the assembly |
| Theorem 4 (3 claims) | `Theorem4_noDeletions`, `Theorem4_explicit`, `Theorem4_rate` | block-tournament representatives; the rank/low-weight argument of Theorem 1; charging; the cutoff `K` and its optimization |
| the unnumbered theorem | `Theorem5` | the out-clique union bound with rank at least `(s_i − 1)/2`; the `log₂ n` term |
| Theorem 6 (2 claims) | `Theorem6`, `Theorem6_particular` | pairwise independence over `F₂` and Chebyshev's inequality (`Var(Y_i) ≤ d_i/4`); the choice `K = ⌈√(n + δn²)⌉` |
| Theorem 7 (5 claims) | `Theorem7_linearForms`, `Theorem7_quadratic`, `Theorem7_constantGrowth`, `Theorem7_quadraticRate`, `Theorem7_approximate` | finite multicolor Ramsey; the quadratic bias lemma; supersaturation; the quantitative constants |
| SPECTRAL.md (4 claims) | `Spectral_main`, `Spectral_bounded`, `Spectral_linear`, `Spectral_cosets` | the Green–Sanders quantitative idempotent theorem, which is not in the pinned Mathlib (§12.9). The brief put it out of scope for this tranche |
| §1.2, 33 finite Q8 paragraphs | none | a Lean statement of each finite claim, plus a kernel-checkable certificate for each exclusion it asserts |

`Theorem2` is no longer part of the gap. The brief's item 2, the rank lemma as a standalone lemma, is done. This
tranche did not start the rest of Theorem 1 or the 33 Q8 paragraphs.

### 13.9 Placement and process

* **Placement.** As in §12.10:
  * both modules are in `lean/MathProofs/Erdos86/Barriers/` and are wired into `lean/Main.lean` like the others;
  * the preprint was revised in place under `preprints/erdos86-q8-nonodd-682/`;
  * no new top-level structure was created.

  The audit file and the listing checker are not in the repository. They are reproduced in Appendix F and §13.7.
* **Catalogue.** Unchanged, as in §12.10.
* **Process.**
  * Only the repo-pinned toolchain was used, with no floating pin and no install.
  * No `sorry`, `admit` or `native_decide`, no new `axiom`, and no options.
  * Builds ran one at a time. `leanchecker` was always given an explicit module and a capped cgroup.
  * Every push was fast-forward only, after the `git ls-remote` check.
  * No merge, no un-draft and no PR comment.

## 14. Formalization lane `math-formalize3-293` (2026-12-10): **PARTIAL**

* **Lane:** `math-formalize3-293`, the third formalization tranche (brief `/tmp/brief-math-formalize3-293.md`),
  2026-12-10, machine `nibbles`. Formalizer: Claude Code (Claude Opus 5.5). It continued in the same worktree and
  session after the coordinator harvested §13 as PARTIAL.
* **Start state:**
  * the worktree was clean, detached at `602c0f952` (§13's commit);
  * `git ls-remote` showed the same head for `peter/erdos86-affine-stability-20261204`;
  * PR #293 was open and draft, and CI had reported `success` for `602c0f952` (push run 48535499696, pull-request
    run 48535510519).
* **Task (brief), in order:**
  1. complete the proof of `Theorem1` (PROOF.md Theorem 1) against the existing `Statements.lean` proposition,
     unchanged, building on the proved rank step, and name any missing ingredient precisely;
  2. if Theorem 1 lands, start PROOF.md Theorem 4 against its existing statement;
  3. otherwise, deliver the largest faithful increment and name the exact remaining gap, without weakening any
     statement. SPECTRAL.md (Green–Sanders) is out of scope for this tranche.

### 14.1 Verdict: **PARTIAL**

**Done:**
* **`Theorem1` is proved:** `affine_stability : Theorem1`, in the new module `AffineStability`.
* **All three Theorem 4 propositions are proved,** in the new module `BlockAffineStability`:
  * `block_affine_noDeletions : Theorem4_noDeletions`;
  * `block_affine_explicit : Theorem4_explicit`;
  * `block_affine_rate : Theorem4_rate`, with the universal constant `C = 70`.
* **The statements are unchanged.** They are the propositions listed in §12.4.
  * `git diff --exit-code 602c0f952 HEAD` exits 0 (`logs/99-*`). It covers the ten barrier modules of `602c0f952`,
    among them `Statements.lean`, `Seeds.lean`, `Cube.lean` and `C4Free.lean`, and the two Q8 modules.
  * 12 of the 24 headline statements are now proved.
* **Five supporting modules** hold the counting: `AffineCounting`, `TournamentCounting`, `BlockingSquares`,
  `CompleteBlocks` and `BlockAffine` (§14.2, §14.3). No ingredient of Theorem 1 or Theorem 4 is left unproved.
* All checks are clean (§14.4–§14.6):
  * a fresh build of each of the seven new modules, and the default target;
  * `#print axioms` of 57 theorems;
  * a sweep of all 602 constants of the 17 barrier modules;
  * `leanchecker` replays of all seven new modules.

  CI results are in §14.5.
* `paper.tex` and `paper.pdf` were revised to claim exactly this (§14.7).

**Not done** (the remaining gap, §14.8):
* 12 of the 24 statements still have no Lean proof:
  * the unnumbered theorem on square-free affine seeds without deletions (`Theorem5`);
  * Theorem 6 (2 claims) and Theorem 7 (5 claims);
  * all 4 SPECTRAL.md claims, which were out of scope for this tranche.
* The 33 finite Q8 "682 vs 683" paragraphs of §1.2 are still not stated in Lean.

**Headline status.** In Lean, now:
* the block Hamming-weight barrier is fully proved (§12);
* four of the affine barriers are proved:
  * Theorem 3, the alternating-layer seed (§12);
  * Theorem 2, the transitive tournament seed (§13);
  * Theorem 1, the affine seeds of tournaments, which PROOF.md:23–25 identifies with the affine odd-square seeds
    (this lane);
  * Theorem 4, block-affine seeds (this lane).

  The unnumbered theorem and Theorem 6, on arbitrary square-free affine seeds, are stated only;
* the quadratic (Theorem 7) and Fourier-spectral (SPECTRAL.md) barriers are stated only.

So the PR's headline (affine, quadratic and Fourier construction barriers) is still not proved in Lean. The
verdict stays **PARTIAL**.

### 14.2 Changes made by this lane

| Commit | Content |
|---|---|
| `d73f2c78c` | `AffineCounting.lean`, `TournamentCounting.lean` and the first version of `AffineStability.lean` (682 lines, with `affine_stability : Theorem1`); 3 import lines in `lean/Main.lean` |
| `0f3384017` | `BlockingSquares.lean`: the blocking-square counting, moved out of `AffineStability.lean` and stated for any blocker system instead of out-neighbourhoods only. `AffineStability.lean` shrinks to 176 lines. 1 import line |
| `f416aed2f` | `CompleteBlocks.lean`, `BlockAffine.lean` and `BlockAffineStability.lean` (the three `Theorem4` proofs); 3 import lines |
| this commit | this §14, the verdict-history row, dated forward notes (status note, §1.1, §2.1, §8, §9, §11, §12, §12.9, §13, §13.8) and Appendices G and H; revised `paper.tex` and `paper.pdf` |

The seven Lean files are new, in `lean/MathProofs/Erdos86/Barriers/` (2,186 lines). After its imports, each has a
module docstring that states its results and the proof route.

| Module | Lines | Contents |
|---|---|---|
| `AffineCounting` | 142 | fibres of an affine map over `F₂` (`card_ker_mul_pow_rank`, `card_filter_affine_mul_le`); the small-weight count (`card_lowWeight_mul_le`) |
| `TournamentCounting` | 190 | `outNbrs`; at most one vertex of outdegree 0 (`card_filter_outNbrs_eq_empty_le_one`); the Kraft-type inequality (`sum_pow_mul_pow_le`); the quadratic mass bound (`sq_sum_le`) |
| `BlockingSquares` | 639 | tournament rows (`card_sub_one_le_two_mul_rank`, `pow_seventeen_le`, `card_lowWeight_rows_mul_le`, `card_zeroSet_mul_le`); blocker systems (`IsBlockerSystem`, `blockers`, `IsEasy`); blocking (`blocked_square_seed`, `blockers_eq_empty_of_subset`); charging (`sum_card_blockers_le`); easy and hard edges (`card_easy_halve`, `card_easy_dir_mul_le`, `sum_hard_weight_le`); seed size (`two_mul_card_affineSeed_le`) |
| `AffineStability` | 176 | `isBlockerSystem_outNbrs`, `card_easy_le`, `card_hard_sq_le`, `stability_arith`; `affine_stability` |
| `CompleteBlocks` | 349 | complete blocks (`IsCompleteOn`); additions in a block and at a vertex (`addedIn`, `addedAt`); the pair code (`pairCode_injOn`, `sum_card_offDiag_addedAt_le`); the layer bound (`card_addedIn_sq_le`); matchings without deletions (`two_mul_card_addedIn_le`, `card_addedIn_mul_le_of_subset`) |
| `BlockAffine` | 422 | lemmas on `blockAffineMatrix` and its blocks (`block`, `isCompleteOn_block`); representatives (`repBlockers`, `isBlockerSystem_repBlockers`); `card_zeroRows_le_one`; no deletions (`pow_four_le`, `card_added_le_of_subset`); large blocks (`largeBlocks`, `exists_card_large_le`); small blocks (`card_smallEasy_le`, `card_smallHard_sq_le`) |
| `BlockAffineStability` | 268 | `explicit_arith`, `rate_arith`, `deletionFraction_le_one`; `block_affine_noDeletions`, `block_affine_explicit`, `block_affine_rate` |

SHA-256 (`logs/99-*`):

```
cb9a8406d584f70587f48775ca34b3e047772f5ce76e0aa931f77b621ea57503  lean/MathProofs/Erdos86/Barriers/AffineCounting.lean
d523b3fa5416d151231e2eeb54052ca26d8f647767bdb6e531238bbf72dfb20e  lean/MathProofs/Erdos86/Barriers/TournamentCounting.lean
0ddda5f1956f265bbc80b8770e266338bed42b37f2cf201541b6459aa82bdcd1  lean/MathProofs/Erdos86/Barriers/BlockingSquares.lean
43e518de32852fee6a43f3535af8607d150dffcc5f5af2566fa4f7bdf8254ce0  lean/MathProofs/Erdos86/Barriers/AffineStability.lean
8133cc0cf74dc797608b00215bd99864e3efbfb02515fbd4b68afc710d451e17  lean/MathProofs/Erdos86/Barriers/CompleteBlocks.lean
d09a93c6a75c072ccf29cc820b2159b177305e884b1cba34e3c5309282b24ead  lean/MathProofs/Erdos86/Barriers/BlockAffine.lean
263e1662a6a6cc23eb905578873a950308c85808cc51f96bb201aca6919a10f1  lean/MathProofs/Erdos86/Barriers/BlockAffineStability.lean
da656d027e8de6387a3ed6c68fc85638006d08b88ee90999412dd3c319892546  lean/Main.lean
```

* **`lean/Main.lean`.** Seven import lines were added after the `TournamentRank` import, in dependency order. The
  default target, and so CI, builds all seven modules.
* **Nothing else changed in Lean.** `git diff --stat 602c0f952 HEAD -- lean/` lists only these eight files, with
  2,193 insertions and no deletions (`logs/99-*`).
  * No lakefile, manifest, toolchain pin, research file or catalogue file was touched.
  * Nothing was installed.
* **Documentation and style** (`logs/99-*`, Appendix H). The seven modules have 106 declarations: 84 theorems, 20
  definitions, 1 structure and 1 instance.
  * All 20 definitions and the structure have docstrings, and so do 67 of the 84 theorems.
  * The 17 theorems without one are `mem_outNbrs`, `not_mem_outNbrs_self`, `outNbrs_subset_erase`,
    `card_sinkColourings`, `rowMatrix_mulVec_indicator`, `IsBlockerSystem.ne`, `flipCoord_injective`,
    `mem_addedAt`, `blockAffineMatrix_self`, `blockAffineMatrix_of_blk_eq`, `blockAffineMatrix_of_blk_ne`,
    `mem_block`, `isCompleteOn_block`, `sum_card_block`, `card_repBlockers`, `isBlockerSystem_repBlockers` and
    `notMem_largeBlocks`.
  * The instance is the anonymous `DecidablePred` instance for `IsEasy`.
  * No line is longer than 100 characters.
* **Pushes.** As in §13.2, each push fast-forwarded the branch: `602c0f952..d73f2c78c`, then
  `d73f2c78c..f416aed2f`, which carried `0f3384017` and `f416aed2f`. Each push was made only after `git ls-remote`
  showed the remote head equal to the parent of the pushed range. The PR was not merged, stayed draft, and was not
  commented on.

### 14.3 Proofs: method and deviations from the notes

Notation, as in the module docstrings:
* `m = 2^(n−1)`, `R = |S \ G|`, `δ = R/(nm)` and `f_j(x) = b_j + Σ_{k∈x} a_jk`;
* for Theorem 1, `O_i = {j : a_ij = 1}` and `d_i = |O_i|`.

**`affine_stability` (PROOF.md:30–102).** The Lean proof keeps the notes' decomposition of the added edges into easy
and hard ones:
* **Blocker system** (`isBlockerSystem_outNbrs`). For `j ∈ O_i`, `a_ij = 1` and `a_ji = 0`, and `a` induces a
  tournament on `O_i`. The lemmas of `BlockingSquares` hold for any such family of blocker sets `C i`. Theorem 1
  takes `C i = O_i`.
* **Blocking** (`blocked_square_seed`). Let `(i, x)` be a non-seed edge and `j ∈ O_i` with `f_j(x) = 1`. Then the
  other three edges of the `(i, j)`-square through `(i, x)` are seed edges. Such `j` are the *blockers* of `(i, x)`,
  and `k(i, x)` counts them.
* **Charging** (`sum_card_blockers_le`). `Σ_{e ∈ G \ S} k(e) ≤ (n − 1)R`. Code each pair of an added edge and a
  blocker by a seed edge of their square that is missing from `G`, together with the other direction of the square.
  The code is injective, because a blocked square has exactly one non-seed edge.
* **Rank and fibres** (`card_sub_one_le_two_mul_rank`, `card_lowWeight_rows_mul_le`).
  * The rank of the `O_i × [n]` coefficient matrix is at least that of its `O_i × O_i` submatrix
    (`Matrix.rank_submatrix_le`). By the rank step of §13 (`TournamentRank`), that is at least `(d_i − 1)/2`.
  * Every fibre of an affine map over `F₂` is empty or a translate of its kernel (`AffineCounting`).
  * Weighting the binomial expansion of `17^d` by 16 on each zero coordinate counts the words of small weight
    (`card_lowWeight_mul_le`). Also `17^d · 16^⌊d/16⌋ ≤ 2 · 15^d · 2^⌊d/2⌋` (`pow_seventeen_le`).
  * Together: at most `2 · (15/16)^{d_i} · 2^n` vertices `x` have at most `d_i/16` of the forms `f_j`, `j ∈ O_i`,
    equal to 1.
* **Easy edges** (`card_easy_halve`, `card_easy_dir_mul_le`, `card_easy_le`). Call `(i, x)` easy when
  `16 k(i, x) ≤ d_i`.
  * The forms `f_j`, `j ∈ O_i`, do not depend on bit `i`, because `a_ji = 0`. So exactly half of those vertices
    have `i ∉ x`, and direction `i` has at most `(15/16)^{d_i} · 2^n` easy edges.
  * The Kraft-type inequality with `t = 15`, `Σ_i 15^{d_i} 16^{n−1−d_i} ≤ 16^n`, bounds the total by
    `16 · 2^n = 32m`.
* **Hard edges** (`sum_hard_weight_le`, `card_hard_sq_le`).
  * A non-easy edge has `2d_i + 1 ≤ 32 k`. So, by charging, the weights `2d_i + 1` of the hard added edges sum to at
    most `32(n − 1)R`.
  * Let `A_i ≤ m` count the hard added edges in direction `i`, and `H = Σ_i A_i`. The quadratic mass bound
    `H² ≤ m Σ_i (2d_i + 1)A_i` then gives `H² ≤ 32m(n − 1)R`.
* **Seed size** (`card_filter_outNbrs_eq_empty_le_one`, `two_mul_card_affineSeed_le`). At most one direction has
  outdegree 0, so `2|S| ≤ (n + 1)m`.
* **Assembly** (`stability_arith`). `|G| = |S| − R + |G \ S|`, and `G \ S` is covered by the easy edges and the hard
  added edges. This gives `ρ(G) ≤ 1/2 − δ + 65/(2n) + √(32δ)`, which is at most the stated
  `1/2 − δ + 67/n + √(32δ)`.

**The `block_affine` theorems (PROOF.md:206–268).** Here `S = S(a, b)` with `a = blockAffineMatrix blk T`, and `d_β`
and `b_β` are the outdegree in `T` and the size of the block `β`.
* **Within a block** (`CompleteBlocks`, `isCompleteOn_block`).
  * `a_ij = 1` for distinct `i, j` in one block `D`, so an `(i, j)`-square has exactly one seed edge in each of its
    two directions.
  * Two added edges of `G` in directions of `D` at a common vertex therefore span a square whose other two edges are
    seed edges, and one of those is deleted.
  * Coding ordered pairs of such additions by that deleted edge, the other direction of the square and an
    orientation bit gives `Σ_v a_v(a_v − 1) ≤ 2|D|R_D`. Here `a_v` counts the additions at `v`, and `A_D` and
    `R_D` count the additions and deletions in directions of `D`.
  * Cauchy–Schwarz over the `2^n` vertices then gives `A_D² ≤ m(|D|R_D + A_D)`.
  * Without deletions in `D`, the additions in `D` form a matching.
* **Blockers** (`repBlockers`, `isBlockerSystem_repBlockers`, `card_repBlockers`). Fix one direction in each block.
  For a direction `i`, the representatives of the out-neighbour blocks of `blk i` form a blocker set `C_i` with
  `|C_i| = d_{blk i}`. So blocking, charging and the easy-edge count of Theorem 1 hold with `C_i` in place of `O_i`.
* **(a), no deletions** (`card_added_le_of_subset`, `block_affine_noDeletions`).
  * An added edge has no blocker. So both its endpoints lie in the zero set of the `d_β` representative forms,
    which has at most `2^{n−⌊d_β/2⌋}` vertices (`card_zeroSet_mul_le`).
  * The additions in block `β` form a matching. So they number at most `m 2^{−⌊d_β/2⌋} ≤ 2m(3/4)^{d_β}`
    (`pow_four_le`).
  * The Kraft-type inequality for `T` with `t = 3` bounds the total by `8m`.
  * Only a singleton sink block can contribute an all-zero row (`card_zeroRows_le_one`), so `2|S| ≤ (n + 1)m`.
  * Hence `ρ(G) ≤ 1/2 + 17/(2n) ≤ 1/2 + 11/n`.
* **(b), explicit bound** (`exists_card_large_le`, `card_smallEasy_le`, `card_smallHard_sq_le`, `explicit_arith`).
  Fix `K ≥ 1`.
  * Large blocks, `b_β > K`. The layer bound gives `(A_β − m)² ≤ m b_β R_β`. There are `L ≤ n/K` large blocks,
    and Cauchy–Schwarz bounds their additions by `Lm + U` with `U² ≤ nmR`.
  * Small blocks, `b_β ≤ K`. They have at most `16K · 2^n = 32Km` easy additions, by the Kraft-type inequality
    for `T` with `t = 15` and at most `K` directions per block. Their hard additions `H` satisfy
    `H² ≤ Km · 32(n − 1)R`, by the quadratic mass bound for `T` with masses at most `Km` per block.
  * Assembly: `ρ(G) ≤ 1/2 − δ + (32K + 1/2)/n + 1/K + √δ + √(32Kδ)`. This implies the stated bound, which has
    `66K + 1/2`.
* **(c), rate** (`rate_arith`, `deletionFraction_le_one`, `block_affine_rate`).
  * Put `p = δ^{1/3}`, `q = n^{−1/2}` and `K = ⌊1/max(p, q)⌋₊`. Since `δ ≤ 1` and `n ≥ 1`, `K ≥ 1`.
  * Then (b) gives `ρ(G) ≤ 1/2 + 9p + 137q/2 ≤ 1/2 + 70(p + q)`.
  * The constant `C = 70` is fixed before `n`, `S` and `G`, as `Theorem4_rate` requires.

Deviations from the notes. All of them are in the proofs; every statement is the one of §12.4.
* **A Kraft-type inequality instead of sorted outdegrees.**
  * The notes bound sums over directions by sorting the outdegrees, using that the `k`-th smallest is at least
    `(k − 1)/2`, and summing a geometric series.
  * The Lean proofs use `Σ_i t^{d_i}(t + 1)^{n−1−d_i} ≤ (t + 1)^n`, for every tournament and every `t`
    (`sum_pow_mul_pow_le`). Its proof counts `(t + 1)`-colourings: the colourings in which `i` has colour 0 and
    every out-neighbour of `i` has a nonzero colour are disjoint for distinct `i`.
  * This gives smaller totals than the notes:
    * `32m` easy edges in Theorem 1 (notes: `64m`);
    * `8m` additions in Theorem 4(a) (notes: fewer than `10m`);
    * `32Km` easy additions in the small blocks of Theorem 4(b) (notes: `64Km`).
* **The per-direction low-weight bound** is `2(15/16)^d` of the vertices, not the notes' `2 · 2^{−d/8}`.
  * It has the form `(t/(t + 1))^d` that the Kraft-type inequality sums.
  * `pow_seventeen_le` replaces the notes' auxiliary estimate `(17/16)^8 < 2`.
* **A quadratic mass bound instead of sorted filling.**
  * The notes bound the hard mass through `Σ d_i A_i ≤ 16R(n − 1)` and `X < k + 1 ≤ 2 + √(32R(n − 1)/m)`.
  * The Lean proofs charge the weights `2d_i + 1`, which sum to at most `32(n − 1)R` over the hard added edges. They
    then use `(Σ A_i)² ≤ M Σ (2d_i + 1)A_i` for `A_i ≤ M` (`sq_sum_le`).
  * This removes the notes' additive term `2m` in Theorem 1 and `2Km` in Theorem 4(b).
* **Constants.** The Lean proofs reach smaller constants and then weaken them to the stated bounds:
  * `65/(2n)` for Theorem 1 (stated: `67/n`);
  * `17/(2n)` for Theorem 4(a) (stated: `11/n`);
  * `(32K + 1/2)/n` for Theorem 4(b) (stated: `(66K + 1/2)/n`).

  The notes give no constant for Theorem 4(c); Lean proves it with `C = 70`.
* **The layer bound in large blocks.**
  * The notes count at most `b_I − 1` internal squares per deleted edge. The Lean pair code allows any of the
    `|D| = b_β` directions of the block, which gives `Σ_v a_v(a_v − 1) ≤ 2b_βR_β`.
  * The per-block bound is still the notes' `N/2 + √(N b_I R_I/2)`, which is `m + √(m b_β R_β)` with `N = 2^n`.
* **The cutoff `K`.** The notes take the integer part of `min(δ^{−1/3}, √n)` for `δ > 0`. Lean's
  `⌊1/max(δ^{1/3}, n^{−1/2})⌋₊` is the same number for `δ > 0`, and it is `⌊√n⌋` for `δ = 0`. So one choice covers
  every case.
* **Shared counting.**
  * The notes prove the small-block part of Theorem 4 by "the same affine rank/low-weight argument from Theorem 1".
    In Lean this is literal.
  * Commit `0f3384017` moved blocking, charging, the easy and hard counts and the seed size into `BlockingSquares`,
    stated for any blocker system. Theorem 1 uses it with out-neighbourhoods, and Theorem 4 with block
    representatives.
* **Overlap with `LayerDensity`.**
  * The alternating-layer seed is the affine seed of the complete matrix with constant `b`. `CompleteBlocks`
    therefore generalizes the pair-code argument of `LayerDensity` (§12) to any complete block of any affine seed.
  * `LayerDensity` was left unchanged, so the two proofs coexist (§14.9).

### 14.4 Builds, scans and kernel replay (commands, exit codes, logs)

All Lean commands ran one after another from `lean/`, with `PATH=$HOME/.elan/bin:$PATH` and the repo-pinned
toolchain, as in §12.6. The scans ran from the worktree root. The final pass V1–V21 ran on the final sources (`HEAD`
`f416aed2f`, with only the paper files modified). Its logs are `logs/83-*` to `logs/100-*`, kept in the lane
scratchpad. V1 deleted the build products of the seven new modules. So the `Built` lines of V2–V8 show that Lake
compiled each module from source in that run.

| # | Command | Exit | Wall / peak RSS | Log line |
|---|---|---|---|---|
| V1 | delete the build products of the seven new modules (`find .lake/build -path '*/Erdos86/Barriers/<module>.*'`, then `rm -f`) | **0** | – | `count=77`, then `count=0` |
| V2 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.AffineCounting` | **0** | 2.19 s / 2,440,212 KB | `⚠ [1892/1892] Built MathProofs.Erdos86.Barriers.AffineCounting (1.1s)` |
| V3 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.TournamentCounting` | **0** | 1.99 s / 2,012,248 KB | `⚠ [1286/1286] Built MathProofs.Erdos86.Barriers.TournamentCounting (980ms)` |
| V4 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.BlockingSquares` | **0** | 3.04 s / 2,806,360 KB | `✔ [2360/2360] Built MathProofs.Erdos86.Barriers.BlockingSquares (1.9s)` |
| V5 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.AffineStability` | **0** | 2.81 s / 2,775,760 KB | `✔ [2361/2361] Built MathProofs.Erdos86.Barriers.AffineStability (1.6s)` |
| V6 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.CompleteBlocks` | **0** | 2.59 s / 2,794,020 KB | `⚠ [2370/2370] Built MathProofs.Erdos86.Barriers.CompleteBlocks (1.4s)` |
| V7 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.BlockAffine` | **0** | 2.90 s / 2,791,680 KB | `✔ [2371/2371] Built MathProofs.Erdos86.Barriers.BlockAffine (1.7s)` |
| V8 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.BlockAffineStability` | **0** | 4.80 s / 2,829,176 KB | `⚠ [2372/2372] Built MathProofs.Erdos86.Barriers.BlockAffineStability (3.6s)` |
| V9 | `/usr/bin/time lake build` (default target) | **0** | 5.33 s / 1,172,432 KB | `Built …AffineCounting:c.o (79ms)` and the six other new `c.o` objects; `Build completed successfully (18322 jobs).` |
| V10 | `leanchecker MathProofs.Erdos86.Barriers.AffineCounting` | **0** | 1.96 s / 2,097,112 KB | (silent on success) |
| V11 | `leanchecker MathProofs.Erdos86.Barriers.TournamentCounting` | **0** | 1.85 s / 1,687,064 KB | (silent on success) |
| V12 | `leanchecker MathProofs.Erdos86.Barriers.BlockingSquares` | **0** | 2.15 s / 2,406,420 KB | (silent on success) |
| V13 | `leanchecker MathProofs.Erdos86.Barriers.AffineStability` | **0** | 2.08 s / 2,408,668 KB | (silent on success) |
| V14 | `leanchecker MathProofs.Erdos86.Barriers.CompleteBlocks` | **0** | 2.07 s / 2,412,620 KB | (silent on success) |
| V15 | `leanchecker MathProofs.Erdos86.Barriers.BlockAffine` | **0** | 2.10 s / 2,409,184 KB | (silent on success) |
| V16 | `leanchecker MathProofs.Erdos86.Barriers.BlockAffineStability` | **0** | 2.13 s / 2,418,520 KB | (silent on success) |
| V17 | `lake env lean <scratch>/audit/AxiomAuditBarriers4.lean` (Appendix G) | **0** | 2.18 s / 2,871,272 KB | (§14.6) |
| V18 | `grep -n -w -E "sorry\|admit\|native_decide\|axiom\|implemented_by\|extern\|unsafe\|opaque\|partial"` over the seven new modules and `lean/Main.lean` | 1 (no match) | – | (no output) |
| V19 | `grep -n -E "set_option\|maxHeartbeats\|maxRecDepth"` over the seven new modules | 1 (no match) | – | (no output) |
| V20 | `git diff --exit-code 602c0f952 HEAD --` the ten barrier modules of `602c0f952`, `NonOdd682.lean` and `NonOddVariants.lean` | **0** | – | (no output) |
| V21 | `python3 -I doccheck.py` over the seven new modules (Appendix H) | 1 | – | `total declarations=106 undocumented=18` (§14.2) |

Notes on the table:
* **Warnings.** Every warning line in V2–V8 is Lake's module-system advisory, as in §12.6.
  * Each new module gets one advisory per Mathlib import: `AffineCounting` 5, `TournamentCounting` 2,
    `CompleteBlocks` 2 and `BlockAffineStability` 1. `BlockingSquares`, `AffineStability` and `BlockAffine` import
    only project modules and get none.
  * The other advisories are for modules replayed as dependencies. Examples are `Cube` 7, `Seeds` 1,
    `Statements` 2, `C4Free` 3 and `TournamentRank` 2.
  * V9 has 691 warning lines, the same set as the development build of log 71. 383 of them are advisories. The other
    308 come from modules outside `Barriers` that this lane did not change; the largest source is
    `Mathproofs/Combinatorics/Girth5Floor3v.lean`, with 133. No warning line names a `Barriers` file with a line
    number.
* **V9.** The log shows `Built … :c.o` for the seven new modules and nothing else rebuilt: Lake found `Main` and
  the executable up to date. CI linked the executable in every run (§14.5).
* **Kernel replay (V10–V16)** used the same setup as §12.6:
  * an explicit module name;
  * `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0` and `timeout 900`;
  * a non-`--fresh` replay.
* **V20** shows that the statement layer and the earlier proofs are unchanged.
* **V21** exits 1 by design whenever a declaration has no docstring. Docstrings are not required, and §14.2 lists
  the 18 declarations without one.
* **Development runs** (`logs/57-*` to `logs/78-*`). The same checks also ran while each module was written.
  * Logs 57–65 are for commit `d73f2c78c`, with the first version of `AffineStability`:
    * builds (57–59) and a default build (60), each ending in Lake's `Build completed successfully` line. These four
      logs did not record the shell exit code;
    * `leanchecker` of the three modules (61–63), exit 0;
    * the audit at that stage (64): 29 theorems, all standard, and 486 constants in 13 modules;
    * a scan (65), with no match and `git diff --exit-code 602c0f952` 0.
  * Logs 66–78 repeat these checks for the five modules of `0f3384017` and `f416aed2f`, on their final sources:
    * builds 66–70 and the default build 71, exit 0. Log 71 took 7.76 s and peaked at 6,765,360 KB;
    * `leanchecker` 72–76, exit 0;
    * audit 77, whose output is identical to V17's;
    * scan 78, with no match and `git diff --exit-code` 0.

  The final pass supersedes them.
* **Memory and disk.** Builds ran one at a time.
  * The largest peak RSS of a single-module build was 2,829,176 KB (V8). The largest of any command in this
    tranche was 6,765,360 KB (log 71).
  * At the end of the lane, 508 GB were free on `/` (the floor is 100 GB). About 19 of the 30 GB of memory were
    available.

### 14.5 CI (cross-reference only, not first-hand)

GitHub "Lean Action CI" (`leanprover/lean-action@v1`, which runs `lake build` of the default target) reported
`success` on both the push run and the pull-request run of each pushed head. Times are UTC.

| Commit | Push run | Pull-request run |
|---|---|---|
| `d73f2c78c` | 48547426113, `success` (12:36:59–12:52:28) | 48547435190, `success` (12:37:03–13:05:33) |
| `f416aed2f` | 48554147211, `success` (13:14:55–13:19:16) | 48554157081, `success` (13:14:58–13:18:07) |

`0f3384017` was pushed together with `f416aed2f` and has no run of its own; the `f416aed2f` runs build its content.
The four logs were fetched with `gh run view <id> --log`:

| Run | Cache | Lines |
|---|---|---|
| 48547426113 | not found | `Built …AffineCounting (3.8s)`, `Built …TournamentCounting (4.0s)`, `Built …AffineStability (4.8s)`, `Built Main (3.2s)`, `Built mathproofs:exe (2.4s)`, `Build completed successfully (18314 jobs).` |
| 48547435190 | not found | `Built …AffineCounting (3.2s)`, `Built …TournamentCounting (3.2s)`, `Built …AffineStability (5.6s)`, `Built Main (3.0s)`, `Built mathproofs:exe (4.5s)`, `Build completed successfully (18456 jobs).` |
| 48554147211 | restored | `Built …AffineCounting (2.5s)`, `Built …TournamentCounting (2.1s)`, `Built …BlockingSquares (5.6s)`, `Built …AffineStability (3.3s)`, `Built …CompleteBlocks (3.4s)`, `Built …BlockAffine (2.8s)`, `Built …BlockAffineStability (5.1s)`, `Built Main (3.4s)`, `Built mathproofs:exe (3.8s)`, `Build completed successfully (18322 jobs).` |
| 48554157081 | restored | `Replayed …AffineCounting`, `Replayed …TournamentCounting`, `Built …BlockingSquares (3.3s)`, `Built …CompleteBlocks (2.4s)`, `Built …AffineStability (2.8s)`, `Built …BlockAffine (2.5s)`, `Built …BlockAffineStability (5.8s)`, `Built Main (4.5s)`, `Built mathproofs:exe (1.7s)`, `Build completed successfully (18464 jobs).` |

The pull-request runs build GitHub's merge of the branch into `master`, so their job counts are higher. As in §13.5,
the first two runs found no `.lake` cache (`Cache not found for input keys: lake-Linux-X64-…`) and compiled the
repository's own modules from source.

### 14.6 Axioms: **standard only**

The audit file is in Appendix G. It is Appendix F with these additions:
* imports of the seven new modules;
* `example : Theorem1 := affine_stability`, and one `example` for each `Theorem4` proposition;
* `#print` of:
  * `Theorem1` and the three `Theorem4` propositions;
  * `outNbrs`, `IsBlockAffineSeed` and `blockAffineMatrix`;
  * the main definitions of the new modules: `IsBlockerSystem`, `blockers`, `IsEasy`, `IsCompleteOn`, `addedIn`,
    `block`, `repBlockers` and `largeBlocks`;
* `#check` of 38 lemmas of the new modules;
* `#print axioms` of `affine_stability`, the three `block_affine` theorems and the same 38 lemmas;
* the seven new modules in the constant sweep.

Result:
* **`#print axioms`.** Each of the 57 theorems whose axioms are printed depends on exactly `propext`,
  `Classical.choice` and `Quot.sound`. They are the 15 theorems of §13.6, `affine_stability`, the three
  `block_affine` theorems and the 38 lemmas.
* **Sweep.** It covers 602 constants in the 17 modules: the 381 of §13.6, plus `AffineCounting` 9,
  `TournamentCounting` 24, `BlockingSquares` 74, `AffineStability` 19, `CompleteBlocks` 40, `BlockAffine` 39 and
  `BlockAffineStability` 16.
  * It finds no axiom, opaque, unsafe or partial declaration, and no dependency on a non-standard axiom.
  * The three constants of kind "other" in `BlockingSquares` are the structure `IsBlockerSystem`, its constructor
    `IsBlockerSystem.mk` and its recursor `IsBlockerSystem.rec`. A separate listing of that module's constants that
    are neither theorems nor definitions printed exactly these three.
* **Statements.** `#print` of `Theorem1` and of the `Theorem4` propositions shows the statements of §12.4,
  unchanged. The `example` lines check that each new theorem has its proposition as its type.
* **Development audit.** The development audit of log 77 printed the same output, line for line.

Complete output (V17, `logs/100-*`):

```
def MathProofs.Erdos86.Barriers.Theorem3_seedSquareFree : Prop :=
∀ (n p : ℕ), SquareFree (layerSeed n p)
def MathProofs.Erdos86.Barriers.Theorem3_half : Prop :=
∀ (n p : ℕ), 2 ≤ n → 2 * (layerSeed n p).card = (cubeEdges n).card
def MathProofs.Erdos86.Barriers.Theorem3_exact : Prop :=
∀ (n p : ℕ),
  IsGreatest {c | ∃ G, layerSeed n p ⊆ G ∧ G ⊆ cubeEdges n ∧ SquareFree G ∧ (G \ layerSeed n p).card = c}
    (∑ k ∈ Finset.range n with k % 2 ≠ p % 2, min (n.choose k) (n.choose (k + 1)))
def MathProofs.Erdos86.Barriers.Theorem3_density : Prop :=
∀ (n p : ℕ),
  0 < n →
    ∀ G ⊆ cubeEdges n,
      SquareFree G →
        density G ≤ 1 / 2 - deletionFraction (layerSeed n p) G + 1 / ↑n + √(2 * deletionFraction (layerSeed n p) G)
def MathProofs.Erdos86.Barriers.WeightBlocks_density : Prop :=
∀ (n b : ℕ) (blk : Fin n → Fin b) (H G : Finset (Fin n × Finset (Fin n))),
  0 < n →
    Function.Surjective blk →
      IsBlockWeightDescription blk H →
        G ⊆ cubeEdges n → SquareFree G → density H ≤ 1 / 2 + ↑b / (2 * ↑n) + √(deletionFraction H G)
def MathProofs.Erdos86.Barriers.WeightBlocks_approximate : Prop :=
∀ (dim b : ℕ → ℕ) (blk : (t : ℕ) → Fin (dim t) → Fin (b t))
  (H G : (t : ℕ) → Finset (Fin (dim t) × Finset (Fin (dim t)))),
  Filter.Tendsto (fun t => ↑(b t) / ↑(dim t)) Filter.atTop (nhds 0) →
    (∀ (t : ℕ),
        Function.Surjective (blk t) ∧
          IsBlockWeightDescription (blk t) (H t) ∧ G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t)) →
      Filter.Tendsto (fun t => ↑(G t \ H t ∪ H t \ G t).card / (↑(dim t) * 2 ^ (dim t - 1))) Filter.atTop (nhds 0) →
        ∀ (ε : ℝ), 0 < ε → ∀ᶠ (t : ℕ) in Filter.atTop, density (G t) ≤ 1 / 2 + ε
def MathProofs.Erdos86.Barriers.WeightBlocks_singleBlockExact : Prop :=
∀ (n : ℕ),
  2 ≤ n →
    IsGreatest {c | ∃ H, IsBlockWeightDescription (fun x => 0) H ∧ SquareFree H ∧ H.card = c} ((n + 1) * 2 ^ (n - 2))
def MathProofs.Erdos86.Barriers.Theorem2 : Prop :=
∀ (n : ℕ),
  2 ≤ n →
    ∀ (a : Fin n → Fin n → ZMod 2),
      IsTransitiveTournament a →
        IsGreatest {c | ∃ b G, affineSeed a b ⊆ G ∧ G ⊆ cubeEdges n ∧ SquareFree G ∧ G.card = c}
          ((n - 1) * 2 ^ (n - 2) + 2 ^ (n + 1) / 3)
def MathProofs.Erdos86.Barriers.Theorem1 : Prop :=
∀ (n : ℕ) (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2),
  0 < n →
    IsTournament a →
      ∀ G ⊆ cubeEdges n,
        SquareFree G →
          density G ≤
            1 / 2 - deletionFraction (affineSeed a b) G + 67 / ↑n + √(32 * deletionFraction (affineSeed a b) G)
def MathProofs.Erdos86.Barriers.Theorem4_noDeletions : Prop :=
∀ (n : ℕ) (S G : Finset (Fin n × Finset (Fin n))),
  0 < n → IsBlockAffineSeed S → S ⊆ G → G ⊆ cubeEdges n → SquareFree G → density G ≤ 1 / 2 + 11 / ↑n
def MathProofs.Erdos86.Barriers.Theorem4_explicit : Prop :=
∀ (n : ℕ) (S G : Finset (Fin n × Finset (Fin n))),
  0 < n →
    IsBlockAffineSeed S →
      G ⊆ cubeEdges n →
        SquareFree G →
          ∀ (K : ℕ),
            1 ≤ K →
              density G ≤
                1 / 2 - deletionFraction S G + (66 * ↑K + 1 / 2) / ↑n + 1 / ↑K + √(deletionFraction S G) +
                  √(32 * ↑K * deletionFraction S G)
def MathProofs.Erdos86.Barriers.Theorem4_rate : Prop :=
∃ C,
  ∀ (n : ℕ) (S G : Finset (Fin n × Finset (Fin n))),
    0 < n →
      IsBlockAffineSeed S →
        G ⊆ cubeEdges n → SquareFree G → density G ≤ 1 / 2 + C * (deletionFraction S G ^ (1 / 3) + ↑n ^ (-(1 / 2)))
def MathProofs.Erdos86.Barriers.IsTransitiveTournament : {n : ℕ} → (Fin n → Fin n → ZMod 2) → Prop :=
fun {n} a => ∃ σ, ∀ (i j : Fin n), a i j = if σ i < σ j then 1 else 0
def MathProofs.Erdos86.Barriers.affineSeed : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) → (Fin n → ZMod 2) → Finset (Fin n × Finset (Fin n)) :=
fun {n} a b => {e ∈ cubeEdges n | b e.1 + linForm (a e.1) e.2 = 1}
def MathProofs.Erdos86.Barriers.linForm : {n : ℕ} → (Fin n → ZMod 2) → Finset (Fin n) → ZMod 2 :=
fun {n} c x => ∑ j ∈ x, c j
def MathProofs.Erdos86.Barriers.cubeEdges : (n : ℕ) → Finset (Fin n × Finset (Fin n)) :=
fun n => {e | e.1 ∉ e.2}
def MathProofs.Erdos86.Barriers.SquareFree : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Prop :=
fun {n} E => ∀ (i j : Fin n) (x : Finset (Fin n)), i ≠ j → i ∉ x → j ∉ x → ¬IsFullSquare E i j x
def MathProofs.Erdos86.Barriers.IsFullSquare : {n : ℕ} →
  Finset (Fin n × Finset (Fin n)) → Fin n → Fin n → Finset (Fin n) → Prop :=
fun {n} E i j x => (i, x) ∈ E ∧ (j, x) ∈ E ∧ (j, insert i x) ∈ E ∧ (i, insert j x) ∈ E
def MathProofs.Erdos86.Barriers.density : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → ℝ :=
fun {n} E => ↑E.card / (↑n * 2 ^ (n - 1))
def MathProofs.Erdos86.Barriers.deletionFraction : {n : ℕ} →
  Finset (Fin n × Finset (Fin n)) → Finset (Fin n × Finset (Fin n)) → ℝ :=
fun {n} S G => ↑(S \ G).card / (↑n * 2 ^ (n - 1))
def MathProofs.Erdos86.Barriers.layerSeed : (n : ℕ) → ℕ → Finset (Fin n × Finset (Fin n)) :=
fun n p => {e ∈ cubeEdges n | e.2.card % 2 = p % 2}
def MathProofs.Erdos86.Barriers.IsBlockWeightDescription : {n b : ℕ} →
  (Fin n → Fin b) → Finset (Fin n × Finset (Fin n)) → Prop :=
fun {n b} blk H =>
  H ⊆ cubeEdges n ∧ ∀ (i : Fin n), ∃ g, ∀ (x : Finset (Fin n)), i ∉ x → ((i, x) ∈ H ↔ g (blockWeights blk x))
def MathProofs.Erdos86.Barriers.blockWeights : {n b : ℕ} → (Fin n → Fin b) → Finset (Fin n) → Fin b → ℕ :=
fun {n b} blk x β => {j ∈ x | blk j = β}.card
@squareFree_iff_cycleGraph_free : ∀ {n : ℕ} {E : Finset (Fin n × Finset (Fin n))},
  E ⊆ cubeEdges n → (SquareFree E ↔ (SimpleGraph.cycleGraph 4).Free (toGraph E))
@cubeGraph_adj_iff : ∀ {n : ℕ} {u v : Finset (Fin n)}, (toGraph (cubeEdges n)).Adj u v ↔ ∃ i, v = flipCoord i u
@TournamentRank.rank_allOnes_add_one_ge : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι],
  Fintype.card ι - 1 ≤ ((Matrix.of fun x x_1 => 1) + 1).rank
@TournamentRank.tournament_add_transpose : ∀ {ι : Type u_1} [inst : DecidableEq ι] (B : ι → ι → ZMod 2),
  (∀ (i : ι), B i i = 0) →
    (∀ (i j : ι), i ≠ j → B i j + B j i = 1) → Matrix.of B + (Matrix.of B).transpose = (Matrix.of fun x x_1 => 1) + 1
@TournamentRank.tournament_rank_ge : ∀ {ι : Type u_1} [inst : Fintype ι] [DecidableEq ι] (B : ι → ι → ZMod 2),
  (∀ (i : ι), B i i = 0) → (∀ (i j : ι), i ≠ j → B i j + B j i = 1) → Fintype.card ι - 1 ≤ 2 * (Matrix.of B).rank
@TournamentRank.induced_tournament_rank_ge : ∀ {n : ℕ} (a : Fin n → Fin n → ZMod 2),
  IsTournament a → ∀ (S : Finset (Fin n)), S.card - 1 ≤ 2 * (Matrix.of fun j k => a ↑j ↑k).rank
def MathProofs.Erdos86.Barriers.IsTournament : {m : ℕ} → (Fin m → Fin m → ZMod 2) → Prop :=
fun {m} a => (∀ (i : Fin m), a i i = 0) ∧ ∀ (i j : Fin m), i ≠ j → a i j + a j i = 1
def MathProofs.Erdos86.Barriers.outNbrs : {n : ℕ} → (Fin n → Fin n → ZMod 2) → Fin n → Finset (Fin n) :=
fun {n} a i => {j | a i j = 1}
def MathProofs.Erdos86.Barriers.IsBlockAffineSeed : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Prop :=
fun {n} S => ∃ B blk T b, Function.Surjective blk ∧ IsTournament T ∧ S = affineSeed (blockAffineMatrix blk T) b
def MathProofs.Erdos86.Barriers.blockAffineMatrix : {n B : ℕ} →
  (Fin n → Fin B) → (Fin B → Fin B → ZMod 2) → Fin n → Fin n → ZMod 2 :=
fun {n B} blk T i j => if i = j then 0 else if blk i = blk j then 1 else T (blk i) (blk j)
structure MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem {n : ℕ} (a : Fin n → Fin n → ZMod 2)
  (C : Fin n → Finset (Fin n)) : Prop
number of parameters: 3
fields:
  MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem.diag : ∀ (k : Fin n), a k k = 0
  MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem.out : ∀ (i j : Fin n), j ∈ C i → a i j = 1
  MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem.back : ∀ (i j : Fin n), j ∈ C i → a j i = 0
  MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem.tour : ∀ (i : Fin n),
      BlockingSquares.InducesTournament a (C i)
constructor:
  MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem.mk {n : ℕ} {a : Fin n → Fin n → ZMod 2}
    {C : Fin n → Finset (Fin n)} (diag : ∀ (k : Fin n), a k k = 0) (out : ∀ (i j : Fin n), j ∈ C i → a i j = 1)
    (back : ∀ (i j : Fin n), j ∈ C i → a j i = 0) (tour : ∀ (i : Fin n), BlockingSquares.InducesTournament a (C i)) :
    BlockingSquares.IsBlockerSystem a C
def MathProofs.Erdos86.Barriers.BlockingSquares.blockers : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → Finset (Fin n)) → Fin n × Finset (Fin n) → Finset (Fin n) :=
fun {n} a b C e => {j ∈ C e.1 | b j + linForm (a j) e.2 = 1}
def MathProofs.Erdos86.Barriers.BlockingSquares.IsEasy : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → Finset (Fin n)) → Fin n × Finset (Fin n) → Prop :=
fun {n} a b C e => 16 * (BlockingSquares.blockers a b C e).card ≤ (C e.1).card
def MathProofs.Erdos86.Barriers.CompleteBlocks.IsCompleteOn : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) → Finset (Fin n) → Prop :=
fun {n} a D => ∀ i ∈ D, ∀ j ∈ D, i ≠ j → a i j = 1
def MathProofs.Erdos86.Barriers.CompleteBlocks.addedIn : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) →
    (Fin n → ZMod 2) → Finset (Fin n) → Finset (Fin n × Finset (Fin n)) → Finset (Fin n × Finset (Fin n)) :=
fun {n} a b D G => {e ∈ G \ affineSeed a b | e.1 ∈ D}
def MathProofs.Erdos86.Barriers.BlockAffine.block : {n B : ℕ} → (Fin n → Fin B) → Fin B → Finset (Fin n) :=
fun {n B} blk β => {i | blk i = β}
def MathProofs.Erdos86.Barriers.BlockAffine.repBlockers : {n B : ℕ} →
  (Fin n → Fin B) → (Fin B → Fin B → ZMod 2) → (Fin B → Fin n) → Fin n → Finset (Fin n) :=
fun {n B} blk T rep i => Finset.image rep (outNbrs T (blk i))
def MathProofs.Erdos86.Barriers.BlockAffine.largeBlocks : {n B : ℕ} → (Fin n → Fin B) → ℕ → Finset (Fin B) :=
fun {n B} blk K => {β | K < (BlockAffine.block blk β).card}
@AffineCounting.card_ker_mul_pow_rank : ∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : Fintype κ] (A : Matrix κ ι (ZMod 2)), {v | A.mulVec v = 0}.card * 2 ^ A.rank = 2 ^ Fintype.card ι
@AffineCounting.card_filter_affine_mul_le : ∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : Fintype κ] [inst_3 : DecidableEq κ] (A : Matrix κ ι (ZMod 2)) (c : κ → ZMod 2) (P : (κ → ZMod 2) → Prop)
  [inst_4 : DecidablePred P],
  {v | P (c + A.mulVec v)}.card * 2 ^ A.rank ≤ (Finset.filter P Finset.univ).card * 2 ^ Fintype.card ι
@AffineCounting.card_lowWeight_mul_le : ∀ {κ : Type u_1} [inst : Fintype κ] [inst_1 : DecidableEq κ] {t : ℕ},
  0 < t →
    {w | t * {j | w j = 1}.card ≤ Fintype.card κ}.card * t ^ Fintype.card κ ≤
      (t + 1) ^ Fintype.card κ * t ^ (Fintype.card κ / t)
@TournamentCounting.card_filter_outNbrs_eq_empty_le_one : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  IsTournament a → {i | outNbrs a i = ∅}.card ≤ 1
@TournamentCounting.sum_pow_mul_pow_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  IsTournament a → ∀ (t : ℕ), ∑ i, t ^ (outNbrs a i).card * (t + 1) ^ (n - 1 - (outNbrs a i).card) ≤ (t + 1) ^ n
@TournamentCounting.sq_sum_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  IsTournament a →
    ∀ (A : Fin n → ℕ) {M : ℕ}, (∀ (i : Fin n), A i ≤ M) → (∑ i, A i) ^ 2 ≤ M * ∑ i, (2 * (outNbrs a i).card + 1) * A i
@BlockingSquares.card_zeroSet_mul_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    ∀ {O : Finset (Fin n)},
      BlockingSquares.InducesTournament a O →
        ∀ (b : Fin n → ZMod 2), {x | ∀ j ∈ O, b j + linForm (a j) x = 0}.card * 2 ^ (O.card / 2) ≤ 2 ^ n
@BlockingSquares.card_lowWeight_rows_mul_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    ∀ {O : Finset (Fin n)},
      BlockingSquares.InducesTournament a O →
        ∀ (b : Fin n → ZMod 2),
          {x | 16 * {j ∈ O | b j + linForm (a j) x = 1}.card ≤ O.card}.card * 16 ^ O.card ≤ 2 * 15 ^ O.card * 2 ^ n
@BlockingSquares.flip_mem_affineSeed : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2} {i j : Fin n}
  {x : Finset (Fin n)}, i ≠ j → a i j = 1 → i ∉ x → (i, x) ∉ affineSeed a b → (i, flipCoord j x) ∈ affineSeed a b
@BlockingSquares.blocked_square_seed : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {C : Fin n → Finset (Fin n)},
  BlockingSquares.IsBlockerSystem a C →
    ∀ {i j : Fin n} {x : Finset (Fin n)},
      i ∉ x →
        (i, x) ∉ affineSeed a b →
          j ∈ BlockingSquares.blockers a b C (i, x) →
            (i, flipCoord j x) ∈ affineSeed a b ∧
              (j, x.erase j) ∈ affineSeed a b ∧ (j, insert i (x.erase j)) ∈ affineSeed a b
@BlockingSquares.blockers_eq_empty_of_subset : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {C : Fin n → Finset (Fin n)},
  BlockingSquares.IsBlockerSystem a C →
    ∀ {G : Finset (Fin n × Finset (Fin n))},
      affineSeed a b ⊆ G →
        G ⊆ cubeEdges n →
          SquareFree G → ∀ {e : Fin n × Finset (Fin n)}, e ∈ G \ affineSeed a b → BlockingSquares.blockers a b C e = ∅
@BlockingSquares.sum_card_blockers_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {C : Fin n → Finset (Fin n)},
  BlockingSquares.IsBlockerSystem a C →
    ∀ {G : Finset (Fin n × Finset (Fin n))},
      G ⊆ cubeEdges n →
        SquareFree G →
          ∑ e ∈ G \ affineSeed a b, (BlockingSquares.blockers a b C e).card ≤ (n - 1) * (affineSeed a b \ G).card
@BlockingSquares.card_easy_dir_mul_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {C : Fin n → Finset (Fin n)},
  BlockingSquares.IsBlockerSystem a C →
    ∀ (b : Fin n → ZMod 2) (i : Fin n),
      {x | i ∉ x ∧ BlockingSquares.IsEasy a b C (i, x)}.card * 16 ^ (C i).card ≤ 15 ^ (C i).card * 2 ^ n
@BlockingSquares.sum_hard_weight_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {C : Fin n → Finset (Fin n)},
  BlockingSquares.IsBlockerSystem a C →
    ∀ {G : Finset (Fin n × Finset (Fin n))},
      G ⊆ cubeEdges n →
        SquareFree G →
          ∑ e ∈ G \ affineSeed a b with ¬BlockingSquares.IsEasy a b C e, (2 * (C e.1).card + 1) ≤
            32 * ((n - 1) * (affineSeed a b \ G).card)
@BlockingSquares.two_mul_card_affineSeed_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    {i | outNbrs a i = ∅}.card ≤ 1 → ∀ (b : Fin n → ZMod 2), 2 * (affineSeed a b).card ≤ (n + 1) * 2 ^ (n - 1)
@AffineStability.isBlockerSystem_outNbrs : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  IsTournament a → BlockingSquares.IsBlockerSystem a (outNbrs a)
@AffineStability.card_easy_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  IsTournament a →
    ∀ (b : Fin n → ZMod 2),
      0 < n → (Finset.filter (BlockingSquares.IsEasy a b (outNbrs a)) (cubeEdges n)).card ≤ 16 * 2 ^ n
@AffineStability.card_hard_sq_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2},
  IsTournament a →
    ∀ {G : Finset (Fin n × Finset (Fin n))},
      G ⊆ cubeEdges n →
        SquareFree G →
          {e ∈ G \ affineSeed a b | ¬BlockingSquares.IsEasy a b (outNbrs a) e}.card ^ 2 ≤
            2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card))
AffineStability.stability_arith : ∀ (N m g s r e h : ℝ),
  0 < N →
    0 < m →
      g + r = s + e + h →
        2 * s ≤ (N + 1) * m →
          e ≤ 32 * m → h ^ 2 ≤ 32 * r * (N * m) → g / (N * m) ≤ 1 / 2 - r / (N * m) + 67 / N + √(32 * (r / (N * m)))
@CompleteBlocks.not_full_at_vertex : ∀ {n : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  SquareFree G →
    ∀ {i j : Fin n},
      i ≠ j →
        ∀ (v : Finset (Fin n)),
          (i, v.erase i) ∈ G →
            (j, v.erase j) ∈ G → (i, flipCoord j (v.erase i)) ∈ G → (j, flipCoord i (v.erase j)) ∈ G → False
@CompleteBlocks.pairCode_injOn : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2} {D : Finset (Fin n)}
  {G : Finset (Fin n × Finset (Fin n))},
  CompleteBlocks.IsCompleteOn a D → Set.InjOn (CompleteBlocks.pairCode G) ↑(CompleteBlocks.pairsAt a b D G)
@CompleteBlocks.sum_card_offDiag_addedAt_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {D : Finset (Fin n)} {G : Finset (Fin n × Finset (Fin n))},
  CompleteBlocks.IsCompleteOn a D →
    SquareFree G →
      ∑ v, (CompleteBlocks.addedAt a b D G v).offDiag.card ≤ {d ∈ affineSeed a b \ G | d.1 ∈ D}.card * (D.card * 2)
@CompleteBlocks.card_addedIn_sq_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2} {D : Finset (Fin n)}
  {G : Finset (Fin n × Finset (Fin n))},
  0 < n →
    CompleteBlocks.IsCompleteOn a D →
      G ⊆ cubeEdges n →
        SquareFree G →
          (CompleteBlocks.addedIn a b D G).card ^ 2 ≤
            2 ^ (n - 1) * (D.card * {d ∈ affineSeed a b \ G | d.1 ∈ D}.card + (CompleteBlocks.addedIn a b D G).card)
@CompleteBlocks.two_mul_card_addedIn_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {D : Finset (Fin n)} {G : Finset (Fin n × Finset (Fin n))},
  CompleteBlocks.IsCompleteOn a D →
    G ⊆ cubeEdges n →
      SquareFree G →
        (∀ d ∈ affineSeed a b \ G, d.1 ∉ D) →
          ∀ {Z : Finset (Finset (Fin n))},
            (∀ e ∈ CompleteBlocks.addedIn a b D G, ∀ (v : Finset (Fin n)), v.erase e.1 = e.2 → v ∈ Z) →
              2 * (CompleteBlocks.addedIn a b D G).card ≤ Z.card
@CompleteBlocks.card_addedIn_mul_le_of_subset : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {D : Finset (Fin n)} {G : Finset (Fin n × Finset (Fin n))} {C : Fin n → Finset (Fin n)},
  0 < n →
    BlockingSquares.IsBlockerSystem a C →
      CompleteBlocks.IsCompleteOn a D →
        affineSeed a b ⊆ G →
          G ⊆ cubeEdges n →
            SquareFree G →
              ∀ {i₀ : Fin n},
                (∀ i ∈ D, C i = C i₀) → (CompleteBlocks.addedIn a b D G).card * 2 ^ ((C i₀).card / 2) ≤ 2 ^ (n - 1)
@BlockAffine.card_zeroRows_le_one : ∀ {n B : ℕ} {blk : Fin n → Fin B} {T : Fin B → Fin B → ZMod 2},
  IsTournament T → {i | outNbrs (blockAffineMatrix blk T) i = ∅}.card ≤ 1
@BlockAffine.isCompleteOn_block : ∀ {n B : ℕ} {blk : Fin n → Fin B} {T : Fin B → Fin B → ZMod 2} (β : Fin B),
  CompleteBlocks.IsCompleteOn (blockAffineMatrix blk T) (BlockAffine.block blk β)
@BlockAffine.isBlockerSystem_repBlockers : ∀ {n B : ℕ} {blk : Fin n → Fin B} {T : Fin B → Fin B → ZMod 2}
  {rep : Fin B → Fin n},
  IsTournament T →
    (∀ (β : Fin B), blk (rep β) = β) →
      BlockingSquares.IsBlockerSystem (blockAffineMatrix blk T) (BlockAffine.repBlockers blk T rep)
@BlockAffine.card_repBlockers : ∀ {n B : ℕ} {blk : Fin n → Fin B} {T : Fin B → Fin B → ZMod 2} {rep : Fin B → Fin n},
  (∀ (β : Fin B), blk (rep β) = β) →
    ∀ (i : Fin n), (BlockAffine.repBlockers blk T rep i).card = (outNbrs T (blk i)).card
BlockAffine.pow_four_le : ∀ (d : ℕ), 4 ^ d ≤ 2 * 3 ^ d * 2 ^ (d / 2)
@BlockAffine.card_added_le_of_subset : ∀ {n B : ℕ} {blk : Fin n → Fin B} {T : Fin B → Fin B → ZMod 2},
  0 < n →
    Function.Surjective blk →
      IsTournament T →
        ∀ {b : Fin n → ZMod 2} {G : Finset (Fin n × Finset (Fin n))},
          affineSeed (blockAffineMatrix blk T) b ⊆ G →
            G ⊆ cubeEdges n → SquareFree G → (G \ affineSeed (blockAffineMatrix blk T) b).card ≤ 4 * 2 ^ n
@BlockAffine.card_largeBlocks_mul_le : ∀ {n B : ℕ} {blk : Fin n → Fin B} (K : ℕ),
  (BlockAffine.largeBlocks blk K).card * K ≤ n
@BlockAffine.exists_card_large_le : ∀ {n B : ℕ} {blk : Fin n → Fin B} {a : Fin n → Fin n → ZMod 2},
  0 < n →
    (∀ (β : Fin B), CompleteBlocks.IsCompleteOn a (BlockAffine.block blk β)) →
      ∀ (K : ℕ) {b : Fin n → ZMod 2} {G : Finset (Fin n × Finset (Fin n))},
        G ⊆ cubeEdges n →
          SquareFree G →
            ∃ U,
              {e ∈ G \ affineSeed a b | blk e.1 ∈ BlockAffine.largeBlocks blk K}.card ≤
                  (BlockAffine.largeBlocks blk K).card * 2 ^ (n - 1) + U ∧
                U ^ 2 ≤ n * (2 ^ (n - 1) * (affineSeed a b \ G).card)
@BlockAffine.card_smallEasy_le : ∀ {n B : ℕ} {blk : Fin n → Fin B} {T : Fin B → Fin B → ZMod 2}
  {a : Fin n → Fin n → ZMod 2} {C : Fin n → Finset (Fin n)},
  0 < n →
    IsTournament T →
      BlockingSquares.IsBlockerSystem a C →
        (∀ (i : Fin n), (C i).card = (outNbrs T (blk i)).card) →
          ∀ (K : ℕ) (b : Fin n → ZMod 2),
            {e ∈ cubeEdges n | blk e.1 ∉ BlockAffine.largeBlocks blk K ∧ BlockingSquares.IsEasy a b C e}.card ≤
              16 * K * 2 ^ n
@BlockAffine.card_smallHard_sq_le : ∀ {n B : ℕ} {blk : Fin n → Fin B} {T : Fin B → Fin B → ZMod 2}
  {a : Fin n → Fin n → ZMod 2} {C : Fin n → Finset (Fin n)},
  IsTournament T →
    BlockingSquares.IsBlockerSystem a C →
      (∀ (i : Fin n), (C i).card = (outNbrs T (blk i)).card) →
        ∀ (K : ℕ) {b : Fin n → ZMod 2} {G : Finset (Fin n × Finset (Fin n))},
          G ⊆ cubeEdges n →
            SquareFree G →
              {e ∈ G \ affineSeed a b |
                      blk e.1 ∉ BlockAffine.largeBlocks blk K ∧ ¬BlockingSquares.IsEasy a b C e}.card ^
                  2 ≤
                K * 2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card))
BlockAffineStability.explicit_arith : ∀ (N m K g s r al l U e h : ℝ),
  0 < N →
    0 < m →
      1 ≤ K →
        g + r = s + al + e + h →
          2 * s ≤ (N + 1) * m →
            al ≤ l * m + U →
              l * K ≤ N →
                U ^ 2 ≤ N * (m * r) →
                  e ≤ 32 * K * m →
                    h ^ 2 ≤ K * m * (32 * (N * r)) →
                      g / (N * m) ≤
                        1 / 2 - r / (N * m) + (66 * K + 1 / 2) / N + 1 / K + √(r / (N * m)) + √(32 * K * (r / (N * m)))
BlockAffineStability.rate_arith : ∀ (n K p q δ ρ : ℝ),
  0 < n →
    1 ≤ K →
      0 ≤ p →
        p ≤ 1 →
          p ^ 3 = δ →
            0 < q →
              q ≤ 1 →
                q ^ 2 * n = 1 →
                  K * max p q ≤ 1 →
                    1 < (K + 1) * max p q →
                      ρ ≤ 1 / 2 - δ + (66 * K + 1 / 2) / n + 1 / K + √δ + √(32 * K * δ) → ρ ≤ 1 / 2 + 70 * (p + q)
@BlockAffineStability.deletionFraction_le_one : ∀ {n : ℕ},
  0 < n → ∀ {S G : Finset (Fin n × Finset (Fin n))}, S ⊆ cubeEdges n → deletionFraction S G ≤ 1
'MathProofs.Erdos86.Barriers.layerSeed_squareFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.layerSeed_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_approximate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.weightBlocks_singleBlockExact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.squareFree_iff_cycleGraph_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.cubeGraph_adj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.transitive_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.rank_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.rank_allOnes_add_one_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.tournament_add_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.tournament_rank_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentRank.induced_tournament_rank_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.affine_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.AffineCounting.card_ker_mul_pow_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.AffineCounting.card_filter_affine_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.AffineCounting.card_lowWeight_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentCounting.card_filter_outNbrs_eq_empty_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentCounting.sum_pow_mul_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.TournamentCounting.sq_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.card_zeroSet_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.card_lowWeight_rows_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.flip_mem_affineSeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.blocked_square_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.blockers_eq_empty_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.sum_card_blockers_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.card_easy_dir_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.sum_hard_weight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockingSquares.two_mul_card_affineSeed_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.AffineStability.isBlockerSystem_outNbrs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.AffineStability.card_easy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.AffineStability.card_hard_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.AffineStability.stability_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.CompleteBlocks.not_full_at_vertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.CompleteBlocks.pairCode_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.CompleteBlocks.sum_card_offDiag_addedAt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.CompleteBlocks.card_addedIn_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.CompleteBlocks.two_mul_card_addedIn_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.CompleteBlocks.card_addedIn_mul_le_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.card_zeroRows_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.isCompleteOn_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.isBlockerSystem_repBlockers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.card_repBlockers' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.pow_four_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.card_added_le_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.card_largeBlocks_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.exists_card_large_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.card_smallEasy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffine.card_smallHard_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffineStability.explicit_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffineStability.rate_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.BlockAffineStability.deletionFraction_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.block_affine_noDeletions' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.block_affine_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.block_affine_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.Erdos86.Barriers.Cube: 30 constants (theorems 25, defs 5, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.Seeds: 19 constants (theorems 1, defs 18, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.Statements: 34 constants (theorems 10, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.WeightBlocksExact: 26 constants (theorems 24, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.LayerSeed: 31 constants (theorems 29, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.LayerDensity: 39 constants (theorems 36, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.WeightBlocksDensity: 49 constants (theorems 45, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.C4Free: 20 constants (theorems 18, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.TransitiveExact: 126 constants (theorems 122, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.TournamentRank: 7 constants (theorems 7, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.AffineCounting: 9 constants (theorems 9, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.TournamentCounting: 24 constants (theorems 22, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.BlockingSquares: 74 constants (theorems 57, defs 14, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.AffineStability: 19 constants (theorems 19, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.CompleteBlocks: 40 constants (theorems 35, defs 5, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.BlockAffine: 39 constants (theorems 36, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.BlockAffineStability: 16 constants (theorems 16, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
total constants swept: 602
```

### 14.7 Paper revision

`preprints/erdos86-q8-nonodd-682/paper.tex` was revised again in place: 941 → 1,099 lines (209 insertions, 51
deletions), 16 → 19 pages.

* **Front matter.** The title, and the PDF title metadata, now end "… a non-odd-square 682-edge subgraph of Q8 and
  five construction barriers". The date line is unchanged.
* **Abstract, introduction, "Provenance and scope".**
  * They now name five barriers, and state the bounds of Theorem 1 and of Theorem 4.
  * The abstract no longer mentions the rank lemma: it is now a step of a proved theorem.
  * The provenance paragraph cites Theorems 1–4 of PROOF.md. Its list of other material now reads "arbitrary
    square-free affine seeds, quadratic and Fourier-spectral edge rules".
* **Section 7, now "Five construction barriers in every dimension".**
  * Definition 7.1(d) defines the block-affine matrix `a(β, T)` and block-affine seeds. A remark covers the
    singleton-block and one-block cases.
  * New Theorem 7.4 is PROOF.md Theorem 1, and new Theorem 7.5(a)–(c) is PROOF.md Theorem 4. 7.5(c) says that the
    Lean proof takes `C = 70`, and a remark notes that this constant is universal.
  * Renumbering: the WEIGHT-BLOCKS.md theorem is now Theorem 7.6, the rank step Lemma 7.7 and the bridge
    Proposition 7.8. The remark after Lemma 7.7 says how Theorems 7.4 and 7.5 use it.
  * Proofs: the second exception to "the Lean proofs follow the notes" covers Theorems 7.4 and 7.5. Their Lean
    proofs use the Kraft-type inequality and the quadratic mass bound. New sketches of both follow the Lean route
    of §14.3.
  * The module paragraph of §7.4 now counts seventeen modules and names the five counting modules. It explains the
    real casts and `Real.rpow` that appear in the new statements.
  * New listings:
    * the definitions `blockAffineMatrix` and `IsBlockAffineSeed`;
    * the propositions `Theorem1`, `Theorem4_noDeletions`, `Theorem4_explicit` and `Theorem4_rate`;
    * the four theorem lines `affine_stability : Theorem1` and `block_affine_* : Theorem4_*`.
  * Verification (§7.5): a new "Third revision" paragraph gives this lane's commits, the unchanged statements, the
    builds, the axioms (57 theorems, 602 constants), the scans and the kernel replays. Table 2 has four new rows.
  * Trust base: real powers are added to the trusted Mathlib definitions.
  * Section 7.6: `Theorem1` and the `Theorem4` propositions leave the unproved list. It now names `Theorem5`,
    `Theorem6`, `Theorem6_particular`, the five `Theorem7` propositions and the four `Spectral` propositions. The
    paragraph on missing tools now names the out-clique union bound, and pairwise independence with a variance
    bound.
* **Section 8 (Scope).** It now names the five barrier theorems (7.2–7.6), Lemma 7.7 and Proposition 7.8. Its
  description of the barriers adds the affine seeds of tournaments and block-affine seeds. The sentence saying that
  Theorem 1 is not claimed was removed.
* **No overclaim.**
  * The paper claims exactly the Section 3 certificate, Theorems 7.2–7.6, Lemma 7.7 and Proposition 7.8.
  * Table 2 ties each result of Section 7 to a named Lean theorem.
  * Section 7.6 lists all 12 unproved propositions by name.
* **Listings check** (`logs/81-*`). The checker is `listing_check3.py`, unchanged since §13.7 (SHA-256
  `cddcd2f16f5549be08087bbdc165141a5fbab6790cb41a139d30c65688cd3973`). On the final worktree it reports
  `blocks=7 declarations=66 verbatim=66 leftover TeX macros=[]` and exits 0.
* **Negative control** (`logs/82-*`). A scratch copy of the final `paper.tex` had exactly one edit: `11 / n` became
  `10 / n` in the listing of `Theorem4_noDeletions`. On that copy the checker printed
  `MISS def Theorem4_noDeletions …` and `blocks=7 declarations=66 verbatim=65 leftover TeX macros=[]`, and exited 1.
* **Build.** The setup is as in §13.7:
  * Tectonic 0.17.0, offline (`--only-cached --untrusted`), in a scratch directory;
  * `SOURCE_DATE_EPOCH=1796860800`;
  * `cmp` confirmed that the scratch `paper.tex` equals the worktree copy, and only `paper.pdf` was copied back.
* **Earlier builds of this revision.**
  * The first build (13:22:21Z) exited 0 but reported two overfull `\hbox`es in the new "Third revision" paragraph,
    caused by long `\texttt` names:

    ```
    warning: paper.tex:953: Overfull \hbox (61.42647pt too wide) in paragraph at lines 946--953
    warning: paper.tex:953: Overfull \hbox (12.62169pt too wide) in paragraph at lines 946--953
    ```

    That paragraph is now set ragged-right. The final run of `logs/79-*` overwrote this build's log; the lines above
    are quoted from the session transcript.
  * The second build had no warning, but its rendered pages showed two layout defects in §7.4:
    * the last line of the `IsBlockAffineSeed` listing wrapped in the middle of an expression;
    * `67 / n` was broken across two lines of text.

    The listing line is now split explicitly, and the spaces in `67 / n` and `1 / K` are non-breaking.
  * The final build has no warning.
* **Visual check.** All 19 pages of the final build were rendered with `pdftoppm -r 70` and inspected one at a time:
  * the title and abstract;
  * Sections 1–6, unchanged apart from the introduction and provenance paragraphs;
  * all of Section 7: definitions, theorem layout, proofs, the Lean listings with their symbols, and Table 2;
  * Sections 7.6 and 8, the references and the mask table.

  No layout problem, clipped text or missing glyph was seen in the final build.

Recorded output (`logs/79-*`, `logs/80-*`):

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex   (scratch dir texbuild3; Tectonic 0.17.0)
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.out" changed ...
note: Running xdvipdfmx ...
note: Writing `paper.pdf` (163.7841796875 KiB)
note: Writing `paper.log` (15.7353515625 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
exit=0
$ cmp texbuild3/paper.tex preprints/erdos86-q8-nonodd-682/paper.tex
exit=0 (identical; only paper.pdf copied back)
$ grep -c -i -E "overfull|underfull|missing character|undefined|Token not allowed|LaTeX Warning|Font Warning" paper.log
0
Output written on paper.xdv (19 pages, 116008 bytes).
$ sha256sum paper.tex paper.pdf
be8f2be12ab9ead07f294b7f9c1a13d3f1ed6aa8f50a1cc2d6d202454e431d82  paper.tex
0adc74e835f3dddc3d0fbdb3cc462bff6796a71b8ba50f46a2640246a4c46278  paper.pdf
$ wc -l paper.tex
1099
$ stat -c %s paper.pdf
167715
$ pdfinfo paper.pdf (selected)
Title:           Kernel-checked results on C4-free subgraphs of hypercubes: a non-odd-square 682-edge subgraph of Q8 and five construction barriers
Author:          Derek Blair
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 16:00:00 2026 PST
Pages:           19
Page size:       612 x 792 pts (letter)
PDF version:     1.5
$ pdffonts paper.pdf | awk 'NR>2 && $(NF-4)!="yes"' | wc -l   (entries not embedded)
0
$ pdffonts paper.pdf | awk 'NR>2' | wc -l   (entries)
24
$ pdffonts paper.pdf | awk 'NR>2 {print $1}' | sed 's/^[A-Z]*+//' | sort -u | wc -l   (distinct fonts)
21
$ pdftotext paper.pdf - | grep -c $'\uFFFD'
0
$ pdftotext paper.pdf - | wc -w
11197
```

* **Fonts** (`logs/101-*`). `pdffonts` lists 24 entries for 21 distinct fonts, all embedded and all subset. The
  fonts are Latin Modern Roman, Mono, Math Italic, Math Symbols and Math Extension in several sizes, plus `MSBM10`.
* **Size.** The file is 167,715 bytes, up from 151,404. `pdftotext paper.pdf - | wc -w` gives 11,197.

### 14.8 Remaining gap (exact; supersedes §13.8)

None of the following has a Lean proof. Each is stated in `Statements.lean` (§12.4), which is unchanged, and can
be proved against that statement.

| Claim(s) | Lean `Prop`(s) | What a proof needs, per the notes |
|---|---|---|
| the unnumbered theorem | `Theorem5` | at a vertex, the added nonconstant directions form a tournament (PROOF.md:286–295: complementary predicates when `a_ij = a_ji = 0`, a square when `a_ij = a_ji = 1`); a largest pairwise-asymmetric set `J_i` of asymmetric out-neighbours, with rank at least `(s_i − 1)/2` on it; the out-clique union bound `min(1, n 2^(−(k−3)/4))` on the added degree; the tail sum split at `⌈4 log₂ n + 3⌉`; at most one identically-one direction; at most `k_0 m` edges added in empty directions |
| Theorem 6 (2 claims) | `Theorem6`, `Theorem6_particular` | pairwise independence over `F₂` and Chebyshev's inequality (`Var(Y_i) ≤ d_i/4`, so `Pr[Y_i ≤ d_i/4] ≤ 4/d_i`); the split of directions at `d_i ≥ K`; the count `R(n − 1) ≥ 2L²/N − (2K + 1)L` for the low directions; the choice `K = ⌈√(n + δn²)⌉` |
| Theorem 7 (5 claims) | `Theorem7_linearForms`, `Theorem7_quadratic`, `Theorem7_constantGrowth`, `Theorem7_quadraticRate`, `Theorem7_approximate` | finite multicolor Ramsey; the quadratic bias lemma; supersaturation; the quantitative constants |
| SPECTRAL.md (4 claims) | `Spectral_main`, `Spectral_bounded`, `Spectral_linear`, `Spectral_cosets` | the Green–Sanders quantitative idempotent theorem, which is not in the pinned Mathlib (§12.9). The brief put it out of scope for this tranche |
| §1.2, 33 finite Q8 paragraphs | none | a Lean statement of each finite claim, plus a kernel-checkable certificate for each exclusion it asserts |

`Theorem1` and the three `Theorem4` propositions are no longer part of the gap; the brief's items 1 and 2 are done.
Some of the new ingredients may shorten the remaining affine proofs (`Theorem5`, `Theorem6`). They include:
* the rank step;
* the fibre and small-weight counts;
* the zero-set bound for tournament rows;
* the blocker-system charging of `BlockingSquares`.

Reusing them was not attempted. In particular, it was not checked whether the blocker sets of Theorems 5 and 6
satisfy `IsBlockerSystem`. This tranche did not start Theorems 5–7, SPECTRAL.md or the 33 Q8 paragraphs.

### 14.9 Placement and process

* **Placement.** As in §12.10 and §13.9:
  * all seven modules are in `lean/MathProofs/Erdos86/Barriers/` and are wired into `lean/Main.lean` like the
    others;
  * the preprint was revised in place under `preprints/erdos86-q8-nonodd-682/`;
  * no new top-level structure was created.

  The audit file and the documentation check are not in the repository. They are reproduced in Appendices G and H.
  The listing checker is `listing_check3.py` of §13.7.
* **Catalogue.** Unchanged, as in §12.10.
* **Structure.** Before Theorem 4 was started, the counting shared with Theorem 1 was factored into
  `BlockingSquares` (commit `0f3384017`), so that Theorem 4 reuses it instead of copying it. Two follow-ups were
  noted and not done:
  * `layerSeed_density` (`LayerDensity`) could be rebased on `CompleteBlocks`. It was left byte-identical, so that
    the proved tranche-1 modules stay unchanged.
  * `TournamentCounting` names one lemma `not_mem_outNbrs_self`, in the older Mathlib style. The later modules
    use `notMem_…` names (`notMem_largeBlocks`).
* **Process.**
  * Only the repo-pinned toolchain was used, with no floating pin and no install.
  * No `sorry`, `admit` or `native_decide`, no new `axiom`, and no options.
  * Builds ran one at a time. `leanchecker` was always given an explicit module and a capped cgroup.
  * V1 deleted only this lane's build products, in the worktree's own `lean/.lake/build`.
  * Every push was fast-forward only, after the `git ls-remote` check.
  * No merge, no un-draft and no PR comment.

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

## Appendix D: `AxiomAuditBarriers.lean` (formalize lane, not committed as a separate file; §12.7)

Run from `lean/` as `lake env lean <scratch>/audit/AxiomAuditBarriers.lean`, after the fresh builds of §12.6. Its
complete output is quoted in §12.7.

```lean
import MathProofs.Erdos86.Barriers.Statements
import MathProofs.Erdos86.Barriers.WeightBlocksExact
import MathProofs.Erdos86.Barriers.LayerSeed
import MathProofs.Erdos86.Barriers.LayerDensity
import MathProofs.Erdos86.Barriers.WeightBlocksDensity
import MathProofs.Erdos86.Barriers.C4Free

open Lean Elab Command
open MathProofs.Erdos86.Barriers

-- The proved theorems inhabit the statement propositions verbatim.
example : Theorem3_seedSquareFree := layerSeed_squareFree
example : Theorem3_half := layerSeed_half
example : Theorem3_exact := layerSeed_exact
example : Theorem3_density := layerSeed_density
example : WeightBlocks_density := weightBlocks_density
example : WeightBlocks_approximate := weightBlocks_approximate
example : WeightBlocks_singleBlockExact := weightBlocks_singleBlockExact

#print Theorem3_seedSquareFree
#print Theorem3_half
#print Theorem3_exact
#print Theorem3_density
#print WeightBlocks_density
#print WeightBlocks_approximate
#print WeightBlocks_singleBlockExact
#print SquareFree
#print IsFullSquare
#print density
#print deletionFraction
#print layerSeed
#print IsBlockWeightDescription
#print blockWeights
#check @squareFree_iff_cycleGraph_free
#check @cubeGraph_adj_iff

#print axioms layerSeed_squareFree
#print axioms layerSeed_half
#print axioms layerSeed_exact
#print axioms layerSeed_density
#print axioms weightBlocks_density
#print axioms weightBlocks_approximate
#print axioms weightBlocks_singleBlockExact
#print axioms squareFree_iff_cycleGraph_free
#print axioms cubeGraph_adj_iff

run_cmd do
  let env ← getEnv
  let mods : List Name := [`MathProofs.Erdos86.Barriers.Cube, `MathProofs.Erdos86.Barriers.Seeds,
    `MathProofs.Erdos86.Barriers.Statements, `MathProofs.Erdos86.Barriers.WeightBlocksExact,
    `MathProofs.Erdos86.Barriers.LayerSeed, `MathProofs.Erdos86.Barriers.LayerDensity,
    `MathProofs.Erdos86.Barriers.WeightBlocksDensity, `MathProofs.Erdos86.Barriers.C4Free]
  let mut total : Nat := 0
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
    for c in consts do
      let some ci := env.find? c | continue
      match ci with
      | .thmInfo _ => nThm := nThm + 1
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
    total := total + consts.size
    logInfo m!"{modName}: {consts.size} constants (theorems {nThm}, defs {nDef}, axioms {nAx}, opaques {nOpq}, other {nOther}; unsafe {nUnsafe}, partial {nPartial}); axiom union = {union.toList}; non-standard = {bad.size} {bad.toList}"
  logInfo m!"total constants swept: {total}"
```

## Appendix E: `listing_check2.py` (formalize lane, not committed as a separate file; §12.8)

It extends the verify lane's `listing_check.py` (§7.2, Appendix B.3) to the barrier modules. Its argument is a directory holding
`lean/` and `preprints/erdos86-q8-nonodd-682/paper.tex`. It exits 0 only if every declaration in every `leancode`
listing occurs verbatim in the Lean sources and no TeX macro is left after the symbol substitutions.

```python
#!/usr/bin/env python3
"""Check that every def/theorem shown in the paper's leancode listings is verbatim Lean source
(modulo whitespace and the documented typesetting of Unicode symbols). Covers the Q8 certificate
modules and the Erdos86 barrier modules."""
import re, sys, glob
root = sys.argv[1]
files = [f"{root}/lean/MathProofs/Erdos86/NonOdd682.lean", f"{root}/lean/MathProofs/Erdos86/NonOddVariants.lean"]
files += sorted(glob.glob(f"{root}/lean/MathProofs/Erdos86/Barriers/*.lean"))
src = "\n".join(open(f).read() for f in files)
tex = open(f"{root}/preprints/erdos86-q8-nonodd-682/paper.tex").read()
norm = lambda t: re.sub(r"\s+", " ", t).strip()
nsrc = norm(src)
SUBS = [(r"\AND{}", "∧"), (r"\LE{}", "≤"), (r"\TO{}", "→"), (r"\caret{}", "^"),
        (r"\NN{}", "ℕ"), (r"\RR{}", "ℝ"), (r"\FAF{}", "∀ᶠ"), (r"\FA{}", "∀"), (r"\EX{}", "∃"),
        (r"\NIN{}", "∉"), (r"\IN{}", "∈"), (r"\SUB{}", "⊆"), (r"\NE{}", "≠"), (r"\NOT{}", "¬"),
        (r"\IFF{}", "↔"), (r"\TIMES{}", "×"), (r"\CUP{}", "∪"), (r"\SUM{}", "∑"), (r"\EPS{}", "ε"),
        (r"\BETA{}", "β"), (r"\BS{}", "\\"),
        (r"\iind", " "), (r"\ind", " "), (r"\vspace{3pt}", " "), (r"\_", "_"), (r"\{", "{"), (r"\}", "}"),
        (r"\%", "%"), (r"\#", "#"), (r"\&", "&")]
def detex(t):
    for a, b in SUBS:
        t = t.replace(a, b)
    return t
blocks = re.findall(r"\\begin\{leancode\}(.*?)\\end\{leancode\}", tex, re.S)
leftover = set()
total = ok = 0
for b in blocks:
    t = detex(b)
    leftover |= set(re.findall(r"\\[A-Za-z]+", t))
    for d in re.split(r"(?<!noncomputable )(?=\b(?:noncomputable def|def|theorem) )", t):
        d = norm(d)
        if not d:
            continue
        total += 1
        hit = d in nsrc
        ok += hit
        print(("OK   " if hit else "MISS ") + d[:120])
print(f"blocks={len(blocks)} declarations={total} verbatim={ok} leftover TeX macros={sorted(leftover)}")
sys.exit(0 if ok == total and not leftover else 1)
```

## Appendix F: `AxiomAuditBarriers2.lean` (formalize2 lane, not committed as a separate file; §13.6)

Run from `lean/` as `lake env lean <scratch>/audit/AxiomAuditBarriers2.lean`, under
`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, after the builds of §13.4. Its SHA-256 is
`be743c829240c8e7299753bf774e425d722c249d42dc6a1a183b6418ddd61818`. Its complete output is quoted in §13.6.

```lean
import MathProofs.Erdos86.Barriers.Statements
import MathProofs.Erdos86.Barriers.WeightBlocksExact
import MathProofs.Erdos86.Barriers.LayerSeed
import MathProofs.Erdos86.Barriers.LayerDensity
import MathProofs.Erdos86.Barriers.WeightBlocksDensity
import MathProofs.Erdos86.Barriers.C4Free
import MathProofs.Erdos86.Barriers.TransitiveExact
import MathProofs.Erdos86.Barriers.TournamentRank

open Lean Elab Command
open MathProofs.Erdos86.Barriers

-- The proved theorems inhabit the statement propositions verbatim.
example : Theorem3_seedSquareFree := layerSeed_squareFree
example : Theorem3_half := layerSeed_half
example : Theorem3_exact := layerSeed_exact
example : Theorem3_density := layerSeed_density
example : WeightBlocks_density := weightBlocks_density
example : WeightBlocks_approximate := weightBlocks_approximate
example : WeightBlocks_singleBlockExact := weightBlocks_singleBlockExact
example : Theorem2 := transitive_exact

#print Theorem3_seedSquareFree
#print Theorem3_half
#print Theorem3_exact
#print Theorem3_density
#print WeightBlocks_density
#print WeightBlocks_approximate
#print WeightBlocks_singleBlockExact
#print Theorem2
#print IsTransitiveTournament
#print affineSeed
#print linForm
#print cubeEdges
#print SquareFree
#print IsFullSquare
#print density
#print deletionFraction
#print layerSeed
#print IsBlockWeightDescription
#print blockWeights
#check @squareFree_iff_cycleGraph_free
#check @cubeGraph_adj_iff
#check @TournamentRank.rank_allOnes_add_one_ge
#check @TournamentRank.tournament_add_transpose
#check @TournamentRank.tournament_rank_ge
#check @TournamentRank.induced_tournament_rank_ge
#print IsTournament

#print axioms layerSeed_squareFree
#print axioms layerSeed_half
#print axioms layerSeed_exact
#print axioms layerSeed_density
#print axioms weightBlocks_density
#print axioms weightBlocks_approximate
#print axioms weightBlocks_singleBlockExact
#print axioms squareFree_iff_cycleGraph_free
#print axioms cubeGraph_adj_iff
#print axioms transitive_exact
#print axioms TournamentRank.rank_add_le
#print axioms TournamentRank.rank_allOnes_add_one_ge
#print axioms TournamentRank.tournament_add_transpose
#print axioms TournamentRank.tournament_rank_ge
#print axioms TournamentRank.induced_tournament_rank_ge

run_cmd do
  let env ← getEnv
  let mods : List Name := [`MathProofs.Erdos86.Barriers.Cube, `MathProofs.Erdos86.Barriers.Seeds,
    `MathProofs.Erdos86.Barriers.Statements, `MathProofs.Erdos86.Barriers.WeightBlocksExact,
    `MathProofs.Erdos86.Barriers.LayerSeed, `MathProofs.Erdos86.Barriers.LayerDensity,
    `MathProofs.Erdos86.Barriers.WeightBlocksDensity, `MathProofs.Erdos86.Barriers.C4Free,
    `MathProofs.Erdos86.Barriers.TransitiveExact, `MathProofs.Erdos86.Barriers.TournamentRank]
  let mut total : Nat := 0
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
    for c in consts do
      let some ci := env.find? c | continue
      match ci with
      | .thmInfo _ => nThm := nThm + 1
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
    total := total + consts.size
    logInfo m!"{modName}: {consts.size} constants (theorems {nThm}, defs {nDef}, axioms {nAx}, opaques {nOpq}, other {nOther}; unsafe {nUnsafe}, partial {nPartial}); axiom union = {union.toList}; non-standard = {bad.size} {bad.toList}"
  logInfo m!"total constants swept: {total}"
```

## Appendix G: `AxiomAuditBarriers4.lean` (formalize3 lane, not committed as a separate file; §14.6)

Run from `lean/` as `lake env lean <scratch>/audit/AxiomAuditBarriers4.lean`, under
`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, after the builds of §14.4. Its SHA-256 is
`0f044f3f90f0954f7cb1133b06dcc4fdd2a5faa7d6e550dcfa04209c0d696eaf`. Its complete output is quoted in §14.6.

```lean
import MathProofs.Erdos86.Barriers.Statements
import MathProofs.Erdos86.Barriers.WeightBlocksExact
import MathProofs.Erdos86.Barriers.LayerSeed
import MathProofs.Erdos86.Barriers.LayerDensity
import MathProofs.Erdos86.Barriers.WeightBlocksDensity
import MathProofs.Erdos86.Barriers.C4Free
import MathProofs.Erdos86.Barriers.TransitiveExact
import MathProofs.Erdos86.Barriers.TournamentRank
import MathProofs.Erdos86.Barriers.AffineCounting
import MathProofs.Erdos86.Barriers.TournamentCounting
import MathProofs.Erdos86.Barriers.BlockingSquares
import MathProofs.Erdos86.Barriers.AffineStability
import MathProofs.Erdos86.Barriers.CompleteBlocks
import MathProofs.Erdos86.Barriers.BlockAffine
import MathProofs.Erdos86.Barriers.BlockAffineStability

open Lean Elab Command
open MathProofs.Erdos86.Barriers

-- The proved theorems inhabit the statement propositions verbatim.
example : Theorem3_seedSquareFree := layerSeed_squareFree
example : Theorem3_half := layerSeed_half
example : Theorem3_exact := layerSeed_exact
example : Theorem3_density := layerSeed_density
example : WeightBlocks_density := weightBlocks_density
example : WeightBlocks_approximate := weightBlocks_approximate
example : WeightBlocks_singleBlockExact := weightBlocks_singleBlockExact
example : Theorem2 := transitive_exact
example : Theorem1 := affine_stability
example : Theorem4_noDeletions := block_affine_noDeletions
example : Theorem4_explicit := block_affine_explicit
example : Theorem4_rate := block_affine_rate

#print Theorem3_seedSquareFree
#print Theorem3_half
#print Theorem3_exact
#print Theorem3_density
#print WeightBlocks_density
#print WeightBlocks_approximate
#print WeightBlocks_singleBlockExact
#print Theorem2
#print Theorem1
#print Theorem4_noDeletions
#print Theorem4_explicit
#print Theorem4_rate
#print IsTransitiveTournament
#print affineSeed
#print linForm
#print cubeEdges
#print SquareFree
#print IsFullSquare
#print density
#print deletionFraction
#print layerSeed
#print IsBlockWeightDescription
#print blockWeights
#check @squareFree_iff_cycleGraph_free
#check @cubeGraph_adj_iff
#check @TournamentRank.rank_allOnes_add_one_ge
#check @TournamentRank.tournament_add_transpose
#check @TournamentRank.tournament_rank_ge
#check @TournamentRank.induced_tournament_rank_ge
#print IsTournament
#print outNbrs
#print IsBlockAffineSeed
#print blockAffineMatrix
#print BlockingSquares.IsBlockerSystem
#print BlockingSquares.blockers
#print BlockingSquares.IsEasy
#print CompleteBlocks.IsCompleteOn
#print CompleteBlocks.addedIn
#print BlockAffine.block
#print BlockAffine.repBlockers
#print BlockAffine.largeBlocks
#check @AffineCounting.card_ker_mul_pow_rank
#check @AffineCounting.card_filter_affine_mul_le
#check @AffineCounting.card_lowWeight_mul_le
#check @TournamentCounting.card_filter_outNbrs_eq_empty_le_one
#check @TournamentCounting.sum_pow_mul_pow_le
#check @TournamentCounting.sq_sum_le
#check @BlockingSquares.card_zeroSet_mul_le
#check @BlockingSquares.card_lowWeight_rows_mul_le
#check @BlockingSquares.flip_mem_affineSeed
#check @BlockingSquares.blocked_square_seed
#check @BlockingSquares.blockers_eq_empty_of_subset
#check @BlockingSquares.sum_card_blockers_le
#check @BlockingSquares.card_easy_dir_mul_le
#check @BlockingSquares.sum_hard_weight_le
#check @BlockingSquares.two_mul_card_affineSeed_le
#check @AffineStability.isBlockerSystem_outNbrs
#check @AffineStability.card_easy_le
#check @AffineStability.card_hard_sq_le
#check @AffineStability.stability_arith
#check @CompleteBlocks.not_full_at_vertex
#check @CompleteBlocks.pairCode_injOn
#check @CompleteBlocks.sum_card_offDiag_addedAt_le
#check @CompleteBlocks.card_addedIn_sq_le
#check @CompleteBlocks.two_mul_card_addedIn_le
#check @CompleteBlocks.card_addedIn_mul_le_of_subset
#check @BlockAffine.card_zeroRows_le_one
#check @BlockAffine.isCompleteOn_block
#check @BlockAffine.isBlockerSystem_repBlockers
#check @BlockAffine.card_repBlockers
#check @BlockAffine.pow_four_le
#check @BlockAffine.card_added_le_of_subset
#check @BlockAffine.card_largeBlocks_mul_le
#check @BlockAffine.exists_card_large_le
#check @BlockAffine.card_smallEasy_le
#check @BlockAffine.card_smallHard_sq_le
#check @BlockAffineStability.explicit_arith
#check @BlockAffineStability.rate_arith
#check @BlockAffineStability.deletionFraction_le_one

#print axioms layerSeed_squareFree
#print axioms layerSeed_half
#print axioms layerSeed_exact
#print axioms layerSeed_density
#print axioms weightBlocks_density
#print axioms weightBlocks_approximate
#print axioms weightBlocks_singleBlockExact
#print axioms squareFree_iff_cycleGraph_free
#print axioms cubeGraph_adj_iff
#print axioms transitive_exact
#print axioms TournamentRank.rank_add_le
#print axioms TournamentRank.rank_allOnes_add_one_ge
#print axioms TournamentRank.tournament_add_transpose
#print axioms TournamentRank.tournament_rank_ge
#print axioms TournamentRank.induced_tournament_rank_ge
#print axioms affine_stability
#print axioms AffineCounting.card_ker_mul_pow_rank
#print axioms AffineCounting.card_filter_affine_mul_le
#print axioms AffineCounting.card_lowWeight_mul_le
#print axioms TournamentCounting.card_filter_outNbrs_eq_empty_le_one
#print axioms TournamentCounting.sum_pow_mul_pow_le
#print axioms TournamentCounting.sq_sum_le
#print axioms BlockingSquares.card_zeroSet_mul_le
#print axioms BlockingSquares.card_lowWeight_rows_mul_le
#print axioms BlockingSquares.flip_mem_affineSeed
#print axioms BlockingSquares.blocked_square_seed
#print axioms BlockingSquares.blockers_eq_empty_of_subset
#print axioms BlockingSquares.sum_card_blockers_le
#print axioms BlockingSquares.card_easy_dir_mul_le
#print axioms BlockingSquares.sum_hard_weight_le
#print axioms BlockingSquares.two_mul_card_affineSeed_le
#print axioms AffineStability.isBlockerSystem_outNbrs
#print axioms AffineStability.card_easy_le
#print axioms AffineStability.card_hard_sq_le
#print axioms AffineStability.stability_arith
#print axioms CompleteBlocks.not_full_at_vertex
#print axioms CompleteBlocks.pairCode_injOn
#print axioms CompleteBlocks.sum_card_offDiag_addedAt_le
#print axioms CompleteBlocks.card_addedIn_sq_le
#print axioms CompleteBlocks.two_mul_card_addedIn_le
#print axioms CompleteBlocks.card_addedIn_mul_le_of_subset
#print axioms BlockAffine.card_zeroRows_le_one
#print axioms BlockAffine.isCompleteOn_block
#print axioms BlockAffine.isBlockerSystem_repBlockers
#print axioms BlockAffine.card_repBlockers
#print axioms BlockAffine.pow_four_le
#print axioms BlockAffine.card_added_le_of_subset
#print axioms BlockAffine.card_largeBlocks_mul_le
#print axioms BlockAffine.exists_card_large_le
#print axioms BlockAffine.card_smallEasy_le
#print axioms BlockAffine.card_smallHard_sq_le
#print axioms BlockAffineStability.explicit_arith
#print axioms BlockAffineStability.rate_arith
#print axioms BlockAffineStability.deletionFraction_le_one
#print axioms block_affine_noDeletions
#print axioms block_affine_explicit
#print axioms block_affine_rate

run_cmd do
  let env ← getEnv
  let mods : List Name := [`MathProofs.Erdos86.Barriers.Cube, `MathProofs.Erdos86.Barriers.Seeds,
    `MathProofs.Erdos86.Barriers.Statements, `MathProofs.Erdos86.Barriers.WeightBlocksExact,
    `MathProofs.Erdos86.Barriers.LayerSeed, `MathProofs.Erdos86.Barriers.LayerDensity,
    `MathProofs.Erdos86.Barriers.WeightBlocksDensity, `MathProofs.Erdos86.Barriers.C4Free,
    `MathProofs.Erdos86.Barriers.TransitiveExact, `MathProofs.Erdos86.Barriers.TournamentRank,
    `MathProofs.Erdos86.Barriers.AffineCounting, `MathProofs.Erdos86.Barriers.TournamentCounting,
    `MathProofs.Erdos86.Barriers.BlockingSquares, `MathProofs.Erdos86.Barriers.AffineStability,
    `MathProofs.Erdos86.Barriers.CompleteBlocks, `MathProofs.Erdos86.Barriers.BlockAffine,
    `MathProofs.Erdos86.Barriers.BlockAffineStability]
  let mut total : Nat := 0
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
    for c in consts do
      let some ci := env.find? c | continue
      match ci with
      | .thmInfo _ => nThm := nThm + 1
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
    total := total + consts.size
    logInfo m!"{modName}: {consts.size} constants (theorems {nThm}, defs {nDef}, axioms {nAx}, opaques {nOpq}, other {nOther}; unsafe {nUnsafe}, partial {nPartial}); axiom union = {union.toList}; non-standard = {bad.size} {bad.toList}"
  logInfo m!"total constants swept: {total}"
```

## Appendix H: `doccheck.py` (formalize3 lane, not committed as a separate file; §14.2)

Run from the worktree root as `python3 -I <scratch>/doccheck.py <files>`. Its SHA-256 is
`fd56d0a0bd80c221522386bed07c2380c87b7916371381cfdc9bc5b338ce2b22`. It exits 1 when some declaration has no docstring, which §14.4 (V21)
records.

```python
#!/usr/bin/env python3
"""Count declarations, check each has a docstring, and report the longest line.

usage: doccheck.py FILE...
A declaration is a line that starts (after optional modifiers and attributes) with
theorem, lemma, def, abbrev, structure, inductive, class or instance.  It counts as
documented when the nearest non-blank line above it (skipping attribute lines) ends a
doc comment, that is, ends with "-/" and belongs to a comment opened with "/--".
"""
import re
import sys

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance)\b\s*([^\s:({\[]*)")


def check(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    decls, undocumented = 0, []
    for i, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        decls += 1
        j = i - 1
        while j >= 0 and (lines[j].strip() == "" or lines[j].lstrip().startswith("@[")):
            j -= 1
        ok = False
        if j >= 0 and lines[j].rstrip().endswith("-/"):
            k = j
            while k >= 0 and "/-" not in lines[k]:
                k -= 1
            ok = k >= 0 and "/--" in lines[k]
        if not ok:
            undocumented.append((i + 1, m.group(1), m.group(2)))
    longest = max(len(l) for l in lines)
    return decls, undocumented, longest


total = 0
bad = 0
for p in sys.argv[1:]:
    d, u, w = check(p)
    total += d
    bad += len(u)
    print(f"{p}: declarations={d} undocumented={len(u)} longest_line={w}")
    for (ln, kind, name) in u:
        print(f"  UNDOCUMENTED line {ln}: {kind} {name}")
print(f"total declarations={total} undocumented={bad}")
sys.exit(1 if bad else 0)
```
