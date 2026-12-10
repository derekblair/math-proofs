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
| 2026-12-10 | `math-formalize4-293` | **PARTIAL.** After a conflict-free merge of `master` (`1847c25b3`), the unnumbered theorem and Theorem 6 of PROOF.md (square-free affine seeds, 3 propositions), all five claims of Theorem 7 (edge rules that are Boolean functions of boundedly many linear forms, and quadratic edge rules, with `c = 9` and `C = 2`) and the coset form of SPECTRAL.md (`Spectral_cosets`) are now proved against their unchanged statements, so 21 of the 24 headline statements are proved. The other three SPECTRAL.md claims (`Spectral_main`, `Spectral_bounded`, `Spectral_linear`) are proved only from an explicit hypothesis, `GreenSandersDir`, a consequence of the Green–Sanders quantitative idempotent theorem, which is not in Mathlib. Those three claims and the 33 finite Q8 paragraphs remain without unconditional Lean proof. Record: §15. |
| 2026-12-10 | `math-formalize5-293` | **PASS (headline).** `GreenSandersDir` is now proved without hypothesis, by Lean proofs of the qualitative theorem of Green and Sanders on Boolean functions with small spectral norm (their §§3, 5 and 6) and of their Lemma 5.3, with Ruzsa's analogue of Freiman's theorem in place of their Proposition 4.1. So `Spectral_main`, `Spectral_bounded` and `Spectral_linear` are proved against their unchanged statements, and all 24 headline statements are proved, on the three standard axioms only. The PR's headline (affine, quadratic and Fourier construction barriers) is proved in Lean. The 33 finite Q8 paragraphs remain without Lean statement or proof; they are not part of the title claim, and the paper does not claim them. Record: §16. |

## Original verdict (`math-verify-293`, 2026-12-09): **FAIL (headline)**. The Lean-verified component passes at its own scope, and the paper PDF is made at that scope.

> *Status note, 2026-12-10.* This section is the verify lane's verdict on the PR as submitted, kept as written. The
> formalize lane has since added Lean statements of the headline claims and, by §16, proofs of all of them. See the
> verdict history above, §12, §13, §14, §15 and §16.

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
>
> *Update, 2026-12-10 (§15).* The `PROOF.md` rows of the unnumbered theorem, Thm 6 and Thm 7 are now proved as well:
> `general_affine_noDeletions`, `general_affine_stability` and `general_affine_particular`, and
> `linearForms_barrier`, `linearForms_constantGrowth`, `quadratic_barrier`, `quadratic_rate` and
> `quadratic_approximate`. Of the `SPECTRAL.md` row, the coset form is proved (`spectral_cosets`). The algebra-norm
> claims are proved only from the hypothesis `GreenSandersDir` (§15.8).
>
> *Update, 2026-12-10 (§16).* The algebra-norm claims of the `SPECTRAL.md` row are now proved as well:
> `spectral_main`, `spectral_bounded` and `spectral_linear`, with `GreenSandersDir` proved (`greenSandersDir`). Every
> row of this table is now proved.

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
* *Update, 2026-12-10 (§15).* 21 of the 24 are now proved: `Theorem5`, `Theorem6`, `Theorem6_particular`, the five
  `Theorem7` propositions and `Spectral_cosets` were added. `Spectral_main`, `Spectral_bounded` and
  `Spectral_linear` are proved only from the hypothesis `GreenSandersDir`.
* *Update, 2026-12-10 (§16).* All 24 are now proved: `Spectral_main`, `Spectral_bounded` and `Spectral_linear` were
  added, with `GreenSandersDir` proved. The finite claims of §1.2 are still not stated in Lean.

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
>
> *Update, 2026-12-10 (§15.7).* A fourth revision adds the unnumbered theorem and Theorems 6 and 7 of PROOF.md, the
> coset form of SPECTRAL.md, and the conditional reduction of its other claims. It has 26 pages.
>
> *Update, 2026-12-10 (§16.7).* A fifth revision adds the algebra-norm form of SPECTRAL.md, the qualitative theorem
> of Green and Sanders and their Lemma 5.3, all proved in Lean, in place of the conditional reduction. It has 30
> pages.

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

> *Note.* This section describes the verify lane. The formalize lanes did change Lean files; see §12.2, §13.2,
> §14.2, §15.2 and §16.2.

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
>
> *Update, 2026-12-10 (§15).* The unnumbered theorem and Theorems 6 and 7 of PROOF.md and the coset form of
> SPECTRAL.md are now proved as well. The other SPECTRAL.md claims are proved only from the hypothesis
> `GreenSandersDir`.
>
> *Update, 2026-12-10 (§16).* The other SPECTRAL.md claims are now proved as well, so every barrier theorem of §1.1
> is proved. The finite 683-edge exclusions of §1.2 are still not verified (§16.8).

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
> propositions; §14 records it, and §14.8 superseded §13.8. A fourth tranche, `math-formalize4-293`, has since proved
> `Theorem5`, `Theorem6`, `Theorem6_particular`, the five `Theorem7` propositions and `Spectral_cosets`, and proved
> the other three SPECTRAL.md propositions from the hypothesis `GreenSandersDir`; §15 records it, and §15.8
> superseded §14.8. A fifth tranche, `math-formalize5-293`, has since proved `GreenSandersDir`, and with it
> `Spectral_main`, `Spectral_bounded` and `Spectral_linear`, so all 24 propositions are proved; §16 records it, and
> §16.8 is the current gap table.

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
> `Theorem5`, `Theorem6`, `Theorem6_particular`, the five `Theorem7` propositions and `Spectral_cosets` are now proved
> too (§15), and §15.8 supersedes §14.8. `Spectral_main`, `Spectral_bounded` and `Spectral_linear` are now proved as
> well (§16), and §16.8 supersedes §15.8.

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
> record of the second tranche. A fourth tranche, `math-formalize4-293`, has since proved `Theorem5`, `Theorem6`,
> `Theorem6_particular`, the five `Theorem7` propositions and `Spectral_cosets`; §15 records it, and §15.8 supersedes
> §14.8. A fifth tranche, `math-formalize5-293`, has since proved `Spectral_main`, `Spectral_bounded` and
> `Spectral_linear`; §16 records it, and §16.8 supersedes §15.8.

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
> `Theorem5`, `Theorem6`, `Theorem6_particular`, the five `Theorem7` propositions and `Spectral_cosets` are now proved
> as well (§15), and §15.8 supersedes §14.8. `Spectral_main`, `Spectral_bounded` and `Spectral_linear` are now proved
> too (§16), and §16.8 supersedes §15.8.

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

> *Forward note, 2026-12-10.* A fourth tranche, `math-formalize4-293`, has since proved `Theorem5`, `Theorem6`,
> `Theorem6_particular`, the five `Theorem7` propositions and `Spectral_cosets`, and proved the other three
> SPECTRAL.md propositions from the hypothesis `GreenSandersDir`. §15 records it, and §15.8 supersedes the gap table
> of §14.8. This section is kept as the record of the third tranche. A fifth tranche, `math-formalize5-293`, has
> since proved `GreenSandersDir`, and with it those three propositions; §16 records it, and §16.8 supersedes §15.8.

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

> *Forward note, 2026-12-10.* Superseded by §15.8. `Theorem5`, `Theorem6`, `Theorem6_particular`, the five
> `Theorem7` propositions and `Spectral_cosets` are now proved (§15). `Spectral_main`, `Spectral_bounded` and
> `Spectral_linear` are proved only from the hypothesis `GreenSandersDir`, a consequence of the Green–Sanders
> theorem named below. `GreenSandersDir`, and with it the three propositions, are now proved (§16), and §16.8
> supersedes §15.8.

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

## 15. Formalization lane `math-formalize4-293` (2026-12-10): **PARTIAL**

> *Forward note, 2026-12-10.* A fifth tranche, `math-formalize5-293`, has since proved `GreenSandersDir`
> (`greenSandersDir`), and with it `Spectral_main`, `Spectral_bounded` and `Spectral_linear`, so all 24 headline
> statements are proved. §16 records it, and §16.8 supersedes the gap table of §15.8. This section is kept as the
> record of the fourth tranche.

* **Lane:** `math-formalize4-293`, the fourth formalization tranche (brief `/tmp/brief-math-formalize4-293.md`),
  2026-12-10, machine `nibbles`. Formalizer: Claude Code (Claude Opus 5.5). It continued in the same worktree and
  session after the coordinator harvested §14 as PARTIAL.
* **Start state:**
  * the worktree was clean, detached at `e81791393` (§14's commit);
  * `git ls-remote` showed the same head for `peter/erdos86-affine-stability-20261204`;
  * PR #293 was open, draft and mergeable, and CI had reported `success` for `e81791393` (push run 48559447543,
    pull-request run 48559457846);
  * `master` was at `1847c25b3`, which the branch did not yet contain.
* **Task (brief), in order:**
  1. merge the current `master` (`1847c25b` or later) if it has moved, resolve any conflict as a union, push, and
     confirm that CI is green. No statement may be weakened, and `Statements.lean` stays unchanged;
  2. prove the unnumbered theorem (`Theorem5`) and Theorem 6 (`Theorem6`, `Theorem6_particular`) of PROOF.md
     against their existing propositions, building on `AffineCounting`, `BlockingSquares` and `BlockAffine`, and name
     any missing ingredient precisely;
  3. if those land, start Theorem 7 (5 claims), and then SPECTRAL.md (4 claims, Green–Sanders), or SPECTRAL.md
     earlier if Theorem 7 blocks on a named ingredient. The 33 finite Q8 paragraphs stay out unless trivially closed;
  4. if blocked, deliver the largest faithful increment, with verdict PARTIAL and the exact gap. No statement may be
     weakened to make it provable.

### 15.1 Verdict: **PARTIAL**

**Done:**
* **The merge.** Commit `cda59f805` merges `master` at `1847c25b3`. Git merged it automatically, with no conflict, and
  it changed no file of this PR (§15.2). CI passed on it (§15.5).
* **`Theorem5`, `Theorem6` and `Theorem6_particular` are proved,** in the new module `GeneralAffineStability`:
  * `general_affine_noDeletions : Theorem5`;
  * `general_affine_stability : Theorem6`;
  * `general_affine_particular : Theorem6_particular`.
* **All five Theorem 7 propositions are proved:**
  * `linearForms_barrier : Theorem7_linearForms` and `linearForms_constantGrowth : Theorem7_constantGrowth`, with
    `c = 9`, in the new module `LinearForms`;
  * `quadratic_barrier : Theorem7_quadratic` and `quadratic_rate : Theorem7_quadraticRate`, with `C = 2`, in
    `QuadraticBarrier`;
  * `quadratic_approximate : Theorem7_approximate`, in `QuadraticApproximate`.
* **`Spectral_cosets` is proved:** `spectral_cosets : Spectral_cosets`, in `SpectralCosets`.
* **The other three SPECTRAL.md propositions are reduced to a stated hypothesis, not proved.** The new module
  `SpectralConditional` defines `GreenSandersDir` as a `Prop`. It is the form of the Green–Sanders quantitative
  idempotent theorem that SPECTRAL.md uses (SPECTRAL.md:24–34): for every `M` there is `k` such that every edge rule of
  algebra norm at most `M` is a Boolean function of membership in `k` affine cosets. The module proves:
  * `spectral_main_of_greenSanders (hGS : GreenSandersDir) : Spectral_main`;
  * `spectral_bounded_of_main (hmain : Spectral_main) : Spectral_bounded`;
  * `spectral_linear_of_main (hmain : Spectral_main) : Spectral_linear`.

  `GreenSandersDir` is neither an axiom nor a `Statements` proposition, and nothing proves it. It occurs only as the
  explicit hypothesis of `spectral_main_of_greenSanders`.
* **The statements are unchanged.** `git diff --exit-code e81791393 HEAD` exits 0 over `Cube`, `Seeds`,
  `Statements`, `C4Free`, the eight other unchanged barrier modules and the two Q8 modules (V42).
  * 21 of the 24 headline statements are now proved, and the other 3 are proved from `GreenSandersDir`.
* **Seven supporting modules** hold the new counting: `SquareFreeAffine`, `OutCliques`, `AffineVariance`,
  `OrderedRamsey`, `HeavyDirections`, `QuadraticBias` and `Supersaturation` (§15.2, §15.3). Lemmas of
  `BlockingSquares` and `CompleteBlocks` were generalized to arbitrary affine seeds. The theorems of §12–§14 keep their
  types.
* All checks are clean (§15.4–§15.6):
  * a fresh build of each of the eighteen new or changed modules, and the default target;
  * `#print axioms` of 111 theorems, among them the twelve new ones;
  * a sweep of all 980 constants of the 30 barrier modules;
  * `leanchecker` replays of all eighteen modules.

  CI passed on all ten pushed heads (§15.5).
* `paper.tex` and `paper.pdf` were revised to claim exactly this (§15.7).

**Not done** (the remaining gap, §15.8):
* `Spectral_main`, `Spectral_bounded` and `Spectral_linear` have no unconditional Lean proof. Each follows in Lean from
  `GreenSandersDir`, which needs the quantitative idempotent theorem of Green and Sanders. That theorem is not in the
  pinned Mathlib.
* The 33 finite Q8 "682 vs 683" paragraphs of §1.2 are still not stated in Lean. The brief kept them out unless
  trivially closed, and none is.

**Headline status.** In Lean, now:
* all six affine barriers of PROOF.md are proved: Theorems 1–4, the unnumbered theorem and Theorem 6;
* the quadratic barrier is proved: all five claims of Theorem 7;
* the block Hamming-weight barrier is proved (§12);
* of the Fourier-spectral barrier (SPECTRAL.md), the coset form is proved. Its three Fourier algebra-norm claims are
  proved only from the hypothesis `GreenSandersDir`.

So the PR's headline (affine, quadratic and Fourier construction barriers) is proved in Lean except for its Fourier
algebra-norm part, which rests on a theorem that is not formalized. The verdict stays **PARTIAL**.

### 15.2 Changes made by this lane

| Commit | Content |
|---|---|
| `cda59f805` | merge of `master` at `1847c25b3`, made by Git without conflicts (see "The merge" below) |
| `dfdfd4652` | `SquareFreeAffine.lean`, `OutCliques.lean` and `GeneralAffineStability.lean` (with `general_affine_noDeletions : Theorem5`). The generalizations of `BlockingSquares.lean` and `CompleteBlocks.lean`, and the matching edits of `AffineStability.lean`, `BlockAffine.lean` and `BlockAffineStability.lean` (table below). 3 import lines in `lean/Main.lean` |
| `e5219f69b` | `AffineVariance.lean`; `general_affine_stability : Theorem6` and `general_affine_particular : Theorem6_particular` in `GeneralAffineStability.lean`. 1 import line |
| `4adbc621f` | `OrderedRamsey.lean` and `LinearForms.lean` (`linearForms_barrier`, `linearForms_constantGrowth`). 2 import lines |
| `06404c623` | `QuadraticBias.lean` and `QuadraticBarrier.lean` (`quadratic_barrier`). In `LinearForms.lean`, the dense-direction count is stated for any set of directions with normal forms (`card_lt_of_isRep`), with `denseBound` as a definition. 2 import lines |
| `bb752391a` | `quadratic_rate`, in `QuadraticBarrier.lean` |
| `fb8d663c9` | `Supersaturation.lean` and `QuadraticApproximate.lean` (`quadratic_approximate`). In `LinearForms.lean`, good vertices now yield a full square (`exists_isFullSquare_of_good`), from which `false_of_good` follows. In `QuadraticBarrier.lean`, the heavy-direction count (`heavyDirs`, `density_le_heavy`, `exists_isRep_heavy`) is factored out of `density_le_of_quadratic`. 2 import lines |
| `5ffaa1321` | `SpectralCosets.lean` (`spectral_cosets`). In `Supersaturation.lean`, the deletion count is restricted to the squares on a set `D` of directions (`card_squaresThrough_le`: at most `2 · |D|` per edge), and `QuadraticApproximate.lean` is adapted. `card_ker_mul` in `QuadraticBias.lean` now takes `c × n` matrices. 1 import line |
| `94d4c1244` | `HeavyDirections.lean`, which takes `density_le_one`, `heavyDirs` and `density_le_heavy` out of `QuadraticBarrier.lean`, and `SpectralConditional.lean` (`GreenSandersDir` and the three conditional theorems). 2 import lines |
| `56b426b79` | the module docstring of `SpectralConditional.lean`, reworded; no code change |
| this commit | this §15, the verdict-history row, dated forward notes (status note, §1.1, §2.1, §8, §9, §11, §12, §12.9, §13, §13.8, §14, §14.8) and Appendices I and J; revised `paper.tex` and `paper.pdf` |

**The merge.** `master` had moved from the merge base `4d1c100a7` to `1847c25b3`.
* `git merge-tree --write-tree e81791393 1847c25b3` exits 0 and yields the tree `96338cc62f28…` of `cda59f805`. So the
  merge commit is exactly Git's automatic merge, and nothing was resolved by hand.
* It brought 2,920 files from `master` (+407,024 / −2): 2,777 under `research/`, 115 under `lean/`, 23 under
  `preprints/`, and `CONTENTS.md`, `VERIFY.md`, `VERIFY-137.md`, `VERIFY-291.md` and `VERIFY-301.md`. The two deleted
  lines are in `CONTENTS.md` and `lean/Mathproofs/Combinatorics.lean`.
* In the Lean setup it added one target, `lean_lib Mathproofs.MatrixExponent`, to `lean/lakefile.lean`.
  `lean-toolchain`, `lake-manifest.json` and `lean/Main.lean` are unchanged by it.
* It touched no file of this PR: nothing under `lean/MathProofs/Erdos86/`, `research/erdos86-*` or
  `preprints/erdos86-q8-nonodd-682/`, and not `VERIFY-293.md`.

**New modules.** The thirteen new Lean files are in `lean/MathProofs/Erdos86/Barriers/` (3,853 lines). After its
imports, each has a module docstring that states its results and the proof route.

| Module | Lines | Contents |
|---|---|---|
| `SquareFreeAffine` | 252 | zero diagonal (`zeroDiag`, `affineSeed_zeroDiag`); non-constant directions (`nonconstDirs`); empty directions (`emptyDirections_affineSeed`); at most one full direction (`card_full_le_one`); complementary forms (`add_eq_one_of_squareFree`) and no two additions at a vertex in unlinked directions (`not_unlinked_at_vertex`); `asymOut`; the split of `G \ S` (`card_sdiff_le`) |
| `OutCliques` | 338 | largest out-cliques (`maxOutClique`, `inducesTournament_maxOutClique`, `isBlockerSystem_maxOutClique`); additions per direction (`card_addedIn_singleton_mul_le`); the king lemma (`exists_king`); the tournament of added directions at a vertex (`addedDirs`, `inducesTournament_addedDirs`); the threshold bound (`card_addedAt_le`); weights (`two_mul_le_two_pow`, `mul_weight_mul_le`); the total (`card_addedIn_le`) |
| `AffineVariance` | 437 | non-constant out-neighbours (`ncOut`, `isBlockerSystem_ncOut`); the signs `ε_j` (`formSign`) and their pairwise sums (`sum_eq_zero_of_flip`, `sum_formSign_mul_le`); the variance bound (`sum_sq_le`) and the Chebyshev counts (`card_filter_mul_le`, `card_lowBlockers_mul_le`); high and low directions (`highDirs`, `lowDirs`, `card_high_mul_le`, `card_lowAdded_le`); pairs at a vertex and the low count (`card_offDiag_le`, `card_low_sq_le`) |
| `GeneralAffineStability` | 232 | `natLog_le_logb`, `noDeletions_arith`, `le_add_sqrt_of_sq_le`, `stability_arith`, `particular_arith`; `general_affine_noDeletions`, `general_affine_stability`, `general_affine_particular` |
| `OrderedRamsey` | 93 | the greedy Ramsey bound for colourings of ordered pairs (`exists_greedy`, `exists_homogeneous`) |
| `LinearForms` | 674 | states and columns of a normal form (`state`, `col`, `state_flip`, `state_symmDiff`, …); normal forms (`IsRep`, `exists_isRep`); halving (`card_filter_eq_two_mul_of_flip`, `card_filter_rep`); kernels (`two_pow_le_card_ker`); good vertices (`shiftCount`, `two_pow_le_card_good`); full squares (`PairOK`, `exists_isFullSquare_of_good`, `false_of_good`); homogeneous groups (`card_le_of_homogeneous`); dense directions (`denseBound`, `denseDirs`, `card_lt_of_isRep`, `card_dense_lt`); density (`density_le`, `density_le_of_dirFun`, `denseBound_le`); `linearForms_barrier`, `linearForms_constantGrowth` |
| `HeavyDirections` | 84 | `density_le_one`; heavy directions (`heavyDirs`, `density_le_heavy`) |
| `QuadraticBias` | 356 | signs over `F₂` (`sgn`); polar forms (`IsPolar`); the bias bound (`sq_sum_sgn_le`, `card_ker_mul`); the factorization through the range of the polar form (`exists_factor`); quadratic edge rules as quadratic functions on `F₂^n` (`qv`, `vec`, `upper`, `quadForm_eq`, `eraseMat`, `sum_sgn_eq`); heavy quadratic rules are functions of few forms (`exists_dirFun_of_quadratic`) |
| `QuadraticBarrier` | 208 | `dirFunOfLinearForms_mono`; `formsBound` and its bounds (`succ_le_formsBound`, `two_pow_formsBound_le`, `denseBound_formsBound_le`); `heavyDirs_subset`, `exists_isRep_heavy`; `density_le_of_quadratic`; `quadratic_barrier`, `quadratic_rate` |
| `Supersaturation` | 420 | full squares on ordered pairs (`fullSquares`); neighbourhood counts (`nbhd`, `sum_card_le_card_add_sum_inter`); good sets (`goodSet`, `card_good_inter_le`); squares in a homogeneous group (`two_pow_le_sixteen_mul_sum`); `superBound`; double counting over subsets (`mul_le_of_forall_powersetCard`, `two_pow_le_sixteen_mul_sum_of_card`); deletions (`squaresThrough`, `card_squaresThrough_le`, `sum_card_fullSquares_le`, `mul_two_pow_le`) |
| `QuadraticApproximate` | 148 | `density_le_of_approx`; `quadratic_approximate` |
| `SpectralCosets` | 496 | coset tests (`InCoset`, `sysRank`, `card_inCoset_mul_le`, `exists_forms`, `exists_pad`); coset data and truncation (`CosetData`, `pred`, `trunc`, `exists_forms_trunc`, `highSet`, `card_highSet_mul_le`, `truncGraph`, `dirFun_truncGraph`, `exists_cosetData`); one gap (`card_le_of_gap`); the thresholds (`gapSeq`, `gapSeq_strictMono`, `gapSeq_superBound`, `gapSeq_eta`); the pigeonhole over intervals (`CosetData.Meets`, `CosetData.card_meets_le`, `card_le`); `spectral_cosets` |
| `SpectralConditional` | 115 | `GreenSandersDir`; `spectral_main_of_greenSanders`, `spectral_bounded_of_main`, `spectral_linear_of_main` |

**Changed modules.** Five modules of §14 changed, all in commit `dfdfd4652` (+235 / −129 lines in all). The theorems of
Table 2 that they hold keep their types, and the audit checks each against its proposition (§15.6).

| Module | Lines (before → after) | Change |
|---|---|---|
| `BlockingSquares` | 639 → 686 | `IsBlockerSystem` no longer contains the tournament condition: it asks for zero diagonal and `a_ij = 1`, `a_ji = 0` for `j ∈ C i`, and the lemma that needs a tournament on `C i` takes it as a hypothesis (`card_easy_dir_mul_le`). Halving holds for any condition on the number of blockers (`card_filter_blockers_halve`). The seed size counts the constant directions: `2|S| + k₀m ≤ (n + 1)m` when at most one constant direction is full (`linForm_eq_zero_of_outNbrs_eq_empty`, `two_mul_card_affineSeed_add_le`). `two_mul_card_affineSeed_le` keeps its type and is now derived from it |
| `CompleteBlocks` | 349 → 395 | a weighted handshake (`card_endpoints`, `sum_sum_addedAt`). The pair code counts *linked* pairs of additions (`linkedAt`: `a_ij = a_ji = 1`) in any set of directions, so `pairCode_mem` and `pairCode_injOn` no longer assume `IsCompleteOn` |
| `AffineStability` | 176 → 181 | `inducesTournament_outNbrs`, passed where the tournament hypothesis is now explicit |
| `BlockAffine` | 422 → 430 | `inducesTournament_repBlockers`, likewise |
| `BlockAffineStability` | 268 → 268 | one call passes `inducesTournament_repBlockers` |

SHA-256 (`logs/final-*`):

```
44a7ea80d907e5b415febd76ec28a76c088b28ee3696498f1d9dd20f9ba543f2  lean/MathProofs/Erdos86/Barriers/SquareFreeAffine.lean
5b142d3827b20c212b652a8ac48be1d7ba9502a72e591e88bcd8a74d813201a1  lean/MathProofs/Erdos86/Barriers/OutCliques.lean
986c34cd51275fbed1feaaec51074c86b44dba9a3c7cb08c92aa085bd70cca95  lean/MathProofs/Erdos86/Barriers/AffineVariance.lean
75d79c9da6f664c7c745443621cbc5775a7b60b61469e7458b02d7a4d9013810  lean/MathProofs/Erdos86/Barriers/GeneralAffineStability.lean
de25b14844ac6b3def1f249aa9ae3a249d001af8ddb919f31255bb38829d543f  lean/MathProofs/Erdos86/Barriers/OrderedRamsey.lean
21d6f2c915b40b9c23a58a9bd918720c77e4f74f82f22308f4272901cd055986  lean/MathProofs/Erdos86/Barriers/LinearForms.lean
0d889bda70a4bf0c88e4cd3190fcd672aae674956f327f60adca6d9c16b6ecd8  lean/MathProofs/Erdos86/Barriers/HeavyDirections.lean
eeaa81c972a591e8cf7b1accec75d3bb28bfde9bba770572532d6c9b18cfa313  lean/MathProofs/Erdos86/Barriers/QuadraticBias.lean
8af5445e6a356ec7a2db605dd81414cac5900c033c7a7f20aaa1e3bfb644ed4a  lean/MathProofs/Erdos86/Barriers/QuadraticBarrier.lean
80e955ebb23e05c1cf975adc99cbd92d9be3e6726bdfe33cdb28919a1858fc63  lean/MathProofs/Erdos86/Barriers/Supersaturation.lean
0819e8e3e35097370c3c2422c90665c747ff6d5c1641666c6e093b788e345449  lean/MathProofs/Erdos86/Barriers/QuadraticApproximate.lean
240f086c64f6c960c97a523f776d4dacc0b6cdd2a012b35e10d65ad7756aaa15  lean/MathProofs/Erdos86/Barriers/SpectralCosets.lean
a27a6d21e76e553eb49568c3bed98ead5b4d36d089493204f2469cdebb5bab04  lean/MathProofs/Erdos86/Barriers/SpectralConditional.lean
d83064a92cb65c60025dc0fc8d2366a2f9bec311c8f301d78d7d327e686cc269  lean/MathProofs/Erdos86/Barriers/BlockingSquares.lean
37947f6608537fe2648c77d66c65b49bd08dcdb0cbcf60ca40e871d04db9f874  lean/MathProofs/Erdos86/Barriers/CompleteBlocks.lean
6674e4c62ac4e1a6f4c8441fac02495ba856eccb13c083a158a265433d985483  lean/MathProofs/Erdos86/Barriers/AffineStability.lean
65a2218eb4efa61cce8c8fc008e2dd8a273ef47bef6a4776fa74065b8068107c  lean/MathProofs/Erdos86/Barriers/BlockAffine.lean
4120867155a80f2913a718e4736b2792a8b3b8227a4d4347c054e4200830ee2f  lean/MathProofs/Erdos86/Barriers/BlockAffineStability.lean
b82e19f3cc1b3f006c8f4773729754450b9800f33f1752c59af3cb00049383e8  lean/Main.lean
```

* **`lean/Main.lean`.** Thirteen import lines were added after the `AffineStability` import, in dependency order. The
  default target, and so CI, builds all thirteen modules.
* **Nothing else changed in Lean.** `git diff --stat cda59f805 HEAD` lists only these nineteen files: 4,101
  insertions and 129 deletions.
  * No lakefile, manifest, toolchain pin, research file or catalogue file was touched by this lane's own commits.
  * Nothing was installed.
* **Documentation and style** (`logs/final-43-*`, Appendix H). The eighteen modules have 299 declarations.
  * The thirteen new modules have 201 declarations, and every one has a docstring.
  * The 14 without one are all in tranche-3 modules, and they are the same as at `e81791393`:
    `rowMatrix_mulVec_indicator`, `IsBlockerSystem.ne` and the anonymous `DecidablePred` instance for `IsEasy`
    (`BlockingSquares`); `flipCoord_injective` and `mem_addedAt` (`CompleteBlocks`); and nine lemmas of `BlockAffine`
    (`blockAffineMatrix_self`, `blockAffineMatrix_of_blk_eq`, `blockAffineMatrix_of_blk_ne`, `mem_block`,
    `isCompleteOn_block`, `sum_card_block`, `card_repBlockers`, `isBlockerSystem_repBlockers`, `notMem_largeBlocks`).
    They are a subset of the 18 that §14.2 lists. The other four of those 18 are in `TournamentCounting`, which this
    lane did not change.
  * No line is longer than 100 characters.
* **Pushes.** Each commit was pushed on its own, and each push fast-forwarded the branch: `e81791393..cda59f805`, then
  `..dfdfd4652`, `..e5219f69b`, `..4adbc621f`, `..06404c623`, `..bb752391a`, `..fb8d663c9`, `..5ffaa1321`,
  `..94d4c1244` and `..56b426b79`. Each push was made only after `git ls-remote` showed the remote head equal to the
  parent of the pushed commit. The PR was not merged, stayed draft, and was not commented on.

### 15.3 Proofs: method and deviations from the notes

Notation, as in the module docstrings:
* `m = 2^(n−1)`, `R = |S \ G|`, `δ = R/(nm)` and `f_j(x) = b_j + Σ_{k∈x} a_jk`;
* the diagonal of `a` does not enter `S(a, b)`, so the proofs first replace `a` by `zeroDiag a`, which has zero
  diagonal and the same seed (`affineSeed_zeroDiag`);
* a direction `i` is *constant* when `outNbrs a i = ∅`. Then `f_i ≡ b_i`, so `i` is empty (`b_i = 0`) or full
  (`b_i = 1`). `k₀` counts the empty directions (`emptyDirections_affineSeed`).

**Common steps of `Theorem5` and `Theorem6`** (`SquareFreeAffine`, PROOF.md:269–326 and 335–414).
* **One full direction at most** (`card_full_le_one`): two full directions would span a full square of the seed.
* **Seed size** (`two_mul_card_affineSeed_add_le`): `2|S| + k₀m ≤ (n + 1)m`.
* **The edges of `G \ S`** (`card_sdiff_le`): at most `k₀m` lie in empty directions, and a full direction has none. The
  others are additions in non-constant directions; `A` counts them.
* **Complementary forms** (`add_eq_one_of_squareFree`). If `i ≠ j` are non-constant and `a_ij = a_ji = 0`, then
  `f_i + f_j ≡ 1`.
  * Neither form depends on the bits `i` and `j`. So where both equal 1, the `(i, j)`-square of `S` is full.
  * If both vanish at a point, flipping a bit `p` with `a_ip = 1`, a bit `q` with `a_jq = 1`, or both, reaches a point
    where both equal 1.
* Hence two additions at a common vertex never have non-constant directions `i ≠ j` with `a_ij = a_ji = 0`
  (`not_unlinked_at_vertex`).

**`general_affine_noDeletions`** (`OutCliques`, `GeneralAffineStability`, PROOF.md:269–326). Here `R = 0`.
* **Out-cliques** (`maxOutClique`, `inducesTournament_maxOutClique`, `isBlockerSystem_maxOutClique`). For each `i`,
  `J_i` is a largest set of directions `j` with `a_ij = 1` and `a_ji = 0` on which `a` induces a tournament, and
  `s_i = |J_i|`. The sets `J_i` form a blocker system in the sense of `BlockingSquares`, which no longer requires the
  tournament (§15.2).
* **Additions per direction** (`card_addedIn_singleton_mul_le`). An addition in direction `i` has no blocker in `J_i`.
  So both its endpoints lie in the zero set of the forms `f_j`, `j ∈ J_i`, which has at most `2^(n−⌊s_i/2⌋)` points
  (`card_zeroSet_mul_le` of `BlockingSquares`). Hence `A_i · 2^⌊s_i/2⌋ ≤ m`.
* **Tournament at a vertex** (`addedDirs`, `inducesTournament_addedDirs`). The directions of the additions at a vertex
  induce a tournament in `a`. `a_ij = a_ji = 0` is excluded by the complementary forms. If `a_ij = a_ji = 1`, the
  other two edges of the square spanned by the two additions are seed edges, so the square would be full.
* **King** (`exists_king`). A tournament on `d ≥ 1` vertices has a vertex that beats at least `(d − 1)/2` of the others.
  So the number `d_v` of additions at `v` satisfies `d_v ≤ 2s_i + 1` for one of their directions `i`. Hence
  `d_v ≤ T + Σ_{e at v} (2s_e + 1 − T)`, with truncated subtraction, for every `T` (`card_addedAt_le`).
* **Threshold** (`two_mul_le_two_pow`, `mul_weight_mul_le`, `card_addedIn_le`).
  * Take `n ≤ 2^t` and `T = 4t + 3`. The additions of each direction then carry total weight at most `2m/2^t`.
  * Summing over the vertices with the weighted handshake of `CompleteBlocks` gives `2A ≤ 2mT + 4m`, that is,
    `A ≤ (4t + 5)m`.
* **Assembly** (`natLog_le_logb`, `noDeletions_arith`). With `t = ⌊log₂ n⌋ + 1` this gives
  `ρ(G) ≤ 1/2 + k₀/(2n) + (4 log₂ n + 19/2)/n`, which is at most the stated bound.

**`general_affine_stability`, `general_affine_particular`** (`AffineVariance`, `GeneralAffineStability`,
PROOF.md:335–414).
* **Blockers** (`ncOut`, `isBlockerSystem_ncOut`). `O_i` is the set of non-constant `j` with `a_ij = 1` and
  `a_ji = 0`, and `d_i = |O_i|`. The charging of `BlockingSquares` bounds the total number of blockers of the
  additions by `(n − 1)R` (`sum_card_blockers_le`).
* **Pairwise independence** (`formSign`, `sum_eq_zero_of_flip`, `sum_formSign_mul_le`). With the signs
  `ε_j = (−1)^(1 + f_j)`, distinct non-constant `j` and `k` satisfy `Σ_x ε_j(x) ε_k(x) ≤ 0`.
  * If their coefficient rows differ in a bit `l`, flipping `l` negates the summand, so the sum is 0.
  * Otherwise `a_jk = a_kj = 0`, the forms are complementary, and the sum is `−2^n`.
* **Variance and Chebyshev** (`sum_sq_le`, `card_filter_mul_le`, `card_lowBlockers_mul_le`).
  * For the number `Y` of forms equal to 1 among `d` of them, `Σ_x (2Y − d)² ≤ d · 2^n`. Hence
    `#{x : 4Y ≤ d} · d ≤ 4 · 2^n`.
  * The forms `f_j`, `j ∈ O_i`, do not depend on bit `i`. So in direction `i` at most `4m/d_i` vertices `x ∌ i` have
    `4Y_i(x) ≤ d_i`.
* **High directions** (`highDirs`, `card_high_mul_le`). Fix `K`. The additions `H` in non-constant directions with
  `d_i ≥ K` satisfy `K · H ≤ 4nm + 4(n − 1)R`: at most `4nm/K` of them have few blockers, and every other one has more
  than `K/4`.
* **Low directions** (`lowDirs`, `card_lowAdded_le`, `card_offDiag_le`, `card_low_sq_le`). Let `L` count the other
  additions in non-constant directions, and `l_v` those at the vertex `v`.
  * Two of them at `v` never have `a_ij = a_ji = 0`.
  * Their ordered pairs with `a_ij ≠ a_ji` number at most `2K · l_v`.
  * Their linked pairs (`a_ij = a_ji = 1`) are coded injectively by deleted seed edges, with the linked-pair code of
    `CompleteBlocks`.

  Cauchy–Schwarz over the vertices then gives `L² ≤ m(nR + (2K + 1)L)`.
* **Assembly** (`le_add_sqrt_of_sq_le`, `stability_arith`, `particular_arith`). `|G| ≤ |S| − R + k₀m + H + L` gives
  `Theorem6` for every `K ≥ 1`. `Theorem6_particular` takes `K = ⌈√(n + δn²)⌉`, as in the notes.

**`linearForms_barrier`, `linearForms_constantGrowth`** (`OrderedRamsey`, `LinearForms`, PROOF.md:430–482 and
515–519).
* **Normal forms** (`IsRep`, `exists_isRep`). Pad the forms of each direction `i` to exactly `r` and clear their
  coordinate `i`, so that `(i, x) ∈ G` if and only if `g_i(L_i x)` for `x ∌ i`.
* **Dense directions** (`denseDirs`, `density_le`). Call `i` dense if it keeps more than half of its edges. Then
  `ρ(G) ≤ 1/2 + #dense/(2n)`.
* **Ramsey** (`col`, `exists_homogeneous`). Colour each pair `k < l` of dense directions by the pair of columns
  `(L_k e_l, L_l e_k)`, with `4^r` colours. Among `(4^r + 1)^(4^r M + 1)` directions, more than `M` have all their
  pairs of one colour. `M = 2^r + 2` gives `denseBound r = (4^r + 1)^(4^r (2^r + 2) + 1)`.
* **Good vertices** (`state_flip`, `shiftCount`, `two_pow_le_card_good`).
  * Let `p < q` be the extremes of a homogeneous group. For an interior direction `k`, flipping the bits `p` and `q`
    shifts the state `L_k x` by `β` and `α`.
  * Call `x` good for `k` when `g_k` holds at more than two of the four states `L_k x + {0, α, β, α + β}`. A dense `k`
    has at least `2^(n−r)` good vertices.
* **Full squares** (`PairOK`, `exists_isFullSquare_of_good`, `false_of_good`, `card_le_of_homogeneous`). More than
  `2^r` interior directions give two, `i < j`, with a common good vertex. Choosing its bits `p` and `q` suitably then
  gives a full square on `i` and `j`.
* **Conclusion** (`card_lt_of_isRep`, `card_dense_lt`, `density_le_of_dirFun`). Fewer than `denseBound r` directions are
  dense, so `ρ(G) ≤ 1/2 + denseBound r / n`. This is `linearForms_barrier`, with `C = denseBound r`.
* **Growth** (`denseBound_le`). `denseBound r ≤ 2^(9r · 2^(4r))` for `r ≥ 1`. This is `linearForms_constantGrowth`,
  with `c = 9`.

**`quadratic_barrier`, `quadratic_rate`** (`QuadraticBias`, `HeavyDirections`, `QuadraticBarrier`,
PROOF.md:483–512 and 519–523).
* **Bias** (`sgn`, `IsPolar`, `sq_sum_sgn_le`, `card_ker_mul`). If `q` has polar matrix `M` of rank `d`, then
  `(Σ_v (−1)^q(v))² ≤ 2^n |ker M| = 4^n/2^d`.
* **Factorization** (`exists_factor`). `q = λ + F(ℓ_1, …, ℓ_d)` for linear forms `λ, ℓ_1, …, ℓ_d` and a function `F`,
  through the range of `M`.
* **Quadratic edge rules** (`qv`, `vec`, `upper`, `quadForm_eq`, `eraseMat`, `sum_sgn_eq`,
  `exists_dirFun_of_quadratic`). Erasing coordinate `i` turns the edge rule of direction `i` into a quadratic function
  on `F₂^n`. If the direction keeps at least `(1/2 + η)2^(n−1)` edges, then `2^d (2η)² ≤ 1`, and the rule is a Boolean
  function of `d + 1` linear forms.
* **Heavy directions** (`heavyDirs`, `density_le_heavy`). Every `G ⊆ Q_n` has
  `ρ(G) ≤ 1/2 + η + |heavyDirs G η| / n`.
* **Fixed `η`** (`formsBound`, `succ_le_formsBound`, `heavyDirs_subset`, `exists_isRep_heavy`,
  `density_le_of_quadratic`). With `r = formsBound η = ⌊log₂ ⌊(2η)^(−2)⌋⌋ + 1`, the heavy directions are dense and
  have normal forms with `r` forms. So `ρ(G) ≤ 1/2 + η + denseBound r / n`. `quadratic_barrier` takes `η = ε/2` and
  lets `n → ∞`.
* **Rate** (`two_pow_formsBound_le`, `denseBound_formsBound_le`, `quadratic_rate`).
  * `2^r ≤ 1/(2η²)`, so `denseBound r ≤ 2^(9/(32η^10))` when `η ≤ 1/2`.
  * With `η = (ln n)^(−1/10)` this is `n^(9 ln 2/32) ≤ √n`, and `n^(−1/2) ≤ η`. So
    `ρ(G) ≤ 1/2 + 2(ln n)^(−1/10)`, and `C = 2`.
  * When `η > 1/2`, the bound exceeds 1.

**`quadratic_approximate`** (`Supersaturation`, `QuadraticApproximate`, PROOF.md:525–577).
* **Squares in a homogeneous group** (`fullSquares`, `nbhd`, `goodSet`, `card_good_inter_le`,
  `two_pow_le_sixteen_mul_sum`). `H` need not be square-free. A homogeneous group of more than `2^(r+1) + 2` dense
  directions with normal forms carries at least `2^n/16` full squares of `H` on its ordered pairs.
* **Double counting** (`superBound`, `mul_le_of_forall_powersetCard`, `two_pow_le_sixteen_mul_sum_of_card`). Let
  `K = superBound r = (4^r + 1)^(4^r (2^(r+1) + 2) + 1)`. Any `K` of `N ≥ K` dense directions contain such a group, so
  the ordered pairs of the `N` directions carry at least `N(N − 1)2^n / (16K(K − 1))` full squares.
* **Deletions** (`squaresThrough`, `card_squaresThrough_le`, `sum_card_fullSquares_le`, `mul_two_pow_le`). If `G` is
  square-free, each of these squares has an edge of `H \ G`, and an edge lies on at most `2N` of them. Hence
  `(N − 1)2^n ≤ 32K(K − 1)|H \ G|`.
* **Assembly** (`density_le_of_approx`, `quadratic_approximate`). The heavy directions of `H` number fewer than `K`, or
  at most `1 + 16K²δn`. If `16K²δ ≤ η`, then `ρ(G) ≤ 1/2 + 2η + (K + 1)/n + δ`. `quadratic_approximate` takes
  `η = ε/4`.

**`spectral_cosets`** (`SpectralCosets`, SPECTRAL.md:36–98).
* **Coset tests** (`InCoset`, `sysRank`, `card_inCoset_mul_le`, `exists_forms`). A coset `{x : Lx = v}` of rank `d`
  has at most `2^(n−d)` points and is cut out by `d` linear forms.
* **Truncation** (`CosetData`, `trunc`, `highSet`, `card_highSet_mul_le`, `truncGraph`, `dirFun_truncGraph`).
  Suppose no test of the counted directions has rank in `[lo, up)`.
  * Keep the tests of rank below `lo` and replace the others by false. The new edge rules are Boolean functions of
    `k · lo` linear forms.
  * They define a graph that differs from `G` in at most `k · 2^(n−up)` edges in each counted direction.
* **One gap** (`card_le_of_gap`). If `2k < η 2^up`, the counted directions stay dense. If also
  `64 K² k < 2^up` with `K = superBound (k · lo)`, the supersaturation count, restricted to the counted directions,
  leaves at most `K` of them.
* **Thresholds** (`gapSeq`, `gapSeq_strictMono`, `gapSeq_superBound`, `gapSeq_eta`). `L_0 = 1` and
  `L_{j+1} = L_j + 64 · superBound(k L_j)² · k + ⌈2k/η⌉ + 1`, so each pair `(L_j, L_{j+1})` satisfies both conditions.
* **Pigeonhole** (`CosetData.Meets`, `CosetData.card_meets_le`, `card_le`). A direction has at most `k` tests, so they
  meet at most `k` of the `2k + 1` intervals `[L_j, L_{j+1})`. Some interval is avoided by at least half of the counted
  directions. Hence at most `C(k, η) = 2 Σ_{j ≤ 2k} superBound(k L_j)` directions are counted.

**`SpectralConditional`.** All three theorems are short (SPECTRAL.md:13–34):
* `spectral_main_of_greenSanders` composes `GreenSandersDir` with `spectral_cosets`;
* `spectral_bounded_of_main` counts, with `η = ε/2`, every heavy direction by `Spectral_main`, so
  `ρ ≤ 1/2 + ε/2 + C/n` (`density_le_heavy`);
* `spectral_linear_of_main` uses `η = ε/4`. Density `1/2 + ε` forces at least `(3ε/4)n` heavy directions, and at most
  `C ≤ (ε/4)n` of them have algebra norm at most `M`.

Deviations from the notes. All of them are in the proofs; every statement is the one of §12.4.
* **One threshold instead of a tail sum (Theorem 5).** The notes bound the probability that a vertex has at least
  `k` added non-constant directions by a union bound over the directions. They sum this tail, split at
  `⌈4 log₂ n + 3⌉`, and bound the mean added degree by `4 log₂ n + 10` (PROOF.md:307–318). The Lean proof bounds the
  added degree at each vertex by one threshold `T = 4t + 3` plus a weight, and sums the weights by direction
  (`card_addedAt_le`, `card_addedIn_le`). The mean added degree is then at most `4t + 5`. This gives the excess
  `(4 log₂ n + 19/2)/n`, which the proof weakens to the stated `(4 log₂ n + 11)/n`.
* **Smaller homogeneous groups (Theorem 7).** The notes ask for a homogeneous group of size `2^(2s) + 3` with a common
  Boolean function, and for two interior directions on a common dense coset (PROOF.md:438–472). Flipping the extreme
  bits shifts the states of all interior directions at once. So a group of more than `2^r + 2` directions suffices
  (more than `2^(r+1) + 2` for the supersaturation count), and the predicates may differ.
* **Constants.**
  * The Lean witness of `Theorem7_linearForms` is `denseBound r = (4^r + 1)^(4^r (2^r + 2) + 1)`. The notes give no
    formula.
  * `Theorem7_constantGrowth` holds with `c = 9`, and `Theorem7_quadraticRate` with `C = 2`.
  * `Spectral_cosets` holds with `C(k, η) = 2 Σ_{j ≤ 2k} superBound(k L_j)`. SPECTRAL.md:79 states
    `2 max_{j ≤ 2k} K_{kL_j}`, with its own constants `K_r`. The sum is larger, but it still depends only on `k`
    and `η`.
* **Restricted deletion count.** SPECTRAL.md:46–52 counts the squares destroyed by one deletion within the restricted
  set of directions. In Lean this is `card_squaresThrough_le` for a direction set `D`: at most `2 · |D|` ordered squares
  per edge. `quadratic_approximate` uses it with `D` the heavy directions.
* **Shared counting.** As in §14.9, the new proofs reuse the counting of earlier modules instead of copying it:
  * the blocker charging of `BlockingSquares`, now without the tournament condition;
  * the linked-pair code and the weighted handshake of `CompleteBlocks`;
  * the zero-set bound and the rank step for `J_i`;
  * the good-vertex lemma of `LinearForms`, for the supersaturation count.

### 15.4 Builds, scans and kernel replay (commands, exit codes, logs)

All Lean commands ran one after another from `lean/`, with `PATH=$HOME/.elan/bin:$PATH` and the repo-pinned
toolchain, as in §12.6. The scans ran from `lean/`. The final pass V1–V43 ran on the final sources (`HEAD`
`56b426b79`, worktree clean; the V1 log records `git rev-parse HEAD`) from 16:48:31Z (V1) to 16:50:36Z (V43). A
script kept in the lane scratchpad ran it, and its logs are `logs/final-01-*` to `logs/final-43-*`. V39b was run
separately, at 16:52:50Z, on the same sources (`logs/final-39b-*`). V1 deleted the
build products of the eighteen new or changed modules. So the `Built` lines of V2–V19 show that Lake compiled each
module from source in that run.

| # | Command | Exit | Wall / peak RSS | Log line |
|---|---|---|---|---|
| V1 | delete the build products of the eighteen new or changed modules (`find .lake/build -path '*/Erdos86/Barriers/<module>.*'`, then `rm -f`) | **0** | – | `count=177`, then `count=0` |
| V2 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.BlockingSquares` | **0** | 3.77 s / 2,820,400 KB | `✔ [2360/2360] Built MathProofs.Erdos86.Barriers.BlockingSquares (1.9s)` |
| V3 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.CompleteBlocks` | **0** | 3.02 s / 2,789,896 KB | `⚠ [2370/2370] Built MathProofs.Erdos86.Barriers.CompleteBlocks (1.3s)` |
| V4 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.AffineStability` | **0** | 3.33 s / 2,784,316 KB | `✔ [2361/2361] Built MathProofs.Erdos86.Barriers.AffineStability (1.5s)` |
| V5 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.BlockAffine` | **0** | 3.09 s / 2,814,040 KB | `✔ [2371/2371] Built MathProofs.Erdos86.Barriers.BlockAffine (1.4s)` |
| V6 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.BlockAffineStability` | **0** | 5.05 s / 2,835,676 KB | `⚠ [2372/2372] Built MathProofs.Erdos86.Barriers.BlockAffineStability (3.4s)` |
| V7 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.SquareFreeAffine` | **0** | 2.88 s / 2,776,916 KB | `✔ [2371/2371] Built MathProofs.Erdos86.Barriers.SquareFreeAffine (1.3s)` |
| V8 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.OutCliques` | **0** | 3.13 s / 2,792,900 KB | `✔ [2372/2372] Built MathProofs.Erdos86.Barriers.OutCliques (1.4s)` |
| V9 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.AffineVariance` | **0** | 3.15 s / 2,820,540 KB | `✔ [2372/2372] Built MathProofs.Erdos86.Barriers.AffineVariance (1.5s)` |
| V10 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.GeneralAffineStability` | **0** | 3.38 s / 2,833,356 KB | `⚠ [2374/2374] Built MathProofs.Erdos86.Barriers.GeneralAffineStability (1.7s)` |
| V11 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.OrderedRamsey` | **0** | 2.01 s / 1,865,168 KB | `⚠ [1084/1084] Built MathProofs.Erdos86.Barriers.OrderedRamsey (921ms)` |
| V12 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.LinearForms` | **0** | 3.02 s / 2,670,424 KB | `✔ [2122/2122] Built MathProofs.Erdos86.Barriers.LinearForms (1.6s)` |
| V13 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.HeavyDirections` | **0** | 2.46 s / 2,016,228 KB | `⚠ [1295/1295] Built MathProofs.Erdos86.Barriers.HeavyDirections (1.2s)` |
| V14 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.QuadraticBias` | **0** | 3.85 s / 2,698,276 KB | `⚠ [2224/2224] Built MathProofs.Erdos86.Barriers.QuadraticBias (2.3s)` |
| V15 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.QuadraticBarrier` | **0** | 3.45 s / 2,705,752 KB | `⚠ [2226/2226] Built MathProofs.Erdos86.Barriers.QuadraticBarrier (1.7s)` |
| V16 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.Supersaturation` | **0** | 3.00 s / 2,650,104 KB | `⚠ [2123/2123] Built MathProofs.Erdos86.Barriers.Supersaturation (1.4s)` |
| V17 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.QuadraticApproximate` | **0** | 4.03 s / 2,700,668 KB | `✔ [2228/2228] Built MathProofs.Erdos86.Barriers.QuadraticApproximate (2.4s)` |
| V18 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.SpectralCosets` | **0** | 4.02 s / 2,721,484 KB | `✔ [2226/2226] Built MathProofs.Erdos86.Barriers.SpectralCosets (2.3s)` |
| V19 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.SpectralConditional` | **0** | 3.12 s / 2,680,728 KB | `✔ [2228/2228] Built MathProofs.Erdos86.Barriers.SpectralConditional (1.5s)` |
| V20 | `/usr/bin/time lake build` (default target) | **0** | 9.11 s / 7,088,644 KB | `Built …:c.o` for the eighteen modules, `Built Main (2.8s)`, `Built mathproofs:exe (1.1s)`; `Build completed successfully (18504 jobs).` |
| V21 | `leanchecker MathProofs.Erdos86.Barriers.BlockingSquares` | **0** | 2.21 s / 2,408,428 KB | (silent on success) |
| V22 | `leanchecker MathProofs.Erdos86.Barriers.CompleteBlocks` | **0** | 2.14 s / 2,412,816 KB | (silent on success) |
| V23 | `leanchecker MathProofs.Erdos86.Barriers.AffineStability` | **0** | 2.11 s / 2,412,820 KB | (silent on success) |
| V24 | `leanchecker MathProofs.Erdos86.Barriers.BlockAffine` | **0** | 2.14 s / 2,411,616 KB | (silent on success) |
| V25 | `leanchecker MathProofs.Erdos86.Barriers.BlockAffineStability` | **0** | 2.17 s / 2,420,996 KB | (silent on success) |
| V26 | `leanchecker MathProofs.Erdos86.Barriers.SquareFreeAffine` | **0** | 2.08 s / 2,408,792 KB | (silent on success) |
| V27 | `leanchecker MathProofs.Erdos86.Barriers.OutCliques` | **0** | 2.15 s / 2,411,844 KB | (silent on success) |
| V28 | `leanchecker MathProofs.Erdos86.Barriers.AffineVariance` | **0** | 2.15 s / 2,414,156 KB | (silent on success) |
| V29 | `leanchecker MathProofs.Erdos86.Barriers.GeneralAffineStability` | **0** | 2.16 s / 2,423,960 KB | (silent on success) |
| V30 | `leanchecker MathProofs.Erdos86.Barriers.OrderedRamsey` | **0** | 1.82 s / 1,567,572 KB | (silent on success) |
| V31 | `leanchecker MathProofs.Erdos86.Barriers.LinearForms` | **0** | 2.15 s / 2,248,380 KB | (silent on success) |
| V32 | `leanchecker MathProofs.Erdos86.Barriers.HeavyDirections` | **0** | 1.90 s / 1,702,428 KB | (silent on success) |
| V33 | `leanchecker MathProofs.Erdos86.Barriers.QuadraticBias` | **0** | 2.14 s / 2,311,160 KB | (silent on success) |
| V34 | `leanchecker MathProofs.Erdos86.Barriers.QuadraticBarrier` | **0** | 2.12 s / 2,313,556 KB | (silent on success) |
| V35 | `leanchecker MathProofs.Erdos86.Barriers.Supersaturation` | **0** | 2.17 s / 2,252,636 KB | (silent on success) |
| V36 | `leanchecker MathProofs.Erdos86.Barriers.QuadraticApproximate` | **0** | 2.08 s / 2,314,652 KB | (silent on success) |
| V37 | `leanchecker MathProofs.Erdos86.Barriers.SpectralCosets` | **0** | 2.14 s / 2,315,132 KB | (silent on success) |
| V38 | `leanchecker MathProofs.Erdos86.Barriers.SpectralConditional` | **0** | 2.08 s / 2,314,544 KB | (silent on success) |
| V39 | `lake env lean <scratch>/audit/AxiomAuditBarriers5.lean` (Appendix I) | **0** | 2.37 s / 2,886,312 KB | (§15.6) |
| V39b | `lake env lean <scratch>/audit/OtherConsts.lean` (Appendix J.1) | **0** | – | six lines: `CosetData`, `CosetData.mk`, `CosetData.rec` and `IsBlockerSystem`, `.mk`, `.rec` (§15.6) |
| V40 | `grep -n -w -E "sorry\|admit\|native_decide\|axiom\|implemented_by\|extern\|unsafe\|opaque\|partial"` over the eighteen modules and `lean/Main.lean` | 1 (no match) | – | (no output) |
| V41 | `grep -n -E "set_option\|maxHeartbeats\|maxRecDepth"` over the eighteen modules | 1 (no match) | – | (no output) |
| V42 | `git diff --exit-code e81791393 HEAD --` the twelve unchanged barrier modules (`Cube`, `Seeds`, `Statements`, `C4Free`, `WeightBlocksExact`, `LayerSeed`, `LayerDensity`, `WeightBlocksDensity`, `TransitiveExact`, `TournamentRank`, `AffineCounting`, `TournamentCounting`), `NonOdd682.lean` and `NonOddVariants.lean` | **0** | – | (no output) |
| V43 | `python3 -I doccheck.py` over the eighteen modules (Appendix H) | 1 | – | `total declarations=299 undocumented=14` (§15.2) |

Notes on the table:
* **Warnings.** Every warning line in V2–V19 is Lake's module-system advisory, as in §12.6: no other warning line
  occurs.
  * Each module gets one advisory per Mathlib import: `CompleteBlocks` 2, `BlockAffineStability` 1,
    `GeneralAffineStability` 1, `OrderedRamsey` 4, `HeavyDirections` 4, `QuadraticBias` 5, `QuadraticBarrier` 1 and
    `Supersaturation` 1. The other ten import only project modules and get none.
  * The other advisories are for modules replayed as dependencies.
  * V20 has 859 lines that contain "warning", 441 of them advisories. No other warning line names an `Erdos86` file;
    the largest source is `Mathproofs/Combinatorics/Girth5Floor3v.lean`, with 133, as in §14.4.
* **V20.** Lake compiled the `c.o` objects of the eighteen modules, `Main` and the executable (21 `Built` lines).
  Every other module was up to date. Lake prints a `Replayed` line, with the stored messages, only for an up-to-date
  module whose build produced messages; V20 has 158 such lines.
* **Kernel replay (V21–V38)** used the same setup as §12.6:
  * an explicit module name;
  * `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0` and `timeout 900`;
  * a non-`--fresh` replay.
* **V39 and V39b** ran under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` and `timeout 900`.
  V39b lists the constants of `SpectralCosets` and `BlockingSquares` that are inductive types, constructors,
  recursors or quotient constants (§15.6).
* **V42** shows that the statement layer and the untouched proofs are unchanged since §14.
* **V43** exits 1 by design whenever a declaration has no docstring. Docstrings are not required, and §15.2 lists the 14
  declarations without one.
* **Development runs** (`logs/t4-*` other than `t4-mathlib-gs-grep`, 58 logs, 14:42:13Z–16:47:59Z). The same
  checks also ran while each module was written:
  * 51 builds, 5 of them of the default target. 7 builds exited 1, and each was fixed and rebuilt before its commit:
    * the first build of `AffineVariance` (an instance that failed to synthesize, a failed rewrite, an unknown name
      and follow-on errors), the second and third builds of `GeneralAffineStability` ("No goals to be solved", an
      `omega` goal, and an implicit argument that could not be synthesized) and the first build of `SpectralCosets`
      (a failed rewrite, two instances that failed to synthesize and a type mismatch);
    * after the heavy-direction lemmas moved, the builds of `HeavyDirections`, `QuadraticBarrier` and
      `QuadraticApproximate` stopped in `HeavyDirections`, with "unknown tactic": the new module lacked a tactic
      import. The reruns exited 0;
  * 6 quick axiom checks (`t4-quick-axioms7` to `12`). Every axiom list they printed was exactly the three
    standard axioms. `t4-quick-axioms12` exited 1: its scratch file imported only `SpectralConditional`, which after the move no longer imports
    `QuadraticBarrier`, so `quadratic_barrier` and `quadratic_rate` were unknown there. Its other four outputs were
    standard, and V39 covers both theorems;
  * the audit of Appendix I at 16:47:01Z, after commit `94d4c1244` (`t4-audit5-dev`, exit 0). Its output is
    identical to V39's, line for line.

  The final pass supersedes them.
* **Memory and disk.** Builds ran one at a time.
  * The largest peak RSS of a single-module build was 2,835,676 KB (V6). The largest of any Lean command in this
    tranche was 7,096,812 KB (`t4-dev-default5`, a development build of the default target).
  * At the end of the lane, 507 GB were free on `/` (the floor is 100 GB). About 18 of the 30 GB of memory were
    available.

### 15.5 CI (cross-reference only, not first-hand)

GitHub "Lean Action CI" (`leanprover/lean-action@v1`, which runs `lake build` of the default target) reported
`success` on both the push run and the pull-request run of each pushed head. Times are UTC.

| Commit | Push run | Pull-request run |
|---|---|---|
| `cda59f805` | 48568613254, `success` (14:30:29–14:49:24) | 48568621508, `success` (14:30:31–14:32:45) |
| `dfdfd4652` | 48573294112, `success` (14:53:13–14:55:25) | 48573312858, `success` (14:53:18–14:55:33) |
| `e5219f69b` | 48577077095, `success` (15:11:14–15:13:29) | 48577091695, `success` (15:11:17–15:13:52) |
| `4adbc621f` | 48583235507, `success` (15:40:14–15:42:34) | 48583257115, `success` (15:40:19–15:42:53) |
| `06404c623` | 48586567817, `success` (15:57:16–16:00:31) | 48586582574, `success` (15:57:20–15:59:30) |
| `bb752391a` | 48587599384, `success` (16:02:08–16:04:06) | 48587618140, `success` (16:02:14–16:05:13) |
| `fb8d663c9` | 48590706309, `success` (16:16:47–16:19:48) | 48590723310, `success` (16:16:52–16:19:29) |
| `5ffaa1321` | 48595723050, `success` (16:40:42–16:43:41) | 48595744844, `success` (16:40:48–16:43:21) |
| `94d4c1244` | 48596686072, `success` (16:45:17–16:47:38) | 48596701128, `success` (16:45:21–16:48:25) |
| `56b426b79` | 48597298294, `success` (16:48:12–16:51:00) | 48597314356, `success` (16:48:16–16:50:10) |

The twenty logs were fetched with `gh run view <id> --log`. None contains an `error:` line. For each run, the table
gives the cache status and the log lines described below it:

| Run | Cache | Lines |
|---|---|---|
| 48568613254 | not found | `Built …AffineStability (3.0s)`, `Built …BlockAffine (3.1s)`, `Built …BlockAffineStability (7.2s)`, `Built …BlockingSquares (4.0s)`, `Built …CompleteBlocks (2.7s)`, `Built Main (2.8s)`, `Built mathproofs:exe (2.7s)`, `Build completed successfully (18478 jobs).` |
| 48568621508 | restored | 2 other lane modules `Replayed`, `Built Main (3.5s)`, `Built mathproofs:exe (1.7s)`, `Build completed successfully (18478 jobs).` |
| 48573294112 | restored | `Built …AffineStability (3.4s)`, `Built …BlockAffine (3.6s)`, `Built …BlockAffineStability (8.0s)`, `Built …BlockingSquares (4.5s)`, `Built …CompleteBlocks (2.9s)`, `Built …GeneralAffineStability (3.4s)`, `Built …OutCliques (2.9s)`, `Built …SquareFreeAffine (2.9s)`, `Built Main (4.2s)`, `Built mathproofs:exe (1.9s)`, `Build completed successfully (18484 jobs).` |
| 48573312858 | restored | `Built …AffineStability (3.6s)`, `Built …BlockAffine (3.7s)`, `Built …BlockAffineStability (8.9s)`, `Built …BlockingSquares (4.6s)`, `Built …CompleteBlocks (3.2s)`, `Built …GeneralAffineStability (3.7s)`, `Built …OutCliques (3.3s)`, `Built …SquareFreeAffine (3.0s)`, `Built Main (4.9s)`, `Built mathproofs:exe (2.1s)`, `Build completed successfully (18484 jobs).` |
| 48577077095 | restored | `Built …AffineVariance (3.6s)`, `Built …GeneralAffineStability (3.1s)`, 2 other lane modules `Replayed`, `Built Main (4.4s)`, `Built mathproofs:exe (2.0s)`, `Build completed successfully (18486 jobs).` |
| 48577091695 | restored | `Built …AffineVariance (2.8s)`, `Built …GeneralAffineStability (2.3s)`, 2 other lane modules `Replayed`, `Built Main (3.5s)`, `Built mathproofs:exe (2.5s)`, `Build completed successfully (18486 jobs).` |
| 48583235507 | restored | `Built …LinearForms (2.5s)`, `Built …OrderedRamsey (1.4s)`, 3 other lane modules `Replayed`, `Built Main (3.7s)`, `Built mathproofs:exe (1.4s)`, `Build completed successfully (18490 jobs).` |
| 48583257115 | restored | `Built …LinearForms (2.6s)`, `Built …OrderedRamsey (1.4s)`, 3 other lane modules `Replayed`, `Built Main (3.0s)`, `Built mathproofs:exe (2.9s)`, `Build completed successfully (18490 jobs).` |
| 48586567817 | restored | `Built …LinearForms (3.3s)`, `Built …QuadraticBarrier (2.7s)`, `Built …QuadraticBias (3.7s)`, 4 other lane modules `Replayed`, `Built Main (4.3s)`, `Built mathproofs:exe (2.2s)`, `Build completed successfully (18494 jobs).` |
| 48586582574 | restored | `Built …LinearForms (4.2s)`, `Built …QuadraticBarrier (3.4s)`, `Built …QuadraticBias (4.9s)`, 4 other lane modules `Replayed`, `Built Main (4.6s)`, `Built mathproofs:exe (1.9s)`, `Build completed successfully (18494 jobs).` |
| 48587599384 | restored | `Built …QuadraticBarrier (4.6s)`, 5 other lane modules `Replayed`, `Built Main (4.8s)`, `Built mathproofs:exe (1.9s)`, `Build completed successfully (18494 jobs).` |
| 48587618140 | restored | `Built …QuadraticBarrier (3.1s)`, 5 other lane modules `Replayed`, `Built Main (4.0s)`, `Built mathproofs:exe (1.8s)`, `Build completed successfully (18494 jobs).` |
| 48590706309 | restored | `Built …LinearForms (3.6s)`, `Built …QuadraticApproximate (7.7s)`, `Built …QuadraticBarrier (3.3s)`, `Built …QuadraticBias (4.6s)`, `Built …Supersaturation (3.2s)`, 4 other lane modules `Replayed`, `Built Main (3.9s)`, `Built mathproofs:exe (2.1s)`, `Build completed successfully (18498 jobs).` |
| 48590723310 | restored | `Built …LinearForms (2.5s)`, `Built …QuadraticApproximate (5.0s)`, `Built …QuadraticBarrier (2.4s)`, `Built …QuadraticBias (3.3s)`, `Built …Supersaturation (2.4s)`, 4 other lane modules `Replayed`, `Built Main (3.7s)`, `Built mathproofs:exe (1.5s)`, `Build completed successfully (18498 jobs).` |
| 48595723050 | restored | `Built …QuadraticApproximate (3.0s)`, `Built …QuadraticBarrier (4.2s)`, `Built …QuadraticBias (6.1s)`, `Built …SpectralCosets (4.7s)`, `Built …Supersaturation (4.6s)`, 4 other lane modules `Replayed`, `Built Main (3.8s)`, `Built mathproofs:exe (1.8s)`, `Build completed successfully (18500 jobs).` |
| 48595744844 | restored | `Built …QuadraticApproximate (3.0s)`, `Built …QuadraticBarrier (3.0s)`, `Built …QuadraticBias (4.3s)`, `Built …SpectralCosets (3.4s)`, `Built …Supersaturation (3.5s)`, 4 other lane modules `Replayed`, `Built Main (3.8s)`, `Built mathproofs:exe (1.5s)`, `Build completed successfully (18500 jobs).` |
| 48596686072 | restored | `Built …HeavyDirections (2.0s)`, `Built …QuadraticApproximate (3.4s)`, `Built …QuadraticBarrier (2.9s)`, `Built …SpectralConditional (2.5s)`, 6 other lane modules `Replayed`, `Built Main (3.9s)`, `Built mathproofs:exe (1.5s)`, `Build completed successfully (18504 jobs).` |
| 48596701128 | restored | `Built …HeavyDirections (1.0s)`, `Built …QuadraticApproximate (3.7s)`, `Built …QuadraticBarrier (3.9s)`, `Built …SpectralConditional (3.4s)`, 6 other lane modules `Replayed`, `Built Main (3.6s)`, `Built mathproofs:exe (2.1s)`, `Build completed successfully (18504 jobs).` |
| 48597298294 | restored | `Built …SpectralConditional (2.9s)`, 8 other lane modules `Replayed`, `Built Main (4.1s)`, `Build completed successfully (18504 jobs).` |
| 48597314356 | restored | `Built …SpectralConditional (2.7s)`, 8 other lane modules `Replayed`, `Built Main (4.0s)`, `Build completed successfully (18504 jobs).` |

"Lines" lists the timed `Built` lines of the eighteen lane modules and the lines for `Main`, the executable and the
end of the build. Lake prints a `Replayed` line only for an up-to-date module whose build produced messages, here
module-system advisories. The table counts those lines for the other lane modules, so a module reused without
messages is not counted. The first push run after the merge (48568613254) found no `.lake` cache (`Cache not
found`) and compiled the repository's modules from source: all seventeen `Barriers` modules of §14, among them the
five that the lane later changed, which the row lists. The thirteen new modules did not exist yet. Every later run
restored a cache and recompiled the modules its commit changed or added, and the modules that import them. Since
the merge, the branch contains `master`, so the push and pull-request runs of each head report the same number of
jobs.

### 15.6 Axioms: **standard only**

The audit file is in Appendix I. It is Appendix G with these additions:
* imports of the thirteen new modules;
* nine `example` lines, which check that each new unconditional theorem has its proposition as its type;
* three `example` lines, which check the types `GreenSandersDir → Spectral_main`, `Spectral_main → Spectral_bounded`
  and `Spectral_main → Spectral_linear` of the conditional theorems;
* `#print` of:
  * the twelve propositions `Theorem5`, `Theorem6`, `Theorem6_particular`, the five `Theorem7` propositions and the
    four `Spectral` propositions;
  * the `Seeds` definitions behind them: `emptyDirections`, `dirCount`, `DirFunOfLinearForms`, `quadForm`,
    `DirQuadratic`, `DirFunOfCosets`, `fourierCoeff` and `algebraNorm`;
  * `GreenSandersDir`;
  * 22 definitions of the new modules;
* `#check` of 42 lemmas of the new modules;
* `#print axioms` of the twelve new theorems and of the same 42 lemmas;
* the thirteen new modules in the constant sweep.

Result:
* **`#print axioms`.** Each of the 111 theorems whose axioms are printed depends on exactly `propext`,
  `Classical.choice` and `Quot.sound`. They are the 57 theorems of §14.6, the twelve new theorems and the 42 lemmas.
* **Sweep.** It covers 980 constants in the 30 modules.
  * The 17 modules of §14.6 now have 616 constants, 14 more than the 602 there: `BlockingSquares` 74 → 77,
    `CompleteBlocks` 40 → 49, `BlockAffine` 39 → 40 and `AffineStability` 19 → 20. The other thirteen are
    unchanged.
  * The new modules have 364: `SquareFreeAffine` 23, `OutCliques` 34, `AffineVariance` 32, `GeneralAffineStability`
    24, `OrderedRamsey` 4, `LinearForms` 75, `HeavyDirections` 7, `QuadraticBias` 35, `QuadraticBarrier` 15,
    `Supersaturation` 40, `QuadraticApproximate` 4, `SpectralCosets` 65 and `SpectralConditional` 6.
  * It finds no axiom, opaque, unsafe or partial declaration, and no dependency on a non-standard axiom.
  * The three constants of kind "other" in `SpectralCosets` are the structure `CosetData`, its constructor and its
    recursor. Those of `BlockingSquares` are `IsBlockerSystem` and its constructor and recursor, as in §14.6. The
    listing of V39b (Appendix J.1) printed exactly these six:

    ```
    MathProofs.Erdos86.Barriers.SpectralCosets: MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.mk (constructor)
    MathProofs.Erdos86.Barriers.SpectralCosets: MathProofs.Erdos86.Barriers.SpectralCosets.CosetData (inductive)
    MathProofs.Erdos86.Barriers.SpectralCosets: MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.rec (recursor)
    MathProofs.Erdos86.Barriers.BlockingSquares: MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem.rec (recursor)
    MathProofs.Erdos86.Barriers.BlockingSquares: MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem (inductive)
    MathProofs.Erdos86.Barriers.BlockingSquares: MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem.mk (constructor)
    ```
* **`GreenSandersDir`** is printed in full below. It is a `def … : Prop`, which the sweep counts among the definitions
  of `SpectralConditional`; that module has no axiom. The conditional theorems take it as a hypothesis, and no
  theorem proves it.
* **Statements.** `#print` of the twelve propositions shows the statements of §12.4, unchanged. The `example` lines
  check that each new theorem has its proposition, or the stated implication, as its type.
* **Development audit.** The development audit (`t4-audit5-dev`) printed the same output, line for line.

Complete output (V39, `logs/final-39-*`):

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
constructor:
  MathProofs.Erdos86.Barriers.BlockingSquares.IsBlockerSystem.mk {n : ℕ} {a : Fin n → Fin n → ZMod 2}
    {C : Fin n → Finset (Fin n)} (diag : ∀ (k : Fin n), a k k = 0) (out : ∀ (i j : Fin n), j ∈ C i → a i j = 1)
    (back : ∀ (i j : Fin n), j ∈ C i → a j i = 0) : BlockingSquares.IsBlockerSystem a C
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
      BlockingSquares.InducesTournament a (C i) →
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
  {G : Finset (Fin n × Finset (Fin n))}, Set.InjOn (CompleteBlocks.pairCode G) ↑(CompleteBlocks.pairsAt a b D G)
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
      ∀ {i₀ : Fin n},
        BlockingSquares.InducesTournament a (C i₀) →
          CompleteBlocks.IsCompleteOn a D →
            affineSeed a b ⊆ G →
              G ⊆ cubeEdges n →
                SquareFree G →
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
        (∀ (i : Fin n), BlockingSquares.InducesTournament a (C i)) →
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
def MathProofs.Erdos86.Barriers.Theorem5 : Prop :=
∀ (n : ℕ) (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (G : Finset (Fin n × Finset (Fin n))),
  0 < n →
    SquareFree (affineSeed a b) →
      affineSeed a b ⊆ G →
        G ⊆ cubeEdges n →
          SquareFree G →
            density G ≤ 1 / 2 + ↑(emptyDirections (affineSeed a b)).card / (2 * ↑n) + (4 * Real.logb 2 ↑n + 11) / ↑n
def MathProofs.Erdos86.Barriers.Theorem6 : Prop :=
∀ (n : ℕ) (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (G : Finset (Fin n × Finset (Fin n))),
  0 < n →
    SquareFree (affineSeed a b) →
      G ⊆ cubeEdges n →
        SquareFree G →
          ∀ (K : ℕ),
            1 ≤ K →
              density G ≤
                1 / 2 + (↑(emptyDirections (affineSeed a b)).card + 1) / (2 * ↑n) -
                        deletionFraction (affineSeed a b) G +
                      √(deletionFraction (affineSeed a b) G) +
                    (2 * ↑K + 1) / ↑n +
                  4 * (1 + deletionFraction (affineSeed a b) G * (↑n - 1)) / ↑K
def MathProofs.Erdos86.Barriers.Theorem6_particular : Prop :=
∀ (n : ℕ) (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (G : Finset (Fin n × Finset (Fin n))),
  0 < n →
    SquareFree (affineSeed a b) →
      G ⊆ cubeEdges n →
        SquareFree G →
          density G ≤
            1 / 2 + ↑(emptyDirections (affineSeed a b)).card / (2 * ↑n) - deletionFraction (affineSeed a b) G +
                7 * √(deletionFraction (affineSeed a b) G + 1 / ↑n) +
              4 / ↑n
def MathProofs.Erdos86.Barriers.Theorem7_linearForms : Prop :=
∀ (r : ℕ),
  ∃ C,
    ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))),
      0 < n → G ⊆ cubeEdges n → SquareFree G → (∀ (i : Fin n), DirFunOfLinearForms G r i) → density G ≤ 1 / 2 + C / ↑n
def MathProofs.Erdos86.Barriers.Theorem7_quadratic : Prop :=
∀ (dim : ℕ → ℕ) (G : (t : ℕ) → Finset (Fin (dim t) × Finset (Fin (dim t)))),
  Filter.Tendsto dim Filter.atTop Filter.atTop →
    (∀ (t : ℕ), G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t) ∧ ∀ (i : Fin (dim t)), DirQuadratic (G t) i) →
      ∀ (ε : ℝ), 0 < ε → ∀ᶠ (t : ℕ) in Filter.atTop, density (G t) ≤ 1 / 2 + ε
def MathProofs.Erdos86.Barriers.Theorem7_constantGrowth : Prop :=
∃ c,
  ∀ (r : ℕ),
    1 ≤ r →
      ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))),
        0 < n →
          G ⊆ cubeEdges n →
            SquareFree G →
              (∀ (i : Fin n), DirFunOfLinearForms G r i) → density G ≤ 1 / 2 + 2 ^ (c * ↑r * 2 ^ (4 * r)) / ↑n
def MathProofs.Erdos86.Barriers.Theorem7_quadraticRate : Prop :=
∃ C,
  ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))),
    2 ≤ n →
      G ⊆ cubeEdges n →
        SquareFree G → (∀ (i : Fin n), DirQuadratic G i) → density G ≤ 1 / 2 + C * Real.log ↑n ^ (-(1 / 10))
def MathProofs.Erdos86.Barriers.Theorem7_approximate : Prop :=
∀ (dim : ℕ → ℕ) (G H : (t : ℕ) → Finset (Fin (dim t) × Finset (Fin (dim t)))),
  Filter.Tendsto dim Filter.atTop Filter.atTop →
    (∀ (t : ℕ),
        G t ⊆ cubeEdges (dim t) ∧
          SquareFree (G t) ∧ H t ⊆ cubeEdges (dim t) ∧ ∀ (i : Fin (dim t)), DirQuadratic (H t) i) →
      Filter.Tendsto (fun t => ↑(G t \ H t ∪ H t \ G t).card / (↑(dim t) * 2 ^ (dim t - 1))) Filter.atTop (nhds 0) →
        ∀ (ε : ℝ), 0 < ε → ∀ᶠ (t : ℕ) in Filter.atTop, density (G t) ≤ 1 / 2 + ε
def MathProofs.Erdos86.Barriers.Spectral_main : Prop :=
∀ (M η : ℝ),
  0 < η →
    ∃ C,
      ∀ (n : ℕ),
        ∀ G ⊆ cubeEdges n,
          SquareFree G → {i | (1 / 2 + η) * 2 ^ (n - 1) ≤ ↑(dirCount G i) ∧ algebraNorm G i ≤ M}.card ≤ C
def MathProofs.Erdos86.Barriers.Spectral_bounded : Prop :=
∀ (dim : ℕ → ℕ) (G : (t : ℕ) → Finset (Fin (dim t) × Finset (Fin (dim t)))) (M : ℝ),
  Filter.Tendsto dim Filter.atTop Filter.atTop →
    (∀ (t : ℕ), G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t) ∧ ∀ (i : Fin (dim t)), algebraNorm (G t) i ≤ M) →
      ∀ (ε : ℝ), 0 < ε → ∀ᶠ (t : ℕ) in Filter.atTop, density (G t) ≤ 1 / 2 + ε
def MathProofs.Erdos86.Barriers.Spectral_linear : Prop :=
∀ (M ε : ℝ),
  0 < ε →
    ε < 1 / 2 →
      ∃ N,
        ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))),
          N ≤ n → G ⊆ cubeEdges n → SquareFree G → 1 / 2 + ε ≤ density G → ε / 2 * ↑n ≤ ↑{i | M < algebraNorm G i}.card
def MathProofs.Erdos86.Barriers.Spectral_cosets : Prop :=
∀ (k : ℕ) (η : ℝ),
  0 < η →
    ∃ C,
      ∀ (n : ℕ),
        ∀ G ⊆ cubeEdges n,
          SquareFree G → {i | (1 / 2 + η) * 2 ^ (n - 1) ≤ ↑(dirCount G i) ∧ DirFunOfCosets G k i}.card ≤ C
def MathProofs.Erdos86.Barriers.emptyDirections : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Finset (Fin n) :=
fun {n} S => {i | ∀ (x : Finset (Fin n)), (i, x) ∉ S}
def MathProofs.Erdos86.Barriers.dirCount : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Fin n → ℕ :=
fun {n} G i => {x | (i, x) ∈ G}.card
def MathProofs.Erdos86.Barriers.DirFunOfLinearForms : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → ℕ → Fin n → Prop :=
fun {n} G r i => ∃ s ≤ r, ∃ L g, ∀ (x : Finset (Fin n)), i ∉ x → ((i, x) ∈ G ↔ g fun t => linForm (L t) x)
def MathProofs.Erdos86.Barriers.quadForm : {n : ℕ} →
  ZMod 2 → (Fin n → ZMod 2) → (Fin n → Fin n → ZMod 2) → Finset (Fin n) → ZMod 2 :=
fun {n} c₀ c Q x => c₀ + ∑ j ∈ x, c j + ∑ j ∈ x, ∑ k ∈ x, if j < k then Q j k else 0
def MathProofs.Erdos86.Barriers.DirQuadratic : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Fin n → Prop :=
fun {n} G i => ∃ c₀ c Q, ∀ (x : Finset (Fin n)), i ∉ x → ((i, x) ∈ G ↔ quadForm c₀ c Q x = 1)
def MathProofs.Erdos86.Barriers.DirFunOfCosets : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → ℕ → Fin n → Prop :=
fun {n} G k i =>
  ∃ m ≤ k,
    ∃ c L v g, ∀ (x : Finset (Fin n)), i ∉ x → ((i, x) ∈ G ↔ g fun t => ∀ (u : Fin (c t)), linForm (L t u) x = v t u)
def MathProofs.Erdos86.Barriers.fourierCoeff : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Fin n → Finset (Fin n) → ℝ :=
fun {n} G i S =>
  (∑ x ∈ (Finset.univ.erase i).powerset, (if (i, x) ∈ G then 1 else 0) * (-1) ^ (S ∩ x).card) / 2 ^ (n - 1)
def MathProofs.Erdos86.Barriers.algebraNorm : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Fin n → ℝ :=
fun {n} G i => ∑ S ∈ (Finset.univ.erase i).powerset, |fourierCoeff G i S|
def MathProofs.Erdos86.Barriers.GreenSandersDir : Prop :=
∀ (M : ℝ), ∃ k, ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))) (i : Fin n), algebraNorm G i ≤ M → DirFunOfCosets G k i
def MathProofs.Erdos86.Barriers.SquareFreeAffine.nonconstDirs : {n : ℕ} → (Fin n → Fin n → ZMod 2) → Finset (Fin n) :=
fun {n} a => {i | outNbrs a i ≠ ∅}
def MathProofs.Erdos86.Barriers.SquareFreeAffine.asymOut : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) → Fin n → Finset (Fin n) :=
fun {n} a i => {j | a i j = 1 ∧ a j i = 0}
def MathProofs.Erdos86.Barriers.OutCliques.maxOutClique : {n : ℕ} → (Fin n → Fin n → ZMod 2) → Fin n → Finset (Fin n) :=
fun {n} a i => ⋯.choose
def MathProofs.Erdos86.Barriers.OutCliques.addedDirs : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) → (Fin n → ZMod 2) → Finset (Fin n × Finset (Fin n)) → Finset (Fin n) → Finset (Fin n) :=
fun {n} a b G v => Finset.image Prod.fst (CompleteBlocks.addedAt a b (SquareFreeAffine.nonconstDirs a) G v)
def MathProofs.Erdos86.Barriers.AffineVariance.ncOut : {n : ℕ} → (Fin n → Fin n → ZMod 2) → Fin n → Finset (Fin n) :=
fun {n} a i => {j ∈ SquareFreeAffine.asymOut a i | outNbrs a j ≠ ∅}
def MathProofs.Erdos86.Barriers.AffineVariance.formSign : {n : ℕ} →
  (Fin n → Fin n → ZMod 2) → (Fin n → ZMod 2) → Fin n → Finset (Fin n) → ℤ :=
fun {n} a b j x => if b j + linForm (a j) x = 1 then 1 else -1
def MathProofs.Erdos86.Barriers.AffineVariance.highDirs : {n : ℕ} → (Fin n → Fin n → ZMod 2) → ℕ → Finset (Fin n) :=
fun {n} a K => {i ∈ SquareFreeAffine.nonconstDirs a | K ≤ (AffineVariance.ncOut a i).card}
def MathProofs.Erdos86.Barriers.AffineVariance.lowDirs : {n : ℕ} → (Fin n → Fin n → ZMod 2) → ℕ → Finset (Fin n) :=
fun {n} a K => {i ∈ SquareFreeAffine.nonconstDirs a | (AffineVariance.ncOut a i).card < K}
def MathProofs.Erdos86.Barriers.LinearForms.IsRep : {n r : ℕ} →
  Finset (Fin n × Finset (Fin n)) → Fin n → (Fin r → Fin n → ZMod 2) → ((Fin r → ZMod 2) → Bool) → Prop :=
fun {n r} G i L g =>
  LinearForms.col L i = 0 ∧ ∀ (x : Finset (Fin n)), i ∉ x → ((i, x) ∈ G ↔ g (LinearForms.state L x) = true)
def MathProofs.Erdos86.Barriers.LinearForms.denseBound : ℕ → ℕ :=
fun r => (4 ^ r + 1) ^ (4 ^ r * (2 ^ r + 2) + 1)
def MathProofs.Erdos86.Barriers.LinearForms.denseDirs : {n : ℕ} → Finset (Fin n × Finset (Fin n)) → Finset (Fin n) :=
fun {n} G => {k | 2 ^ n < 4 * {x | (k, x) ∈ G}.card}
def MathProofs.Erdos86.Barriers.QuadraticBias.sgn : ZMod 2 → ℤ :=
fun z => if z = 0 then 1 else -1
def MathProofs.Erdos86.Barriers.QuadraticBias.IsPolar : {n : ℕ} →
  ((Fin n → ZMod 2) → ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2) → Prop :=
fun {n} q M => ∀ (u v : Fin n → ZMod 2), q (u + v) = q u + q v + q 0 + u ⬝ᵥ M.mulVec v
def MathProofs.Erdos86.Barriers.QuadraticBarrier.formsBound : ℝ → ℕ :=
fun η => Nat.log 2 ⌊1 / (2 * η) ^ 2⌋₊ + 1
def MathProofs.Erdos86.Barriers.HeavyDirections.heavyDirs : {n : ℕ} →
  Finset (Fin n × Finset (Fin n)) → ℝ → Finset (Fin n) :=
fun {n} G η => {k | (1 / 2 + η) * 2 ^ (n - 1) ≤ ↑(dirCount G k)}
def MathProofs.Erdos86.Barriers.Supersaturation.fullSquares : {n : ℕ} →
  Finset (Fin n × Finset (Fin n)) → Fin n → Fin n → Finset (Finset (Fin n)) :=
fun {n} G i j => {y | i ∉ y ∧ j ∉ y ∧ IsFullSquare G i j y}
def MathProofs.Erdos86.Barriers.Supersaturation.superBound : ℕ → ℕ :=
fun r => (4 ^ r + 1) ^ (4 ^ r * (2 ^ (r + 1) + 2) + 1)
def MathProofs.Erdos86.Barriers.SpectralCosets.InCoset : {n c : ℕ} →
  Matrix (Fin c) (Fin n) (ZMod 2) → (Fin c → ZMod 2) → Finset (Fin n) → Prop :=
fun {n c} L v x => ∀ (u : Fin c), linForm (L u) x = v u
def MathProofs.Erdos86.Barriers.SpectralCosets.sysRank : {n c : ℕ} → Matrix (Fin c) (Fin n) (ZMod 2) → ℕ :=
fun {n c} L => Module.finrank (ZMod 2) ↥L.mulVecLin.range
structure MathProofs.Erdos86.Barriers.SpectralCosets.CosetData (n k : ℕ) : Type
number of parameters: 2
fields:
  MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.m : Fin n → ℕ
  MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.c : (i : Fin n) → Fin (self.m i) → ℕ
  MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.L : (i : Fin n) →
      (t : Fin (self.m i)) → Matrix (Fin (self.c i t)) (Fin n) (ZMod 2)
  MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.v : (i : Fin n) →
      (t : Fin (self.m i)) → Fin (self.c i t) → ZMod 2
  MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.g : (i : Fin n) → (Fin (self.m i) → Prop) → Prop
  MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.hm : ∀ (i : Fin n), self.m i ≤ k
constructor:
  MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.mk {n k : ℕ} (m : Fin n → ℕ) (c : (i : Fin n) → Fin (m i) → ℕ)
    (L : (i : Fin n) → (t : Fin (m i)) → Matrix (Fin (c i t)) (Fin n) (ZMod 2))
    (v : (i : Fin n) → (t : Fin (m i)) → Fin (c i t) → ZMod 2) (g : (i : Fin n) → (Fin (m i) → Prop) → Prop)
    (hm : ∀ (i : Fin n), m i ≤ k) : SpectralCosets.CosetData n k
def MathProofs.Erdos86.Barriers.SpectralCosets.gapSeq : ℕ → ℝ → ℕ → ℕ :=
fun k η x => Nat.brecOn x (SpectralCosets.gapSeq._f k η)
def MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.Meets : {n k : ℕ} →
  SpectralCosets.CosetData n k → ℝ → Fin n → ℕ → Prop :=
fun {n k} C η i j =>
  ∃ t,
    SpectralCosets.gapSeq k η j ≤ SpectralCosets.sysRank (C.L i t) ∧
      SpectralCosets.sysRank (C.L i t) < SpectralCosets.gapSeq k η (j + 1)
@SquareFreeAffine.affineSeed_zeroDiag : ∀ {n : ℕ} (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2),
  affineSeed (SquareFreeAffine.zeroDiag a) b = affineSeed a b
@SquareFreeAffine.emptyDirections_affineSeed : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    ∀ (b : Fin n → ZMod 2), emptyDirections (affineSeed a b) = {i | outNbrs a i = ∅ ∧ b i = 0}
@SquareFreeAffine.card_full_le_one : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2},
  SquareFree (affineSeed a b) → {i | outNbrs a i = ∅ ∧ b i = 1}.card ≤ 1
@SquareFreeAffine.add_eq_one_of_squareFree : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    SquareFree (affineSeed a b) →
      ∀ {i j : Fin n},
        i ≠ j →
          a i j = 0 →
            a j i = 0 →
              outNbrs a i ≠ ∅ →
                outNbrs a j ≠ ∅ → ∀ (x : Finset (Fin n)), b i + linForm (a i) x + (b j + linForm (a j) x) = 1
@SquareFreeAffine.not_unlinked_at_vertex : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    SquareFree (affineSeed a b) →
      ∀ {i j : Fin n},
        i ≠ j →
          a i j = 0 →
            a j i = 0 →
              outNbrs a i ≠ ∅ →
                outNbrs a j ≠ ∅ →
                  ∀ {v : Finset (Fin n)}, (i, v.erase i) ∉ affineSeed a b → (j, v.erase j) ∉ affineSeed a b → False
@OutCliques.isBlockerSystem_maxOutClique : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) → BlockingSquares.IsBlockerSystem a (OutCliques.maxOutClique a)
@OutCliques.exists_king : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    ∀ {I : Finset (Fin n)},
      BlockingSquares.InducesTournament a I → I.Nonempty → ∃ i ∈ I, I.card ≤ 2 * {j ∈ I | a i j = 1}.card + 1
@OutCliques.card_addedAt_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {G : Finset (Fin n × Finset (Fin n))},
  (∀ (k : Fin n), a k k = 0) →
    SquareFree (affineSeed a b) →
      affineSeed a b ⊆ G →
        SquareFree G →
          ∀ (T : ℕ) (v : Finset (Fin n)),
            (CompleteBlocks.addedAt a b (SquareFreeAffine.nonconstDirs a) G v).card ≤
              T +
                ∑ e ∈ CompleteBlocks.addedAt a b (SquareFreeAffine.nonconstDirs a) G v,
                  (2 * (OutCliques.maxOutClique a e.1).card + 1 - T)
@OutCliques.card_addedIn_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {G : Finset (Fin n × Finset (Fin n))},
  0 < n →
    (∀ (k : Fin n), a k k = 0) →
      SquareFree (affineSeed a b) →
        affineSeed a b ⊆ G →
          G ⊆ cubeEdges n →
            SquareFree G →
              ∀ {t : ℕ},
                n ≤ 2 ^ t →
                  (CompleteBlocks.addedIn a b (SquareFreeAffine.nonconstDirs a) G).card ≤ (4 * t + 5) * 2 ^ (n - 1)
@AffineVariance.isBlockerSystem_ncOut : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) → BlockingSquares.IsBlockerSystem a (AffineVariance.ncOut a)
@AffineVariance.sum_formSign_mul_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    SquareFree (affineSeed a b) →
      ∀ {j k : Fin n},
        j ≠ k →
          outNbrs a j ≠ ∅ → outNbrs a k ≠ ∅ → ∑ x, AffineVariance.formSign a b j x * AffineVariance.formSign a b k x ≤ 0
@AffineVariance.card_filter_mul_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2},
  (∀ (k : Fin n), a k k = 0) →
    SquareFree (affineSeed a b) →
      ∀ {O : Finset (Fin n)},
        (∀ j ∈ O, outNbrs a j ≠ ∅) →
          {x | 4 * {j ∈ O | b j + linForm (a j) x = 1}.card ≤ O.card}.card * O.card ≤ 4 * 2 ^ n
@AffineVariance.card_high_mul_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {G : Finset (Fin n × Finset (Fin n))},
  0 < n →
    (∀ (k : Fin n), a k k = 0) →
      SquareFree (affineSeed a b) →
        G ⊆ cubeEdges n →
          SquareFree G →
            ∀ (K : ℕ),
              K * (CompleteBlocks.addedIn a b (AffineVariance.highDirs a K) G).card ≤
                4 * n * 2 ^ (n - 1) + 4 * ((n - 1) * (affineSeed a b \ G).card)
@AffineVariance.card_low_sq_le : ∀ {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {G : Finset (Fin n × Finset (Fin n))},
  0 < n →
    (∀ (k : Fin n), a k k = 0) →
      SquareFree (affineSeed a b) →
        G ⊆ cubeEdges n →
          SquareFree G →
            ∀ (K : ℕ),
              (CompleteBlocks.addedIn a b (AffineVariance.lowDirs a K) G).card ^ 2 ≤
                2 ^ (n - 1) *
                  (n * (affineSeed a b \ G).card +
                    (2 * K + 1) * (CompleteBlocks.addedIn a b (AffineVariance.lowDirs a K) G).card)
GeneralAffineStability.noDeletions_arith : ∀ (N m z g s A t L : ℝ),
  0 < N →
    0 < m →
      g ≤ s + z * m + A →
        2 * s + z * m ≤ (N + 1) * m →
          A ≤ (4 * t + 5) * m → t ≤ L + 1 → g / (N * m) ≤ 1 / 2 + z / (2 * N) + (4 * L + 11) / N
GeneralAffineStability.stability_arith : ∀ (N m z g s r h l K : ℝ),
  0 < N →
    0 < m →
      0 < K →
        0 ≤ r →
          g + r ≤ s + z * m + h + l →
            2 * s + z * m ≤ (N + 1) * m →
              K * h ≤ 4 * N * m + 4 * ((N - 1) * r) →
                l ^ 2 ≤ m * (N * r + (2 * K + 1) * l) →
                  g / (N * m) ≤
                    1 / 2 + (z + 1) / (2 * N) - r / (N * m) + √(r / (N * m)) + (2 * K + 1) / N +
                      4 * (1 + r / (N * m) * (N - 1)) / K
GeneralAffineStability.particular_arith : ∀ (N z δ : ℝ) (K : ℕ),
  0 < N →
    0 ≤ δ →
      N * √(δ + 1 / N) ≤ ↑K →
        ↑K < N * √(δ + 1 / N) + 1 →
          1 / 2 + (z + 1) / (2 * N) - δ + √δ + (2 * ↑K + 1) / N + 4 * (1 + δ * (N - 1)) / ↑K ≤
            1 / 2 + z / (2 * N) - δ + 7 * √(δ + 1 / N) + 4 / N
@OrderedRamsey.exists_homogeneous : ∀ {α : Type u_1} {κ : Type u_2} [inst : LinearOrder α] [inst_1 : Fintype κ]
  [DecidableEq κ] [Nonempty κ] (χ : α → α → κ) (M : ℕ) (X : Finset α),
  (Fintype.card κ + 1) ^ (Fintype.card κ * M + 1) ≤ X.card →
    ∃ I ⊆ X, M < I.card ∧ ∃ c0, ∀ k ∈ I, ∀ l ∈ I, k < l → χ k l = c0
@LinearForms.exists_isRep : ∀ {n r : ℕ} {G : Finset (Fin n × Finset (Fin n))} {i : Fin n},
  DirFunOfLinearForms G r i → ∃ L g, LinearForms.IsRep G i L g
@LinearForms.card_le_of_homogeneous : ∀ {n r : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  SquareFree G →
    ∀ {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool} {I : Finset (Fin n)},
      (∀ k ∈ I, LinearForms.IsRep G k (L k) (g k)) →
        (∀ k ∈ I, 2 ^ n < 2 * {x | g k (LinearForms.state (L k) x) = true}.card) →
          ∀ {a b : Fin r → ZMod 2},
            (∀ k ∈ I, ∀ l ∈ I, k < l → LinearForms.col (L k) l = a ∧ LinearForms.col (L l) k = b) → I.card ≤ 2 ^ r + 2
@LinearForms.card_lt_of_isRep : ∀ {n r : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  G ⊆ cubeEdges n →
    SquareFree G →
      ∀ {S : Finset (Fin n)},
        S ⊆ LinearForms.denseDirs G →
          ∀ {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool},
            (∀ k ∈ S, LinearForms.IsRep G k (L k) (g k)) → S.card < LinearForms.denseBound r
@LinearForms.density_le_of_dirFun : ∀ {n r : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  0 < n →
    G ⊆ cubeEdges n →
      SquareFree G → (∀ (i : Fin n), DirFunOfLinearForms G r i) → density G ≤ 1 / 2 + ↑(LinearForms.denseBound r) / ↑n
LinearForms.denseBound_le : ∀ (r : ℕ), 1 ≤ r → LinearForms.denseBound r ≤ 2 ^ (9 * r * 2 ^ (4 * r))
@QuadraticBias.sq_sum_sgn_le : ∀ {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2} {M : Matrix (Fin n) (Fin n) (ZMod 2)},
  QuadraticBias.IsPolar q M → (∑ v, QuadraticBias.sgn (q v)) ^ 2 ≤ 2 ^ n * ↑{h | M.mulVec h = 0}.card
@QuadraticBias.card_ker_mul : ∀ {n c : ℕ} (M : Matrix (Fin c) (Fin n) (ZMod 2)),
  {h | M.mulVec h = 0}.card * 2 ^ Module.finrank (ZMod 2) ↥M.mulVecLin.range = 2 ^ n
@QuadraticBias.exists_factor : ∀ {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2} {M : Matrix (Fin n) (Fin n) (ZMod 2)},
  QuadraticBias.IsPolar q M → ∃ l ℓ F, ∀ (v : Fin n → ZMod 2), q v = l ⬝ᵥ v + F fun t => ℓ t ⬝ᵥ v
@QuadraticBias.exists_dirFun_of_quadratic : ∀ {n : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  G ⊆ cubeEdges n →
    ∀ {i : Fin n},
      DirQuadratic G i →
        ∀ {η : ℝ},
          0 < η →
            (1 / 2 + η) * 2 ^ (n - 1) ≤ ↑{x | (i, x) ∈ G}.card →
              ∃ d, 2 ^ d * (2 * η) ^ 2 ≤ 1 ∧ DirFunOfLinearForms G (d + 1) i
@HeavyDirections.density_le_one : ∀ {n : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  0 < n → G ⊆ cubeEdges n → density G ≤ 1
@HeavyDirections.density_le_heavy : ∀ {n : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  0 < n → G ⊆ cubeEdges n → ∀ {η : ℝ}, 0 ≤ η → density G ≤ 1 / 2 + η + ↑(HeavyDirections.heavyDirs G η).card / ↑n
@QuadraticBarrier.exists_isRep_heavy : ∀ {n : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  G ⊆ cubeEdges n →
    (∀ (i : Fin n), DirQuadratic G i) →
      ∀ {η : ℝ}, 0 < η → ∃ L g, ∀ k ∈ HeavyDirections.heavyDirs G η, LinearForms.IsRep G k (L k) (g k)
@QuadraticBarrier.density_le_of_quadratic : ∀ {n : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  0 < n →
    G ⊆ cubeEdges n →
      SquareFree G →
        (∀ (i : Fin n), DirQuadratic G i) →
          ∀ {η : ℝ}, 0 < η → density G ≤ 1 / 2 + η + ↑(LinearForms.denseBound (QuadraticBarrier.formsBound η)) / ↑n
@QuadraticBarrier.denseBound_formsBound_le : ∀ {η : ℝ},
  0 < η → η ≤ 1 / 2 → ↑(LinearForms.denseBound (QuadraticBarrier.formsBound η)) ≤ 2 ^ (9 / (32 * η ^ 10))
@Supersaturation.two_pow_le_sixteen_mul_sum : ∀ {n r : ℕ} {G : Finset (Fin n × Finset (Fin n))}
  {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool} {I : Finset (Fin n)},
  (∀ k ∈ I, LinearForms.IsRep G k (L k) (g k)) →
    (∀ k ∈ I, 2 ^ n < 2 * {x | g k (LinearForms.state (L k) x) = true}.card) →
      ∀ {a b : Fin r → ZMod 2},
        (∀ k ∈ I, ∀ l ∈ I, k < l → LinearForms.col (L k) l = a ∧ LinearForms.col (L l) k = b) →
          2 ^ (r + 1) + 2 < I.card → 2 ^ n ≤ 16 * ∑ kl ∈ I.offDiag, (Supersaturation.fullSquares G kl.1 kl.2).card
@Supersaturation.mul_le_of_forall_powersetCard : ∀ {ι : Type u_1} [DecidableEq ι] {D : Finset ι} {K : ℕ},
  2 ≤ K →
    K ≤ D.card →
      ∀ (f : ι × ι → ℕ) {A : ℕ},
        (∀ S ∈ Finset.powersetCard K D, A ≤ ∑ kl ∈ S.offDiag, f kl) →
          D.card * (D.card - 1) * A ≤ K * (K - 1) * ∑ kl ∈ D.offDiag, f kl
@Supersaturation.sum_card_fullSquares_le : ∀ {n : ℕ} {G H : Finset (Fin n × Finset (Fin n))},
  SquareFree G →
    ∀ (D : Finset (Fin n)), ∑ kl ∈ D.offDiag, (Supersaturation.fullSquares H kl.1 kl.2).card ≤ 2 * D.card * (H \ G).card
@Supersaturation.mul_two_pow_le : ∀ {n r : ℕ} {G H : Finset (Fin n × Finset (Fin n))},
  H ⊆ cubeEdges n →
    SquareFree G →
      ∀ {D : Finset (Fin n)},
        D ⊆ LinearForms.denseDirs H →
          ∀ {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool},
            (∀ k ∈ D, LinearForms.IsRep H k (L k) (g k)) →
              Supersaturation.superBound r ≤ D.card →
                D.card * (D.card - 1) * 2 ^ n ≤
                  Supersaturation.superBound r * (Supersaturation.superBound r - 1) * (32 * D.card * (H \ G).card)
@QuadraticApproximate.density_le_of_approx : ∀ {n : ℕ} {G H : Finset (Fin n × Finset (Fin n))},
  0 < n →
    SquareFree G →
      H ⊆ cubeEdges n →
        (∀ (i : Fin n), DirQuadratic H i) →
          ∀ {η δ : ℝ},
            0 < η →
              ↑(G \ H ∪ H \ G).card ≤ δ * (↑n * 2 ^ (n - 1)) →
                16 * ↑(Supersaturation.superBound (QuadraticBarrier.formsBound η)) ^ 2 * δ ≤ η →
                  density G ≤
                    1 / 2 + 2 * η + (↑(Supersaturation.superBound (QuadraticBarrier.formsBound η)) + 1) / ↑n + δ
@SpectralCosets.card_inCoset_mul_le : ∀ {n c : ℕ} (L : Matrix (Fin c) (Fin n) (ZMod 2)) (v : Fin c → ZMod 2),
  {x | SpectralCosets.InCoset L v x}.card * 2 ^ SpectralCosets.sysRank L ≤ 2 ^ n
@SpectralCosets.exists_forms : ∀ {n c : ℕ} (L : Matrix (Fin c) (Fin n) (ZMod 2)) (v : Fin c → ZMod 2),
  ∃ ℓ F, ∀ (x : Finset (Fin n)), SpectralCosets.InCoset L v x ↔ F fun s => linForm (ℓ s) x
@SpectralCosets.card_le_of_gap : ∀ {n k : ℕ} {G : Finset (Fin n × Finset (Fin n))},
  G ⊆ cubeEdges n →
    SquareFree G →
      ∀ (C : SpectralCosets.CosetData n k) {D : Finset (Fin n)},
        (∀ i ∈ D, ∀ (x : Finset (Fin n)), i ∉ x → ((i, x) ∈ G ↔ C.pred i x)) →
          ∀ {lo up : ℕ},
            (∀ i ∈ D,
                ∀ (t : Fin (C.m i)), SpectralCosets.sysRank (C.L i t) < lo ∨ up ≤ SpectralCosets.sysRank (C.L i t)) →
              ∀ {η : ℝ},
                (∀ i ∈ D, (1 / 2 + η) * 2 ^ (n - 1) ≤ ↑(dirCount G i)) →
                  2 * ↑k < η * 2 ^ up →
                    64 * Supersaturation.superBound (k * lo) ^ 2 * k < 2 ^ up →
                      D.card ≤ Supersaturation.superBound (k * lo)
@SpectralCosets.CosetData.card_meets_le : ∀ {n k : ℕ} (C : SpectralCosets.CosetData n k) (η : ℝ) (i : Fin n)
  (J : Finset ℕ), (Finset.filter (C.Meets η i) J).card ≤ k
@SpectralCosets.card_le : ∀ {n k : ℕ} {η : ℝ},
  0 < η →
    ∀ {G : Finset (Fin n × Finset (Fin n))},
      G ⊆ cubeEdges n →
        SquareFree G →
          ∀ {T : Finset (Fin n)},
            (∀ i ∈ T, (1 / 2 + η) * 2 ^ (n - 1) ≤ ↑(dirCount G i) ∧ DirFunOfCosets G k i) →
              T.card ≤ 2 * ∑ j ∈ Finset.range (2 * k + 1), Supersaturation.superBound (k * SpectralCosets.gapSeq k η j)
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
'MathProofs.Erdos86.Barriers.SquareFreeAffine.affineSeed_zeroDiag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.SquareFreeAffine.emptyDirections_affineSeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.SquareFreeAffine.card_full_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.SquareFreeAffine.add_eq_one_of_squareFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.SquareFreeAffine.not_unlinked_at_vertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.OutCliques.isBlockerSystem_maxOutClique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.OutCliques.exists_king' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.OutCliques.card_addedAt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.OutCliques.card_addedIn_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.AffineVariance.isBlockerSystem_ncOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.AffineVariance.sum_formSign_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.AffineVariance.card_filter_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.AffineVariance.card_high_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.AffineVariance.card_low_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.GeneralAffineStability.noDeletions_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GeneralAffineStability.stability_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GeneralAffineStability.particular_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.OrderedRamsey.exists_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.LinearForms.exists_isRep' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.LinearForms.card_le_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.LinearForms.card_lt_of_isRep' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.LinearForms.density_le_of_dirFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.LinearForms.denseBound_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.QuadraticBias.sq_sum_sgn_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.QuadraticBias.card_ker_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.QuadraticBias.exists_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.QuadraticBias.exists_dirFun_of_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.HeavyDirections.density_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.HeavyDirections.density_le_heavy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.QuadraticBarrier.exists_isRep_heavy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.QuadraticBarrier.density_le_of_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.QuadraticBarrier.denseBound_formsBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.Supersaturation.two_pow_le_sixteen_mul_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.Supersaturation.mul_le_of_forall_powersetCard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.Supersaturation.sum_card_fullSquares_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.Supersaturation.mul_two_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.QuadraticApproximate.density_le_of_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.SpectralCosets.card_inCoset_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.SpectralCosets.exists_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.SpectralCosets.card_le_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.SpectralCosets.CosetData.card_meets_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.SpectralCosets.card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.general_affine_noDeletions' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.general_affine_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.general_affine_particular' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.linearForms_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.linearForms_constantGrowth' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.quadratic_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.quadratic_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.quadratic_approximate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.spectral_cosets' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.spectral_main_of_greenSanders' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.spectral_bounded_of_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.spectral_linear_of_main' depends on axioms: [propext, Classical.choice, Quot.sound]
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
MathProofs.Erdos86.Barriers.BlockingSquares: 77 constants (theorems 60, defs 14, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.AffineStability: 20 constants (theorems 20, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.CompleteBlocks: 49 constants (theorems 43, defs 6, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.BlockAffine: 40 constants (theorems 37, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.BlockAffineStability: 16 constants (theorems 16, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.SquareFreeAffine: 23 constants (theorems 20, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.OutCliques: 34 constants (theorems 30, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.AffineVariance: 32 constants (theorems 28, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.GeneralAffineStability: 24 constants (theorems 24, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.OrderedRamsey: 4 constants (theorems 4, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.LinearForms: 75 constants (theorems 68, defs 7, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.HeavyDirections: 7 constants (theorems 6, defs 1, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.QuadraticBias: 35 constants (theorems 28, defs 7, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.QuadraticBarrier: 15 constants (theorems 14, defs 1, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.Supersaturation: 40 constants (theorems 35, defs 5, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.QuadraticApproximate: 4 constants (theorems 4, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.SpectralCosets: 65 constants (theorems 36, defs 26, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.SpectralConditional: 6 constants (theorems 5, defs 1, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
total constants swept: 980
```

### 15.7 Paper revision

`preprints/erdos86-q8-nonodd-682/paper.tex` was revised again in place: 1,099 → 1,518 lines (494 insertions, 75
deletions), 19 → 26 pages.

* **Front matter.** The title, and the PDF title metadata, now end "… a non-odd-square 682-edge subgraph of Q8 and nine
  construction barriers". The date line is unchanged.
* **Abstract, introduction, "Provenance and scope".**
  * They now name nine barriers, and state the bounds of the unnumbered theorem, Theorem 6, Theorem 7 and the coset
    form.
  * The abstract says that Lean derives the three remaining Fourier-spectral claims from a consequence of the
    Green–Sanders theorem, taken as an explicit hypothesis, and that those claims are not proved and not claimed.
  * The provenance paragraph cites Theorems 1–4, 6 and 7 of PROOF.md, its unnumbered theorem, WEIGHT-BLOCKS.md and the
    coset form of SPECTRAL.md. It names the algebra-norm form of SPECTRAL.md as resting on Green–Sanders, not proved
    in Lean and not claimed.
* **Section 7, now "Nine construction barriers in every dimension".**
  * New Definition 7.2 defines edge rules: Boolean functions of `r` linear forms, quadratic rules, Boolean functions
    of membership in `k` affine cosets, `k₀(S)`, and the Fourier coefficients and algebra norm of an edge rule.
  * New Theorems 7.7 (the unnumbered theorem), 7.8(a)–(b) (Theorem 6), 7.9(a)–(e) (Theorem 7, with the Lean constants
    `C_r`, `c = 9` and `C = 2`) and 7.11 (the coset form, with the Lean constant `C(k, η)`).
  * Renumbering: the WEIGHT-BLOCKS.md theorem is now Theorem 7.10, the rank step Lemma 7.12 and the bridge
    Proposition 7.13. New Proposition 7.14 is the conditional reduction.
  * Proofs: the paragraph of exceptions names the single threshold (7.7), the smaller homogeneous groups (7.9) and the
    sum in place of a maximum (7.11). New sketches follow the Lean route of §15.3.
  * §7.4: the module paragraph counts thirty modules and names the new supporting modules. New listings give the
    eight definitions behind Definition 7.2, the nine new propositions and the nine new theorem lines.
    `Real.logb 2` and `Real.log` are explained.
  * §7.5: a new "Fourth revision" paragraph gives this lane's commits, the unchanged statements, the builds, the axioms
    (111 theorems, 980 constants), the scans and the kernel replays. Table 2 has twelve new rows; the three
    conditional ones sit below a rule, and the caption says that their hypotheses are not proved.
  * Trust base: absolute values and logarithms join the definitions it relies on. Definition 7.2, Theorems 7.7–7.9
    and 7.11 and Proposition 7.14 join the Lean statements whose reading is checked by hand.
  * §7.6 is rewritten. It names the three unproved `Spectral` propositions and states (GS) with the Green–Sanders
    references. Proposition 7.14 is marked "conditional on (GS)". The section lists `Spectral_main`,
    `Spectral_bounded`, `Spectral_linear`, `GreenSandersDir` and the three conditional theorem lines, and says that
    (GS) is neither an axiom nor a `Statements` proposition.
* **Section 8 (Scope).** It now names the nine barrier theorems (7.3–7.11), Lemma 7.12, Proposition 7.13 and the
  conditional Proposition 7.14, and lists the new classes of graphs. The claims of §7.6, (GS) and the 683-edge
  exclusions are not claimed.
* **References.** Two were added:
  * B. Green and T. Sanders, *A quantitative version of the idempotent theorem in harmonic analysis*, Ann. of Math. (2)
    168 (2008), 1025–1054;
  * B. Green and T. Sanders, *Boolean functions with small spectral norm*, Geom. Funct. Anal. 18 (2008), 144–162,
    arXiv:math/0605524.

  The data were checked by web search against the Annals and Springer pages and arXiv.
* **No overclaim.**
  * The paper claims exactly the Section 3 certificate, Theorems 7.3–7.11, Lemma 7.12 and Proposition 7.13, and
    Proposition 7.14 as a conditional statement.
  * Table 2 ties each result of Section 7 to a named Lean theorem.
  * Section 7.6 names the three unproved propositions and the hypothesis.
* **Listings check** (`logs/paper4-03-*`). The checker is `listing_check4.py`: §13.7's `listing_check3.py` with three
  more symbol substitutions, shown in the diff below. Its SHA-256 is
  `71bd28ea3b21236271622cccbdc57d67f5c1dd0f9a639ff5b651d45dd4e0b70a`. On the final worktree it reports
  `blocks=10 declarations=99 verbatim=99 leftover TeX macros=[]` and exits 0.

  ```
  $ diff listing_check3.py listing_check4.py
  18c18
  <         (r"\IOTA{}", "ι"), (r"\SIGMA{}", "σ"),
  ---
  >         (r"\IOTA{}", "ι"), (r"\SIGMA{}", "σ"), (r"\CAP{}", "∩"), (r"\ETA{}", "η"), (r"\ZEROSUB{}", "₀"),
  ```
* **Negative control** (`logs/paper4-04-*`). A scratch copy of the final `paper.tex` had exactly one edit, made by
  `sed`: `+ 11) / n` became `+ 12) / n` in the listing of `Theorem5`. On that copy the checker printed
  `MISS def Theorem5 …` and `blocks=10 declarations=99 verbatim=98 leftover TeX macros=[]`, and exited 1.
* **Width check** (`logs/paper4-05-*`, new in this revision).
  * The listings are set `\raggedright\obeylines` in `\small` LM Mono, so an overlong listing line wraps without any
    TeX warning.
  * `leancode_width.py` (Appendix J.2, SHA-256
    `5ab2aae617f4449e2786a274da942f30e6af4b119dd910ff1c223f63cb5485db`) estimates the typeset width of every listing
    line, at 5.25 pt per character, and fails if one exceeds the limit it is given, here 462 pt. The build log gives
    `\textwidth=469.75502pt`.
  * On the final worktree it reports `widest=459pt over_limit=0` and exits 0. On the first draft it flagged four lines
    of 468–472 pt, in `Spectral_cosets` and `Spectral_main`, which were then broken by hand. The breaks change only
    whitespace, which the listings check ignores.
* **Build.** The setup is as in §13.7:
  * Tectonic 0.17.0, offline (`--only-cached --untrusted`), with `SOURCE_DATE_EPOCH=1796860800`;
  * a fresh scratch directory (`<scratch>/t4/tex2`) holding a copy of the worktree's `paper.tex`;
  * only `paper.pdf` was copied back.

  The log wrapper records the command without its environment prefix. The PDF's creation date, 2026-12-10
  00:00:00 UTC (`Wed Dec  9 16:00:00 2026 PST`), is that epoch.
* **Earlier builds of this revision.** The same pipeline ran four times on scratch copies before the logged run. The
  worktree's `paper.tex` was edited only by the logged run (`logs/paper4-01-*`, 17:14:16Z). The earlier builds' logs
  were overwritten; the lines below are quoted from the session transcript.
  * The first build exited 0 but reported two overfull `\hbox`es:

    ```
    Overfull \hbox (12.9633pt too wide) in paragraph at lines 922--935
    Overfull \hbox (14.87276pt too wide) in paragraph at lines 1312--1351
    ```

    The first is the module paragraph of §7.4, with long `\texttt` names, which is now set ragged-right. The second
    is Table 2, whose new rows have longer names; it is now set in `\small`.
  * The second build had no warning, and its 26 pages were inspected one at a time. That reading led to three wording
    changes and one typesetting change:
    * §7.6 said that the note "neither claims nor uses" the three claims, although Proposition 7.14(b)–(c) take
      `Spectral_main` as a hypothesis. It now says that none of them is claimed.
    * The "Fourth revision" paragraph spoke of "the nine new barrier theorems", which could be read as Theorems
      7.3–7.11. It now names the propositions that the nine new unconditional theorems prove.
    * The abstract, the provenance paragraph and the introduction of Section 7 said that Lean derives the three claims
      from the theorem of Green and Sanders. Lean's hypothesis is a consequence of that theorem, and they now say so.
    * Non-breaking spaces now keep `dirCount G i`, `fourierCoeff G i S` and `algebraNorm G i` on one line each, in
      the sentence before the listing of the Definition 7.2 names.
  * The third build reported one overfull `\hbox`, caused by those non-breaking spaces:

    ```
    Overfull \hbox (10.16356pt too wide) in paragraph at lines 987--989
    ```

    That sentence is now set ragged-right.
  * The fourth build, in `<scratch>/t4/tex`, had no warning (its `paper.log` matches none of the patterns of
    `logs/paper4-07-*`). The logged build gave a byte-identical PDF (`logs/paper4-11-*`).
* **Visual check.** All 26 pages of the fourth build's PDF, which is byte-identical to the committed one, were
  rendered with `pdftoppm -r 70` and inspected one at a time:
  * the title and abstract;
  * Sections 1–6, which are unchanged apart from the introduction and provenance paragraphs;
  * all of Section 7: Definition 7.2, the theorem layout, the proof sketches, every Lean listing with its symbols, the
    "Fourth revision" paragraph and Table 2;
  * Sections 7.6 and 8, the references and the mask table.

  No layout problem, clipped text or missing glyph was seen.

Recorded output of the logged run (`logs/paper4-01-*` to `logs/paper4-10-*`, 17:14:16–17:14:17Z). Private paths are
replaced by `<scratch>`, `<worktree>` and `<tectonic>`. The 99 per-declaration `OK` lines of `paper4-03` and the 98
`OK` lines of `paper4-04` are left out:

```
$ date -u: 2026-12-10T17:14:16Z
$ python3 -I <scratch>/t4/paper_edit4.py <worktree>/preprints/erdos86-q8-nonodd-682/paper.tex
ok
exit=0
$ date -u: 2026-12-10T17:14:16Z
$ cmp <worktree>/preprints/erdos86-q8-nonodd-682/paper.tex <scratch>/t4/tex/paper.tex
exit=0
$ date -u: 2026-12-10T17:14:16Z
$ python3 -I <scratch>/t4/listing_check4.py <worktree>
blocks=10 declarations=99 verbatim=99 leftover TeX macros=[]
exit=0
$ date -u: 2026-12-10T17:14:16Z
$ python3 -I <scratch>/t4/listing_check4.py <scratch>/t4/neg
blocks=10 declarations=99 verbatim=98 leftover TeX macros=[]
exit=1
$ date -u: 2026-12-10T17:14:16Z
$ python3 -I <scratch>/t4/leancode_width.py <worktree>/preprints/erdos86-q8-nonodd-682/paper.tex 462
widest=459pt over_limit=0
exit=0
$ date -u: 2026-12-10T17:14:16Z
$ <tectonic> --only-cached --untrusted --keep-logs paper.tex
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.out" changed ...
note: Running xdvipdfmx ...
note: Writing `paper.log` (15.7705078125 KiB)
note: Writing `paper.pdf` (210.8154296875 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
exit=0
$ date -u: 2026-12-10T17:14:17Z
$ grep -c -i -E overfull|underfull|missing character|undefined|Token not allowed|LaTeX Warning|Font Warning paper.log
0
exit=1
$ date -u: 2026-12-10T17:14:17Z
$ pdfinfo paper.pdf
Title:           Kernel-checked results on C4-free subgraphs of hypercubes: a non-odd-square 682-edge subgraph of Q8 and nine construction barriers
Author:          Derek Blair
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 16:00:00 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           26
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       215875 bytes
Optimized:       no
PDF version:     1.5
exit=0
$ date -u: 2026-12-10T17:14:17Z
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
CAFSZL+LMRoman7-Regular              Type 1C           WinAnsi          yes yes yes     11  0
DDIEWW+LMRoman10-Regular             Type 1C           WinAnsi          yes yes yes     12  0
FKPJSN+LMMathSymbols10-Regular       Type 1C           Custom           yes yes no      13  0
PVTTLK+LMMathItalic7-Regular         Type 1C           Custom           yes yes yes     14  0
JAGKKY+MSBM10                        Type 1C           Builtin          yes yes yes     15  0
NOMARO+LMMathSymbols7-Regular        Type 1C           Custom           yes yes no      16  0
KPXLOM+LMRoman5-Regular              Type 1C           WinAnsi          yes yes yes     17  0
UTACNV+LMMathExtension10-Regular     Type 1C           Custom           yes yes no      18  0
FZDNHS+LMMathItalic5-Regular         Type 1C           Custom           yes yes yes     19  0
DZGKAF+LMMono10-Regular              Type 1C           Custom           yes yes yes     20  0
GJMHKB+LMRoman12-Bold                Type 1C           Custom           yes yes yes     25  0
NITCSQ+LMMathItalic8-Regular         Type 1C           Custom           yes yes yes     26  0
UBBQTN+LMMathSymbols8-Regular        Type 1C           Custom           yes yes no      27  0
LPOGEQ+LMRoman8-Regular              Type 1C           WinAnsi          yes yes yes     28  0
GQYLQL+LMRoman10-Italic              Type 1C           Custom           yes yes yes     32  0
WXMALW+LMRoman6-Regular              Type 1C           WinAnsi          yes yes yes     41  0
XKCNTN+LMRoman10-Regular             Type 1C           Custom           yes yes yes     58  0
AIBCOH+LMMathItalic6-Regular         Type 1C           Custom           yes yes yes    107  0
ALHFJP+LMMono10-Italic               Type 1C           Custom           yes yes yes    123  0
exit=0
$ date -u: 2026-12-10T17:14:17Z
$ grep -c ?? paper.txt
0
exit=1
```

Checks run while writing this record (`logs/paper4-11-*` to `logs/paper4-17-*`), on the same files:

```
$ date -u: 2026-12-10T17:35:50Z
$ cmp <scratch>/t4/tex/paper.pdf <scratch>/t4/tex2/paper.pdf
exit=0
$ date -u: 2026-12-10T17:35:50Z
$ cmp <scratch>/t4/tex2/paper.pdf <worktree>/preprints/erdos86-q8-nonodd-682/paper.pdf
exit=0
$ date -u: 2026-12-10T17:35:50Z
$ cmp <scratch>/t4/tex2/paper.tex <worktree>/preprints/erdos86-q8-nonodd-682/paper.tex
exit=0
$ date -u: 2026-12-10T17:35:50Z
$ sha256sum preprints/erdos86-q8-nonodd-682/paper.tex preprints/erdos86-q8-nonodd-682/paper.pdf
5e1d7878606d73d089b77ef59df21d8279ef89fa9f78b635b028749f1e553285  preprints/erdos86-q8-nonodd-682/paper.tex
21cbc8c1bd797e47474dc7e32b162986945e2506d7b1eab65ac453d777862531  preprints/erdos86-q8-nonodd-682/paper.pdf
exit=0
$ date -u: 2026-12-10T17:35:50Z
$ git diff --numstat HEAD -- preprints/erdos86-q8-nonodd-682/paper.tex
494	75	preprints/erdos86-q8-nonodd-682/paper.tex
exit=0
$ date -u: 2026-12-10T17:35:50Z
$ bash -c wc -l < preprints/erdos86-q8-nonodd-682/paper.tex; stat -c %s preprints/erdos86-q8-nonodd-682/paper.pdf; git show HEAD:preprints/erdos86-q8-nonodd-682/paper.pdf | wc -c
1518
215875
167715
exit=0
$ date -u: 2026-12-10T17:35:50Z
$ bash -c pdftotext preprints/erdos86-q8-nonodd-682/paper.pdf - | grep -c $'\xef\xbf\xbd'; pdftotext preprints/erdos86-q8-nonodd-682/paper.pdf - | wc -w
0
16551
exit=0
```

* **Fonts** (`logs/paper4-09-*`). `pdffonts` lists 26 entries for 23 distinct fonts, all embedded and all subset. The
  fonts are Latin Modern Roman, Mono, Math Italic, Math Symbols and Math Extension in several sizes and shapes, plus
  `MSBM10`.
* **Size** (`logs/paper4-15-*` and `paper4-16-*`). `paper.tex` has 1,518 lines (494 insertions and 75 deletions). The
  PDF has 215,875 bytes, up from 167,715, and `pdftotext` finds 16,551 words in it (`logs/paper4-17-*`).

### 15.8 Remaining gap (exact; supersedes §14.8)

> *Forward note, 2026-12-10.* Superseded by §16.8. `GreenSandersDir` is now proved (`greenSandersDir`, §16), and so
> are `Spectral_main`, `Spectral_bounded` and `Spectral_linear`. Of the table below, only the 33 Q8 paragraphs remain.

Only the following is left. Each Lean `Prop` is stated in `Statements.lean` (§12.4), which is unchanged.

| Claim(s) | Lean `Prop`(s) | Status, and what an unconditional proof needs |
|---|---|---|
| SPECTRAL.md, the Fourier algebra-norm form (3 claims) | `Spectral_main`, `Spectral_bounded`, `Spectral_linear` | proved from `GreenSandersDir` (`SpectralConditional`). An unconditional proof needs `GreenSandersDir` itself: for every `M` a `k(M)` such that every edge rule of algebra norm at most `M` is a Boolean function of membership in `k(M)` affine cosets. That follows from the quantitative idempotent theorem of Green and Sanders: a Boolean function on `F₂^m` with algebra norm at most `M` is a signed sum of boundedly many coset indicators, and so a function of their membership bits. No file of the pinned Mathlib library (`56a00585`) matches: `grep -rl -i -E "Green.{0,3}Sanders\|idempotent theorem\|Cohen.{0,5}idempotent\|quantitative idempotent"` over `lean/.lake/packages/mathlib/Mathlib` exits 1 with no output (`logs/t4-mathlib-gs-grep.log`, 17:24:33Z). §12.9 recorded the same for its own search |
| §1.2, 33 finite Q8 paragraphs | none | a Lean statement of each finite claim, plus a kernel-checkable certificate for each exclusion it asserts |

Everything else in the brief's order is done: items 1 and 2, and item 3 for Theorem 7 and the coset form of
SPECTRAL.md. A formalization of the Green–Sanders theorem itself would be a separate project; this tranche did not
attempt it. The 33 Q8 paragraphs were out of scope.

### 15.9 Placement and process

* **Placement.** As in §12.10–§14.9:
  * all thirteen new modules are in `lean/MathProofs/Erdos86/Barriers/` and are wired into `lean/Main.lean` like the
    others;
  * the preprint was revised in place under `preprints/erdos86-q8-nonodd-682/`;
  * no new top-level structure was created.

  The audit file, the constant listing and the width check are not in the repository. They are reproduced in
  Appendices I and J. The listing checker is `listing_check4.py` (§15.7), and the documentation check is Appendix H's
  `doccheck.py`, unchanged (SHA-256 `fd56d0a0…`).
* **Catalogue.** Unchanged, as in §12.10.
* **Structure.** Before the new theorems were proved, the shared counting was generalized instead of copied:
  * the tournament condition moved out of `IsBlockerSystem`, and the pair code of `CompleteBlocks` counts linked pairs
    in any set of directions (`dfdfd4652`);
  * the good-vertex lemma of `LinearForms` yields a full square (`fb8d663c9`), so the supersaturation count reuses it;
  * the heavy-direction count has its own module (`94d4c1244`), so that `SpectralConditional` does not depend on the
    quadratic barrier.

  The follow-ups of §14.9 remain: `LayerDensity` was left byte-identical, and `TournamentCounting` keeps
  `not_mem_outNbrs_self`. The 14 undocumented declarations of the tranche-3 modules (§15.2) were left as they were.
* **Process.**
  * Only the repo-pinned toolchain was used, with no floating pin and no install.
  * No `sorry`, `admit` or `native_decide`, no new `axiom`, and no options.
  * Builds ran one at a time. `leanchecker` was always given an explicit module and a capped cgroup.
  * V1 deleted only this lane's build products, in the worktree's own `lean/.lake/build`.
  * The merge of `master` into the PR branch is an ordinary merge commit. Like every other push, it went out
    fast-forward only, after the `git ls-remote` check.
  * No merge to `master`, no un-draft and no PR comment.

## 16. Formalization lane `math-formalize5-293` (2026-12-10): **PASS (headline)**

* **Lane:** `math-formalize5-293`, the fifth formalization tranche (brief `/tmp/brief-math-formalize5-293.md`),
  2026-12-10, machine `nibbles`. Formalizer: Claude Code (Claude Opus 5.5). It continued in the same worktree and
  session after the coordinator harvested §15 as PARTIAL.
* **Start state:**
  * the worktree was clean, detached at `aad422be2` (§15's commit);
  * `git ls-remote` showed the same head for `peter/erdos86-affine-stability-20261204`;
  * PR #293 was open, draft and mergeable, and CI had reported `success` for `aad422be2` (push run 48607582039,
    pull-request run 48607603084);
  * `master` was at `1847c25b3`, which the branch has contained since the merge `cda59f805` of §15.2.
* **Task (brief), in order:**
  1. merge the current `master` (`1847c25b3` or later) if it has moved, resolve any conflict as a union, push
     fast-forward, and confirm that CI is green. `Statements.lean` stays unchanged, and no statement may be weakened;
  2. attack `GreenSandersDir` in the exact specialized form that the three `Spectral` claims need. First check whether
     a weaker or specialized consequence suffices and is provable from Mathlib's Fourier or idempotent material or by
     a self-contained argument, with the transcription checked against the source verbatim. If the full Green–Sanders
     input is infeasible in this tranche, prove the largest faithful sub-increment and restate the gap as a strictly
     smaller explicit hypothesis, named precisely;
  3. then, or in parallel if blocked, close finite Q8 paragraphs as kernel-checkable certificates where feasible (no
     `native_decide`);
  4. if blocked, deliver the largest faithful increment, with verdict PARTIAL and the exact gap.

### 16.1 Verdict: **PASS (headline)**

**Done:**
* **No merge was needed.** `master` had not moved: `git ls-remote` gave `1847c25b394305c49cf67ace948d215a6e824417`
  for `refs/heads/master`, and `git merge-base --is-ancestor` of it and `HEAD` exits 0.
* **`GreenSandersDir` is proved,** with no hypothesis: `greenSandersDir : GreenSandersDir`, in the new module
  `SpectralTheorem`. So are the three remaining SPECTRAL.md propositions, against their unchanged statements:
  * `spectral_main : Spectral_main`;
  * `spectral_bounded : Spectral_bounded`;
  * `spectral_linear : Spectral_linear`.
* **The Green–Sanders input is proved, not assumed.** The proof formalizes Green and Sanders, *Boolean functions with
  small spectral norm* (GAFA 18 (2008), 144–162; arXiv:math/0605524v2), §§3, 5 and 6. Their Lemma 5.3 is proved in
  qualitative form (`GreenSanders.arithConnectedConcentration : GreenSanders.ArithConnectedConcentration`), with
  Ruzsa's analogue of Freiman's theorem in place of their Proposition 4.1, as their §4 allows. The qualitative form of
  their Theorem 1.3 is proved as `GreenSanders.cosetDetermined_of_anorm_le` (§16.3).
* **The first step of the brief's item 2** was taken as an intermediate milestone. Commit `839aa5f8e` reduced
  `GreenSandersDir` to a strictly smaller explicit hypothesis, `ArithConnectedConcentration` (Lemma 5.3 of Green and
  Sanders), through their §§3, 5 and 6, and was pushed. Commit `fab0e7fbe` then proved that hypothesis. §16.3 records
  the check of weaker consequences.
* **All 24 headline statements are now proved,** against the statements of §12.4. `git diff --exit-code aad422be2
  HEAD` exits 0 over the 29 barrier modules of §15 other than `SpectralConditional`, among them `Cube`, `Seeds`,
  `Statements` and `C4Free`, and over the two Q8 modules (V42). `SpectralConditional` changed only in its
  docstrings.
* **Eleven new modules** hold the proof: `WalshFourier`, `AlmostInteger`, `SubgroupConcentration`,
  `GreenSandersTheorem`, `GreenSandersSlices`, `PathsOfLengthThree`, `BalogSzemerediGowers`, `ArithEnergy`,
  `RuzsaSpan`, `ArithConcentration` and `SpectralTheorem` (§16.2).
* All checks are clean (§16.4–§16.6):
  * a fresh build of each of the twelve new or changed modules, and of the default target;
  * a compile of each of the twelve with warnings as errors;
  * `#print axioms` of 130 theorems, among them the six new theorems of the paper's Table 2;
  * a sweep of all 1,387 constants of the 41 barrier modules;
  * `leanchecker` replays of all twelve modules.

  CI passed on each pushed head (§16.5).
* `paper.tex` and `paper.pdf` were revised to claim exactly this (§16.7).

**Not done** (the remaining gap, §16.8):
* The 33 finite Q8 "682 vs 683" paragraphs of §1.2 are still not stated in Lean. Item 3 of the brief was assessed
  paragraph by paragraph, and none can be closed as a kernel-checkable certificate in this tranche (§16.8).
* The explicit bounds of Green and Sanders are not formalized: the Lean statements are qualitative, which is all that
  SPECTRAL.md uses.

**Headline status.** In Lean, now:
* all six affine barriers of PROOF.md are proved: Theorems 1–4, the unnumbered theorem and Theorem 6;
* the quadratic barrier is proved: all five claims of Theorem 7;
* the block Hamming-weight barrier is proved (§12);
* the Fourier-spectral barrier of SPECTRAL.md is proved: its coset form (§15) and its three algebra-norm claims
  (this section).

All rest on the three standard axioms only. So the PR's headline (affine, quadratic and Fourier construction barriers)
is proved in Lean, against statements fixed before the proofs, and the verdict is **PASS (headline)**. The PR body's
33 finite Q8 paragraphs are not part of the title claim. They remain unverified, and the paper does not claim them.

### 16.2 Changes made by this lane

| Commit | Content |
|---|---|
| `839aa5f8e` | `WalshFourier.lean`, `AlmostInteger.lean`, `SubgroupConcentration.lean`, `GreenSandersTheorem.lean` and `GreenSandersSlices.lean`: §§3, 5 and 6 of Green and Sanders and the direction slices. They derive `GreenSandersDir` and the three SPECTRAL.md propositions from `ArithConnectedConcentration`, their Lemma 5.3, as an explicit hypothesis. 5 import lines in `lean/Main.lean` |
| `fab0e7fbe` | `PathsOfLengthThree.lean`, `BalogSzemerediGowers.lean`, `ArithEnergy.lean`, `RuzsaSpan.lean`, `ArithConcentration.lean` (`arithConnectedConcentration`) and `SpectralTheorem.lean` (`greenSandersDir`, `spectral_main`, `spectral_bounded`, `spectral_linear`). Documentation only in the modules of `839aa5f8e` and in `SpectralConditional.lean`: one-line docstrings for declarations that had none (49 in `WalshFourier`, 9 in `AlmostInteger` and 23 in the other three), and module and definition docstrings that now say where the hypothesis is proved. 6 import lines |
| `9a21689ad` | `GreenSanders.cosetDetermined_of_anorm_le`, the Boolean theorem without hypothesis, in `SpectralTheorem.lean`, and that module's docstring |
| this commit | this §16, the verdict-history row, dated forward notes (status note, §1.1, §2.1, §8, §9, §11, §12, §12.9, §13, §13.8, §14, §14.8, §15, §15.8) and Appendix K; revised `paper.tex` and `paper.pdf` |

**New modules.** The eleven new Lean files are in `lean/MathProofs/Erdos86/Barriers/` (3,761 lines). After its
imports, each has a module docstring that states its results, the source of each step and the proof route. All
eleven are in the namespace `MathProofs.Erdos86.Barriers.GreenSanders`, except `SpectralTheorem` and the last four
theorems of `GreenSandersSlices`, which are in `MathProofs.Erdos86.Barriers`.

| Module | Lines | Contents |
|---|---|---|
| `WalshFourier` | 703 | `V ι = ι → ZMod 2` and its arithmetic; the pairing `dot` and the characters `chi` (`sgn`, `sum_chi`); the coefficients `fhat` and the algebra norm `anorm` (`inversion`, `eq_of_fhat_eq`, `abs_le_anorm`, `anorm_add_le`, `anorm_mul_le`, `anorm_comp_add`); subgroups `Sub` (`top`, `inf`, `adjoin`) and annihilators (`perp`, `ann`, `card_mul_card_ann`, `ann_ann`, `card_ann_adjoin`); subgroup indicators (`fhat_indicator`, `anorm_indicator`); the projection `proj` onto a frequency subgroup (`fhat_proj`, `proj_eq_avg`, `anorm_proj_add_anorm_sub`, `anorm_proj_le`, `proj_proj`) |
| `AlmostInteger` | 460 | Fourier mass (`mass`, `coset`); spectral support (`SpecSupp`, their Definition 3.3) and `exists_specSupp` (Lemma 3.4); `anorm_proj_mul_sub_le` (Lemma 3.5); the product `prodSub` with `anorm_prodSub_le` and `abs_sub_round_le_prod`, in place of the polynomial of Lemma 3.6; almost integer-valued functions (`AlmostInt`, Definition 3.1) and `almostInt_proj`, `almostInt_sub_proj` (Proposition 3.7, with the constant `piConst`) |
| `SubgroupConcentration` | 726 | Cauchy–Schwarz and fourth-moment bounds (`cube_le_of_cauchySchwarz`, `sum_pow_four_charSum_le`); spans and independence (`spanSub`, `card_spanSub_le`, `IndepF2`); arithmetic connectedness (`IsArithConnected`, Definition 5.2); `card_le_three_mul_anorm_sq` and `isArithConnected_support`; `exists_large_avg`; Lemma 5.3 as a `Prop` (`ArithConnectedConcentration`); `concentration` (Proposition 5.1) |
| `GreenSandersTheorem` | 362 | rounding (`round_eq_of_abs_lt`, `round_add_of_near`); cosets and coset determination (`IsCoset`, `CosetDetermined`, with `mono`, `congr`, `comp`, `map₂`, `cosetDetermined_const`); `cosetDetermined_of_invariant`; the induction (`CosetBound`, `cosetBound_zero`, `cosetBound_succ` (Lemma 6.1), `cosetBound`); `greenSanders_boolean` (Theorem 1.3, coset form, from Lemma 5.3) |
| `GreenSandersSlices` | 259 | the other bits of a vertex (`Rest`, `enc`, `dec`, `lift`, `dec_enc`, `enc_dec`); the direction slice `sliceFun`; its coefficients and norm (`fourierCoeff_eq_fhat`, `anorm_sliceFun`); cosets as linear systems (`mem_iff_forall_ann`, `dirFunOfCosets_of_cosetDetermined`); `greenSandersDir_of_concentration` and the three `spectral_*_of_concentration` |
| `PathsOfLengthThree` | 362 | degrees and codegrees (`deg`, `codeg`, `card_filter_high_degree`); `exists_good_vertex`; `card_filter_le_half`, `card_filter_many_nbrs`, `paths_ge`; `paths_of_length_three` |
| `BalogSzemerediGowers` | 232 | representation counts (`repr2`, `sum_repr2`); `exists_popular_sums`; `balog_szemeredi_gowers` and `balog_szemeredi_gowers_energy` |
| `ArithEnergy` | 365 | character sums (`charSum`, `sum_charSum_sq`, `sum_charSum_pow_four`); relations (`exists_relation`, `card_sum_mem_eq`); `energy_of_arithConnected` |
| `RuzsaSpan` | 108 | `card_nsmul_le`; `card_spanSub_le_of_card_add_le` (Ruzsa's theorem, two-set form) and `card_spanSub_le_of_doubling` |
| `ArithConcentration` | 142 | `exists_sub_of_energy`; `arithConnectedConcentration` (Lemma 5.3) |
| `SpectralTheorem` | 42 | `GreenSanders.cosetDetermined_of_anorm_le`, `greenSandersDir`, `spectral_main`, `spectral_bounded`, `spectral_linear` |

**Changed module.** `SpectralConditional` (115 lines, before and after) changed in commit `fab0e7fbe` only: its
module docstring and the docstring of `GreenSandersDir` now say that `SpectralTheorem` proves the hypothesis
(+7 / −7 lines). Its code, and the types of `GreenSandersDir` and the three conditional theorems, are unchanged.

SHA-256 (`t5/logs/final-*` ran on these files):

```
1773bedabb8ffa983f61ffcdb1bf21817c71c5e24af4d75bc47125eda4213eb5  lean/MathProofs/Erdos86/Barriers/WalshFourier.lean
9f70deae07e9928935fef0e3952072b06f0421beb6fc4a50089f2dae125deae5  lean/MathProofs/Erdos86/Barriers/AlmostInteger.lean
05450850d3cd91195d132b99bf9f3ce5031e6b2b533cbc3ac1329201c9c1477a  lean/MathProofs/Erdos86/Barriers/SubgroupConcentration.lean
59c1b76c37a461bb37592b9072ed382958f9a6a43bfb5ae8addc2bf3ca466a26  lean/MathProofs/Erdos86/Barriers/GreenSandersTheorem.lean
b7f417bd1e18279246eb24a399f05b9b86db49fa606ba1a6e59534ea73edc8d5  lean/MathProofs/Erdos86/Barriers/GreenSandersSlices.lean
b3d21c5269889aee9d85b77046ecd0dd513bc5354b83069892d975da45a3e27a  lean/MathProofs/Erdos86/Barriers/PathsOfLengthThree.lean
e898a73673ef6df357fe3b79b877d15808491a7d50074d97e5576db6598f6cbe  lean/MathProofs/Erdos86/Barriers/BalogSzemerediGowers.lean
5600e17ebbcc33b16ca9dee6073e75bfcfe8df08ca38ee840450b641feb31536  lean/MathProofs/Erdos86/Barriers/ArithEnergy.lean
82caf5db4b90e0d3bfebecdd4ac198a884c1c64e1871fe7d7cce4f58a2d4396f  lean/MathProofs/Erdos86/Barriers/RuzsaSpan.lean
cc92a8a6b194a951fb27cb24341facdc0c751e81224d233d8b34a85efc5857e7  lean/MathProofs/Erdos86/Barriers/ArithConcentration.lean
e3087d615ce4e81c77100dbb81ec36194ade5a3288b2dbb1b79f9cc6bc28adeb  lean/MathProofs/Erdos86/Barriers/SpectralTheorem.lean
ce0635382896e26ad96093b1e7e14771f738f5db73eae0cd49c0f4b4c1e7dbe8  lean/MathProofs/Erdos86/Barriers/SpectralConditional.lean
ed1299dd2e8f39f2d99ea43e366dff3d4f6c632aabe9b7a634394777df75d7ef  lean/Main.lean
```

* **`lean/Main.lean`.** Eleven import lines were added after the `Supersaturation` import, in dependency order. The
  default target, and so CI, builds all eleven modules.
* **Nothing else changed in Lean.** `git diff --stat aad422be2 HEAD` lists only these thirteen files: 3,779
  insertions and 7 deletions.
  * No lakefile, manifest, toolchain pin, research file or catalogue file was touched.
  * Nothing was installed.
* **Documentation and style** (`t5/logs/final-43-*`). The twelve modules have 226 declarations, and every one has a
  docstring (`total declarations=226 undocumented=0`). No line is longer than 100 characters, counted in Unicode
  characters.
* **Pushes.** Each commit was pushed on its own, and each push fast-forwarded the branch: `aad422be2..839aa5f8e`, then
  `..fab0e7fbe` and `..9a21689ad`. Each push was made only after `git ls-remote` showed the remote head equal to the
  parent of the pushed commit. The PR was not merged, stayed draft, and was not commented on.

### 16.3 Proofs: method, sources and deviations

**Source.** B. Green and T. Sanders, *Boolean functions with small spectral norm*, Geom. Funct. Anal. 18 (2008),
144–162, read in the TeX source of arXiv:math/0605524v2, whose abstract page lists v2 as the current version. The
e-print is a gzip file holding a tar archive with `BoolSpecNorm.tex` and `BoolSpecNorm.bbl`. SHA-256:
`4876a60866edbec8ef13494b9f2064b4c4d58da54d2fa4229eca1479bbf79dd6` (e-print) and
`fcb8aec4d6eec64108b959d16227afac99a0265ba77b6c045ba06d3127887d50` (`BoolSpecNorm.tex`). The quotations below are
copied from `BoolSpecNorm.tex`, and the files are kept in the lane scratchpad as untrusted downloads.
* **Numbering.** The TeX declares every theorem-like environment with the shared counter `[subsection]`, so numbers
  run per section across kinds. `numbering.py` (Appendix K.6) replays that counter over the source. It gives
  Theorem 1.3 (main theorem), Definition 3.1, Definition 3.3, Lemmas 3.4–3.6, Proposition 3.7, Proposition 4.1,
  Proposition 5.1, Definition 5.2, Lemma 5.3 and Lemma 6.1. The TeX labels (`def3.1`, `lem3.2`, `prop3.4`, …) are
  older names that differ from these printed numbers. The Lean docstrings and the paper use the printed numbers.
* **Setting.** "Let $G = \F_2^n$ be the $n$-dimensional cube" (`BoolSpecNorm.tex`:114). Functions on `G` carry the
  Haar probability measure and frequencies counting measure (§2, Notation). In Lean `G` is `V κ = κ → ZMod 2` for a
  finite type `κ`, and `fhat f r = (Σ_x f x · (−1)^{r·x}) / |V κ|` and `anorm f = Σ_r |fhat f r|`, the same
  normalizations (`#print` output in §16.6).

**Theorem 1.3 and `GreenSanders.cosetDetermined_of_anorm_le` (the paper's Proposition 7.13(a)).** The source:

```
\begin{theorem}[Main theorem]\label{mainthm}
Suppose that $f : G \rightarrow \{0,1\}$ has $\Vert f \Vert_A \leq M$. Then we may write
\[ f = \sum_{j = 1}^L \pm 1_{H_j},\] where the $H_j$ are subgroups of $G$ and $L \leq 2^{2^{CM^4}}$ for some absolute constant $C$.
\end{theorem}
```

The Lean statement:

```lean
theorem GreenSanders.cosetDetermined_of_anorm_le (M : ℝ) :
    ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : GreenSanders.V κ → ℝ),
      (∀ x, f x = 0 ∨ f x = 1) → GreenSanders.anorm f ≤ M → GreenSanders.CosetDetermined k f
```

`CosetDetermined k f` says that there are at most `k` cosets `C` of subgroups such that `f x = f x'` whenever `x` and
`x'` lie in the same ones (`#print` in §16.6).
* The hypotheses match: `f` is `{0,1}`-valued, `‖f‖_A ≤ M`, on `𝔽₂^κ` for every finite `κ`, and `k` depends on `M`
  only.
* The conclusion is the form that SPECTRAL.md uses: `f` is a function of membership in boundedly many cosets.
  Theorem 1.3 implies it with `k = L`, since each `H_j` is a coset and `f` is determined by the memberships
  `x ∈ H_j`.
* Not formalized: the signed-sum form and the bound `L ≤ 2^{2^{CM⁴}}`. (Inclusion–exclusion over the intersections
  of the `k` cosets turns the Lean form back into a signed sum of at most `2·3^k` subgroup indicators; that step is
  not in Lean, and nothing here uses it.)

**Definition 5.2 and `IsArithConnected`.** The source:

```
\begin{definition}[Arithmetic connectedness]\label{arith-connect-def}
Let $m$ be a positive integer. Suppose that $A \subseteq G$ is a
set with $0 \notin A$. Then we say that $A$ is
\emph{$m$-arithmetically connected} if, for any choice of distinct
$a_1,\dots,a_{m} \in A$, one of the following alternatives holds:
\begin{enumerate}
\item The vectors $a_1, \dots, a_m$ are linearly dependent;
\item The vectors $a_1, \dots, a_m$ are linearly independent but there exists a further $a' \in A$ such that $a'$ lies in the linear span of the $a_i$.
\end{enumerate}
\end{definition}
```

The Lean definitions:

```lean
def IndepF2 (T : Finset (V ι)) : Prop := ∀ S ⊆ T, S.Nonempty → ∑ x ∈ S, x ≠ 0

def spanSub (T : Finset (V ι)) : Sub ι where
  carrier := T.powerset.image fun S => ∑ x ∈ S, x

def IsArithConnected (m : ℕ) (A : Finset (V ι)) : Prop :=
  ∀ T ⊆ A, T.card = m → ¬ IndepF2 T ∨ ∃ a ∈ A, a ∉ T ∧ a ∈ (spanSub T).carrier
```

(`spanSub` also has the two proof fields of `Sub`, omitted here.)
* A choice of `m` distinct elements of `A` is an `m`-element subset `T ⊆ A`; both alternatives are symmetric in the
  `a_i`.
* Over `𝔽₂` the only coefficients are 0 and 1. So distinct vectors are linearly dependent exactly when some nonempty
  subset sums to 0 (`¬ IndepF2 T`), and their linear span is the set of subset sums (`spanSub T`).
* "A further `a' ∈ A`" is `a ∈ A` with `a ∉ T`. Lean's second alternative omits "linearly independent but", which
  changes nothing: it is the negation of the first alternative, and the two are joined by "or".
* `0 ∉ A` is not part of the Lean definition. `ArithConnectedConcentration` assumes it separately, as Lemma 5.3 does.
* Lean allows `m = 0`. Then `IsArithConnected 0 A` would need `0 ∈ A` (take `T = ∅`, which is independent and spans
  `{0}`), so with `0 ∉ A` it never holds and the `m = 0` case of `ArithConnectedConcentration` is vacuous.

**Lemma 5.3 and `ArithConnectedConcentration` (the paper's Lemma 7.14).** The source:

```
\begin{lemma}\label{additive-comb-lem}
Suppose that $m$ is a positive integer and that $A \subseteq G$ is
a set with $0 \notin A$. Suppose that $A$ is $m$-arithmetically
connected. Then there is a subgroup $H \leq G$ such that
\begin{equation*}
\E_{x \in A}{1_H(x)} \geq 2^{-2^{Cm}} \;\textrm{ and } \; \E_{x \in
H}{1_A(x)} \geq 2^{-Cm}.
\end{equation*}
\end{lemma}
```

The Lean statement (`SubgroupConcentration`), proved by `arithConnectedConcentration` (`ArithConcentration`):

```lean
def ArithConnectedConcentration : Prop :=
  ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (A : Finset (V κ)),
    A.Nonempty → (0 : V κ) ∉ A → IsArithConnected m A →
      ∃ H : Sub κ, c * A.card ≤ (A ∩ H.carrier).card ∧ c * H.carrier.card ≤ (A ∩ H.carrier).card
```

* `𝔼_{x∈A} 1_H(x) = |A ∩ H| / |A|` and `𝔼_{x∈H} 1_A(x) = |A ∩ H| / |H|`. So the two Lean inequalities are the two
  conclusions of Lemma 5.3, with one positive constant `c(m)` for both.
* `A.Nonempty` is implicit in the source, where `𝔼_{x∈A}` needs `A ≠ ∅`.
* The Lean statement is qualitative. The proof below gives `|A ∩ H| ≥ 2^{−2m−5}|A|` and `|A ∩ H| ≥ 2^{−2^{O(m)}}|H|`:
  the orders of magnitude of the two bounds of Lemma 5.3 are exchanged. Green and Sanders say this is the effect of
  using Ruzsa's theorem "as it is" in place of their Proposition 4.1 (§4: "One could use this result as it is, and
  obtain a bound in Theorem \ref{mainthm} with a three-fold iterated exponential"). Only the qualitative statement is
  used.

**Proof of Lemma 5.3** (`ArithEnergy`, `PathsOfLengthThree`, `BalogSzemerediGowers`, `RuzsaSpan`,
`ArithConcentration`). It follows the steps of their proof (`BoolSpecNorm.tex`:633–659): small sets, additive energy,
Balog–Szemerédi–Gowers, then a Freiman-type theorem. It deviates in three places, named below: the energy count, the
two-set form of the last two steps, and Ruzsa's theorem for their Proposition 4.1.
* **Small sets.** If `|A| < 2^{m+1}`, take `H = spanSub {a} = {0, a}` for some `a ∈ A`. Then `|A ∩ H| ≥ 1`, which is
  at least `2^{−(m+1)}|A|` and at least `2^{−(m+1)}|H|`. Their threshold is `|A| < m²`, a case they call trivial.
* **Energy** (`exists_relation`, `card_sum_mem_eq`, `energy_of_arithConnected`). Otherwise every `m`-tuple of elements
  of `A` satisfies a relation: some set `S` of at least two indices has `Σ_{i∈S} x_i ∈ {0} ∪ A`. Counting the
  relations with the character sums `Â(r) = Σ_{a∈A} (−1)^{r·a}` gives `Σ_r |Â(r)|³ ≥ |V| |A|² / 2^{m+1}`, and
  Cauchy–Schwarz gives the energy bound `Σ_d r_A(d)² ≥ |A|³ / 4^{m+1}`. Green and Sanders pigeonhole over the
  relations instead and reach `2^{−2m−4}|A|³`, the same bound up to the constant.
* **Balog–Szemerédi–Gowers** (`exists_popular_sums`, `paths_of_length_three`, `balog_szemeredi_gowers`). They cite
  Proposition 12 of Gowers's 1998 paper on progressions of length four (`\cite[Proposition 12]{WTG}`, line 653).
  With `τ = 2^{−2m−3}`, the energy bound is `Σ_d r_A(d)² ≥ 2τ|A|³`. The popular sums (at least `τ|A|`
  representations each) then carry at least `τ|A|²` ordered pairs. Dependent random choice, with the random vertex
  replaced by averaging, gives `A', B' ⊆ A` with `|A'| ≥ τ²|A|/12`, `|B'| ≥ τ|A|/4` and `τ⁹ |A' + B'| ≤ 6144 |A|`:
  each `a + b`, `a ∈ A'`, `b ∈ B'`, is a sum of three popular sums in at least `τ⁶|A|²/6144` ways. Their form is one
  set `A' ⊆ A` with small doubling; the two-set form spares the passage from `A' + B'` to `A' + A'`.
* **Ruzsa's theorem, two-set form** (`card_spanSub_le_of_card_add_le`). If `|X + B| ≤ K|X|` and `K⁴|X| ≤ L|B|`, then
  `|span B| ≤ 2^L K² |X|`. By Mathlib's Plünnecke–Ruzsa inequality (`Finset.pluennecke_ruzsa_inequality_nsmul_add`),
  `|4B| ≤ K⁴|X| ≤ L|B|`. By Mathlib's Ruzsa covering lemma (`Finset.ruzsa_covering_add`), at most `L` translates of
  `B − B = B + B` cover `3B`. By induction every subset sum of `B` then lies in `span F + (B + B)`. With `X = B` this
  is Ruzsa's bound with `2^{⌈K⁴⌉}` for `2^{K⁴}` (`card_spanSub_le_of_doubling`).
* **Assembly** (`exists_sub_of_energy`, `arithConnectedConcentration`). Take `K = 73728/τ¹¹`, so that
  `|A' + B'| ≤ K|A'|`, and `L = ⌈4K⁴/τ⌉`, so that `K⁴|A'| ≤ L|B'|`. Then `H = span B'` contains `B' ⊆ A ∩ H`, so
  `|A ∩ H| ≥ τ|A|/4 = 2^{−2m−5}|A|`, and `|H| ≤ 2^L K² |A|`. The constant is
  `c = min(τ/(4 · 2^L K²), τ/4, 2^{−(m+1)})`.

**Proposition 5.1 and `concentration`.** The source:

```
\begin{proposition}[Concentration on a subgroup]\label{concentrate-prop}
Suppose that $f : G \rightarrow \R$ is an
$\epsilon$-integer-valued function with $\Vert f \Vert_A \leq M$,
where $M \geq 1/2$ and $\epsilon \leq 2^{-C M^4}$. Then there is
a subgroup $H \leq G$ with
\begin{equation*}
\E 1_H \geq 2^{-2^{CM^4}}\Vert f_{\Z}\Vert_1
\end{equation*}
and
\[  \sup_{x
\in G}{|\E_{y \in x+H}{f(y)}|} = \|\psi_H f \|_\infty \geq
2^{-CM^4}.\]
\end{proposition}
```

The Lean statement:

```lean
theorem concentration (hAC : ArithConnectedConcentration) {M : ℝ} (hM : 0 < M) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : V κ → ℝ) (ε : ℝ),
        anorm f ≤ M → ε ≤ ε₀ → AlmostInt ε f → (∃ x, round (f x) ≠ 0) →
          ∃ H : Sub κ, c * ∑ x, |((round (f x) : ℤ) : ℝ)| ≤ H.carrier.card ∧
            ∃ x0, c ≤ |proj (ann H) f x0|
```

* `𝔼 1_H ≥ c ‖f_ℤ‖₁` with the probability measure is `|H| ≥ c Σ_x |f_ℤ(x)|`. `proj (ann H) f` averages `f` over the
  cosets of `ann (ann H) = H` (`proj_eq_avg`, `ann_ann`), so it is `ψ_H f`.
* `f_ℤ` is `round ∘ f`. Definition 3.1 asks for some integer-valued `f_ℤ` within `ε < 1/2`, and only the rounding
  qualifies, so `AlmostInt ε f := ∀ x, |f x − round (f x)| ≤ ε` is that definition.
* Lean assumes `f_ℤ ≠ 0`. The source needs it too: for `f = 0` the second conclusion fails, and its proof averages
  over `A = Supp(f_ℤ)`.
* Lean takes `M > 0` instead of `M ≥ 1/2`, and qualitative `ε₀(M)` and `c(M)` instead of `2^{−CM⁴}` and
  `2^{−2^{CM⁴}}`.
* Proof, as in the source (`BoolSpecNorm.tex`:661–717): the support of `f_ℤ` is `m`-arithmetically connected for
  `m > 12M⁴` (`card_le_three_mul_anorm_sq`, `isArithConnected_support`, through the Hölder and fourth-moment step).
  Lemma 5.3 then gives `H`, and the Plancherel step `exists_large_avg` gives the coset with a large average.

**Lemma 6.1, the main argument and `greenSanders_boolean`.** The source of the inductive step:

```
\begin{lemma}[Inductive step]\label{ind-step} Suppose that $f : G
\rightarrow \R$ is $\epsilon$-almost integer-valued with $\Vert f
\Vert_A \leq M$, where $\epsilon \leq 2^{-CM^4}$. Then we may
decompose $f$ as $f_1 + f_2$, where each $f_i$ is
$\epsilon'$-almost integer-valued for some $\epsilon' \leq
2^{CM}\epsilon$, and for $i = 1,2$ one of the following two
alternatives holds:\begin{enumerate} \item $(f_i)_{\Z}$ may be
written as $\sum_{j = 1}^L \pm 1_{H_j}$, where each $H_j$ is a
subgroup of $G$ and
\[ L \leq 2^{2^{CM^4}/\epsilon};\]
\item $\Vert f_i \Vert_A$ is most $\Vert f \Vert_A - \frac{1}{2}$.
\end{enumerate}
\end{lemma}
```

Lean merges this lemma with the induction of their §6 into one statement per half-integer norm bound:

```lean
def CosetBound (t : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : V κ → ℝ),
    anorm f ≤ (t : ℝ) / 2 → AlmostInt ε f → CosetDetermined k (fun x => round (f x))
```

* `cosetBound_zero`: `‖f‖_A ≤ 0` forces `f = 0`.
* `cosetBound_succ` (Lemma 6.1, in coset form): let `f` be `ε`-almost integer-valued with `‖f‖_A ≤ (t + 1)/2` and
  `f_ℤ ≠ 0`. Proposition 5.1 gives `H`. Lemma 3.4 (`exists_specSupp`) gives a spectral support `W ⊇ ann H`, and
  Proposition 3.7 (`almostInt_proj`) makes both `ψ f = proj W f` and `f − ψ f` almost integer-valued. Since
  `(ψ f)_ℤ ≠ 0`, `‖ψ f‖_A ≥ 1/2`. Either both parts have norm at most `t/2`, and the induction hypothesis applies to
  each, with `f_ℤ = (ψ f)_ℤ + (f − ψ f)_ℤ` (`round_add_of_near`). Or `f − ψ f` rounds to 0. Then `f_ℤ = (ψ f)_ℤ` is
  invariant under `ann W`, and its support meets at most `2^k / c` cosets of `ann W` (`cosetDetermined_of_invariant`).
* `cosetBound`: induction on `t`. `greenSanders_boolean`: a `{0,1}`-valued `f` is `ε`-almost integer-valued for every
  `ε ≥ 0`, with `f_ℤ = f`, and `‖f‖_A ≤ M` gives `t = ⌈2M⌉`.
* The source's `(f_i)_ℤ = Σ ±1_{H_j}` is replaced by coset determination throughout, which is what the proof of
  SPECTRAL.md needs. The bounds `ε' ≤ 2^{CM}ε` and `L ≤ 2^{2^{CM⁴}/ε}` are replaced by qualitative constants.

**Section 3** (`AlmostInteger`).
* Definition 3.3 ("`η`-spectrally supported") is `SpecSupp f W η`: every coset `r + W` with `r ∉ W` carries Fourier
  mass at most `η`. The frequency subgroup `W` plays the role of their `H^⊥`.
* Lemma 3.4 is `exists_specSupp`. If `‖f‖_A − mass_f(W₀) < kη`, adjoining at most `k` frequencies to `W₀` gives a
  spectral support `W`, with `|ann W₀| ≤ 2^k |ann W|`, that is, codimension at most `k`. Their bound `M/η` corresponds
  to the least `k > M/η`.
* Lemma 3.5 is `anorm_proj_mul_sub_le`: `‖ψ(fg) − ψ(f)ψ(g)‖_A ≤ η ‖g‖_A`.
* The polynomial of their Lemma 3.6 is replaced by the unnormalized product `∏_{|j|≤d} (t − j)`
  (`abs_prod_le_of_near`, `abs_sub_round_le_prod`). Only the constant of Proposition 3.7 changes.
* Proposition 3.7 is `almostInt_proj` and `almostInt_sub_proj`, with the constant `piConst M` for their `2^{CM}` and
  `η ≤ ε` for their `η ≤ 2^{−CM(1+log M)}ε`.

**Direction slices** (`GreenSandersSlices`). For an edge set `G` of `Q_n` and a direction `i`, `sliceFun G i` is the
`{0,1}`-valued function on `𝔽₂^{[n]∖{i}}` that marks the edges of `G` in direction `i`.
* `fourierCoeff_eq_fhat`: SPECTRAL.md's coefficients `fourierCoeff G i S` (Definition 7.2 of the paper) are the
  coefficients `fhat` of the slice at the frequency `S`. So `anorm (sliceFun G i) = algebraNorm G i`
  (`anorm_sliceFun`).
* `dirFunOfCosets_of_cosetDetermined`: a coset of a subgroup `H` is the solution set of the linear system given by a
  basis of `ann H` (`mem_iff_forall_ann`). So a slice determined by `k` cosets satisfies `DirFunOfCosets G k i`.
* `greenSandersDir_of_concentration`: with `k(M)` from `greenSanders_boolean`, this is `GreenSandersDir`. The three
  `Spectral` propositions follow as in §15 (`spectral_main_of_greenSanders`, `spectral_bounded_of_main`,
  `spectral_linear_of_main`).

**Weaker consequences** (item 2 of the brief).
* **What the claims need.** `spectral_main_of_greenSanders` uses `GreenSandersDir` for one `M` at a time, with `k(M)`
  uniform in `n`. `Spectral_bounded` and `Spectral_linear` follow from `Spectral_main`. No explicit bound enters, so
  the qualitative statement suffices.
* **Nothing strictly weaker of this form would do.** `GreenSandersDir` is the qualitative Boolean theorem restricted
  to direction slices. Every `{0,1}`-valued function on `𝔽₂^{n−1}` is the slice of the edge set that it selects, so
  the restriction is not a real weakening. (This remark is not formalized; nothing uses it.)
* **Mathlib.** The pinned Mathlib has no idempotent theorem and no Green–Sanders material:
  `grep -rl -i -E "Green.{0,3}Sanders|idempotent theorem|Cohen.{0,5}idempotent|quantitative idempotent"` over
  `lean/.lake/packages/mathlib/Mathlib` exits 1 with no output (`t5/logs/mathlib-gs-grep.log`, 21:20:17Z, as in
  §15.8). It does have the Plünnecke–Ruzsa inequality and Ruzsa's covering lemma
  (`Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean` and `RuzsaCovering.lean`, `t5/logs/mathlib-ruzsa-grep.log`),
  which `RuzsaSpan` uses. The Fourier analysis on `𝔽₂^κ` is developed from finite sums in `WalshFourier`, which
  imports only `Mathlib.Analysis.SpecialFunctions.Pow.Real` and `Mathlib.Algebra.BigOperators.Field`.
* **So the full qualitative input was proved.** The brief's fallback, a strictly smaller explicit hypothesis, was
  reached as the milestone `839aa5f8e` (`ArithConnectedConcentration`) and then discharged.

### 16.4 Builds, scans and kernel replay (commands, exit codes, logs)

All Lean commands ran one after another from `lean/`, with `PATH=$HOME/.elan/bin:$PATH` and the repo-pinned
toolchain, as in §12.6. The final pass V1–V43 ran on the final Lean sources (`HEAD` `9a21689ad`, the commit of
20:51:27Z; the V1 log records `git rev-parse HEAD`) from 20:51:29Z (V1) to 20:53:30Z (V43). A script kept in the lane
scratchpad ran it (Appendix K.3), and its logs are `t5/logs/final-01-*` to `t5/logs/final-43-*`. V39b was run
separately, at 21:18:27Z, on the same sources (`t5/logs/final-39b-*`). V1 deleted the build products of the twelve
new or changed modules, so the `Built` lines of V2–V13 show that Lake compiled each module from source in that run.

| # | Command | Exit | Wall / peak RSS | Log line |
|---|---|---|---|---|
| V1 | delete the build products of the twelve new or changed modules (`find .lake/build -path '*/Erdos86/Barriers/<module>.*'`, then `rm -f`) | **0** | – | `count=132`, then `count=0` |
| V2 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.SpectralConditional` | **0** | 3.38 s / 2,696,584 KB | `✔ [2228/2228] Built MathProofs.Erdos86.Barriers.SpectralConditional (1.5s)` |
| V3 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.WalshFourier` | **0** | 3.45 s / 2,639,176 KB | `⚠ [2072/2072] Built MathProofs.Erdos86.Barriers.WalshFourier (1.9s)` |
| V4 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.AlmostInteger` | **0** | 3.37 s / 2,635,552 KB | `✔ [2073/2073] Built MathProofs.Erdos86.Barriers.AlmostInteger (1.8s)` |
| V5 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.SubgroupConcentration` | **0** | 4.81 s / 2,679,852 KB | `✔ [2074/2074] Built MathProofs.Erdos86.Barriers.SubgroupConcentration (3.4s)` |
| V6 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.GreenSandersTheorem` | **0** | 3.63 s / 2,623,964 KB | `✔ [2075/2075] Built MathProofs.Erdos86.Barriers.GreenSandersTheorem (2.3s)` |
| V7 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.GreenSandersSlices` | **0** | 2.83 s / 2,702,864 KB | `✔ [2233/2233] Built MathProofs.Erdos86.Barriers.GreenSandersSlices (1.2s)` |
| V8 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.PathsOfLengthThree` | **0** | 4.46 s / 2,103,168 KB | `⚠ [1324/1324] Built MathProofs.Erdos86.Barriers.PathsOfLengthThree (3.2s)` |
| V9 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.BalogSzemerediGowers` | **0** | 3.35 s / 2,620,176 KB | `⚠ [2091/2091] Built MathProofs.Erdos86.Barriers.BalogSzemerediGowers (1.7s)` |
| V10 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.ArithEnergy` | **0** | 4.68 s / 2,653,156 KB | `✔ [2094/2094] Built MathProofs.Erdos86.Barriers.ArithEnergy (3.0s)` |
| V11 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.RuzsaSpan` | **0** | 2.73 s / 2,580,948 KB | `⚠ [2082/2082] Built MathProofs.Erdos86.Barriers.RuzsaSpan (1.2s)` |
| V12 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.ArithConcentration` | **0** | 2.81 s / 2,612,948 KB | `✔ [2101/2101] Built MathProofs.Erdos86.Barriers.ArithConcentration (1.5s)` |
| V13 | `/usr/bin/time lake build MathProofs.Erdos86.Barriers.SpectralTheorem` | **0** | 2.39 s / 2,679,544 KB | `✔ [2258/2258] Built MathProofs.Erdos86.Barriers.SpectralTheorem (906ms)` |
| V14 | `/usr/bin/time lake build` (default target) | **0** | 8.22 s / 7,134,148 KB | `Built …:c.o` for the twelve modules, `Built Main (2.9s)`; `Build completed successfully (18526 jobs).` |
| V15–V26 | `lake env lean -DwarningAsError=true MathProofs/Erdos86/Barriers/<module>.lean` for each of the twelve modules, in the order of V2–V13 | **0** each | – | (no output) |
| V27 | `leanchecker MathProofs.Erdos86.Barriers.SpectralConditional` | **0** | 2.08 s / 2,333,388 KB | (silent on success) |
| V28 | `leanchecker MathProofs.Erdos86.Barriers.WalshFourier` | **0** | 2.13 s / 2,222,412 KB | (silent on success) |
| V29 | `leanchecker MathProofs.Erdos86.Barriers.AlmostInteger` | **0** | 2.11 s / 2,225,724 KB | (silent on success) |
| V30 | `leanchecker MathProofs.Erdos86.Barriers.SubgroupConcentration` | **0** | 2.14 s / 2,235,300 KB | (silent on success) |
| V31 | `leanchecker MathProofs.Erdos86.Barriers.GreenSandersTheorem` | **0** | 2.08 s / 2,233,440 KB | (silent on success) |
| V32 | `leanchecker MathProofs.Erdos86.Barriers.GreenSandersSlices` | **0** | 2.07 s / 2,330,928 KB | (silent on success) |
| V33 | `leanchecker MathProofs.Erdos86.Barriers.PathsOfLengthThree` | **0** | 1.94 s / 1,731,124 KB | (silent on success) |
| V34 | `leanchecker MathProofs.Erdos86.Barriers.BalogSzemerediGowers` | **0** | 2.06 s / 2,233,740 KB | (silent on success) |
| V35 | `leanchecker MathProofs.Erdos86.Barriers.ArithEnergy` | **0** | 2.12 s / 2,243,976 KB | (silent on success) |
| V36 | `leanchecker MathProofs.Erdos86.Barriers.RuzsaSpan` | **0** | 2.03 s / 2,227,552 KB | (silent on success) |
| V37 | `leanchecker MathProofs.Erdos86.Barriers.ArithConcentration` | **0** | 2.04 s / 2,244,444 KB | (silent on success) |
| V38 | `leanchecker MathProofs.Erdos86.Barriers.SpectralTheorem` | **0** | 2.04 s / 2,339,408 KB | (silent on success) |
| V39 | `lake env lean <scratch>/audit/AxiomAuditBarriers6.lean` (Appendix K.1) | **0** | 2.36 s / 2,925,412 KB | (§16.6) |
| V39b | `lake env lean <scratch>/audit/OtherConsts6.lean` (Appendix K.2) | **0** | – | three lines: `Sub`, `Sub.mk` and `Sub.rec` (§16.6) |
| V40 | `grep -n -w -E "sorry\|admit\|native_decide\|axiom\|implemented_by\|extern\|unsafe\|opaque\|partial"` over the twelve modules and `lean/Main.lean` | 1 (no match) | – | (no output) |
| V41 | `grep -n -E "set_option\|maxHeartbeats\|maxRecDepth"` over the twelve modules | 1 (no match) | – | (no output) |
| V42 | `git diff --exit-code aad422be2 HEAD --` the 29 barrier modules of §15 other than `SpectralConditional`, `NonOdd682.lean` and `NonOddVariants.lean` | **0** | – | (no output) |
| V43 | `python3 -I doccheck.py` over the twelve modules (Appendix H, unchanged) | **0** | – | `total declarations=226 undocumented=0` |

Notes on the table:
* **Warnings.** Every warning line in V2–V13 is Lake's module-system advisory, as in §12.6; no other warning line
  occurs.
  * Each module gets one advisory per Mathlib import: `WalshFourier` 2, `PathsOfLengthThree` 8,
    `BalogSzemerediGowers` 1 and `RuzsaSpan` 2. The other eight import only project modules and get none.
  * The other advisories are for modules replayed as dependencies.
  * V14 has 872 lines that contain "warning", 454 of them advisories. None of the other 418 names an `Erdos86` file;
    they are the stored messages of other modules of the repository, as in §15.4.
* **V14.** Lake compiled the `c.o` objects of the twelve modules and rebuilt `Main` (13 `Built` lines). Every other
  module, and the executable `mathproofs:exe`, was up to date. V14 has 162 `Replayed` lines.
* **V15–V26** compiled each module again with `-DwarningAsError=true`, under
  `systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0` and `timeout 1500`. Each printed nothing and
  exited 0.
* **Kernel replay (V27–V38)** used the same setup as §12.6:
  * an explicit module name;
  * `systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0` and `timeout 900`;
  * a non-`--fresh` replay.
* **V39 and V39b** ran under `systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0` and
  `timeout 900`.
  V39b lists the constants of the eleven new modules that are inductive types, constructors, recursors or quotient
  constants (§16.6).
* **V42** shows that the statement layer and every proof of §12–§15 are unchanged since §15.
* **V43** exits 0: unlike in §15.4, no declaration of the modules it checks lacks a docstring.
* **Development runs** (`t5/logs/dev-*`, `build-*` and `axioms5`, 41 logs, 18:51:28Z–20:47:48Z). The same checks also
  ran while each module was written:
  * 28 compiles with warnings as errors, 15 of which exited 1. Each failure was fixed before its commit. The errors
    were:
    * section variables included but unused, which the linter reports and `-DwarningAsError=true` turns into errors
      (in 6 of the 15), and a section variable that could not be omitted (`dev-rs-1`);
    * failed `rw`, `simp` and `linarith` steps, type mismatches, an unknown tactic, a stuck instance problem and a
      heartbeat timeout;
    * a name declared twice (`dev-ae-1`);
    * in the first two drafts of `WalshFourier` (`dev-wf-1`, `dev-wf-2`), placeholder proofs: "declaration uses
      `sorry`", an error under `-DwarningAsError=true`. None remains: V40 finds no `sorry`, and no axiom list contains
      `sorryAx`;
  * 12 `lake build`s of single modules, all exiting 0;
  * a quick axiom check (`axioms5`, 20:38:51Z, exit 0), whose printed axiom lists were all exactly the three standard
    axioms.

  The final pass supersedes them. A first run of the final pass, on `fab0e7fbe` before `9a21689ad` existed, is kept in
  `t5/logs/run1/`; the logs above are the second run's.
* **Memory and disk.** Builds ran one at a time.
  * The largest peak RSS of a single-module build was 2,702,864 KB (V7), and of any command of the final pass
    7,134,148 KB (V14).
  * At the end of the lane, 505 GB were free on `/` (the floor is 100 GB), and about 18 of the 30 GB of memory were
    available.

### 16.5 CI (cross-reference only, not first-hand)

GitHub "Lean Action CI" (`leanprover/lean-action@v1`, which runs `lake build` of the default target) reported
`success` on both the push run and the pull-request run of each pushed head. Times are UTC.

| Commit | Push run | Pull-request run |
|---|---|---|
| `839aa5f8e` | 48632705998, `success` (19:49:34–20:08:59) | 48632718599, `success` (19:49:38–20:11:41) |
| `fab0e7fbe` | 48643663389, `success` (20:45:50–21:16:35) | 48643672653, `success` (20:45:53–20:48:21) |
| `9a21689ad` | 48647875383, `success` (21:08:06–21:39:10) | 48647891611, `success` (21:08:11–21:30:15) |

The six logs were fetched with `gh run view <id> --log`. None contains an `error:` line. For each run, the table
gives the cache status and the log lines described below it:

| Run | Cache | Lines |
|---|---|---|
| 48632705998 | not found | `Built …AlmostInteger (5.1s)`, `Built …GreenSandersSlices (3.7s)`, `Built …GreenSandersTheorem (5.7s)`, `Built …SpectralConditional (3.7s)`, `Built …SubgroupConcentration (10s)`, `Built …WalshFourier (5.5s)`, `Built Main (3.2s)`, `Built mathproofs:exe (2.9s)`, `Build completed successfully (18514 jobs).` |
| 48632718599 | not found | `Built …AlmostInteger (5.3s)`, `Built …GreenSandersSlices (1.0s)`, `Built …GreenSandersTheorem (6.3s)`, `Built …SpectralConditional (4.5s)`, `Built …SubgroupConcentration (11s)`, `Built …WalshFourier (6.2s)`, `Built Main (3.4s)`, `Built mathproofs:exe (2.3s)`, `Build completed successfully (18514 jobs).` |
| 48643663389 | not found | `Built …AlmostInteger (8.5s)`, `Built …ArithConcentration (3.1s)`, `Built …ArithEnergy (8.7s)`, `Built …BalogSzemerediGowers (5.7s)`, `Built …GreenSandersSlices (3.9s)`, `Built …GreenSandersTheorem (8.4s)`, `Built …PathsOfLengthThree (16s)`, `Built …RuzsaSpan (4.0s)`, `Built …SpectralConditional (5.9s)`, `Built …SpectralTheorem (1.8s)`, `Built …SubgroupConcentration (17s)`, `Built …WalshFourier (10s)`, `Built Main (4.0s)`, `Built mathproofs:exe (2.0s)`, `Build completed successfully (18526 jobs).` |
| 48643672653 | restored | `Built …AlmostInteger (3.0s)`, `Built …ArithConcentration (2.7s)`, `Built …ArithEnergy (7.1s)`, `Built …BalogSzemerediGowers (4.1s)`, `Built …GreenSandersSlices (2.3s)`, `Built …GreenSandersTheorem (5.6s)`, `Built …PathsOfLengthThree (12s)`, `Built …RuzsaSpan (2.2s)`, `Built …SpectralConditional (6.0s)`, `Built …SpectralTheorem (1.6s)`, `Built …SubgroupConcentration (9.4s)`, `Built …WalshFourier (8.6s)`, `Built Main (4.1s)`, `Built mathproofs:exe (1.9s)`, `Build completed successfully (18526 jobs).` |
| 48647875383 | not found | `Built …AlmostInteger (7.0s)`, `Built …ArithConcentration (3.8s)`, `Built …ArithEnergy (13s)`, `Built …BalogSzemerediGowers (5.9s)`, `Built …GreenSandersSlices (5.8s)`, `Built …GreenSandersTheorem (10s)`, `Built …PathsOfLengthThree (14s)`, `Built …RuzsaSpan (4.5s)`, `Built …SpectralConditional (5.8s)`, `Built …SpectralTheorem (2.2s)`, `Built …SubgroupConcentration (18s)`, `Built …WalshFourier (9.7s)`, `Built Main (4.4s)`, `Built mathproofs:exe (2.8s)`, `Build completed successfully (18526 jobs).` |
| 48647891611 | not found | `Built …AlmostInteger (5.7s)`, `Built …ArithConcentration (2.5s)`, `Built …ArithEnergy (7.1s)`, `Built …BalogSzemerediGowers (4.7s)`, `Built …GreenSandersSlices (3.1s)`, `Built …GreenSandersTheorem (5.5s)`, `Built …PathsOfLengthThree (11s)`, `Built …RuzsaSpan (3.0s)`, `Built …SpectralConditional (4.2s)`, `Built …SpectralTheorem (1.7s)`, `Built …SubgroupConcentration (12s)`, `Built …WalshFourier (5.7s)`, `Built Main (3.6s)`, `Built mathproofs:exe (2.2s)`, `Build completed successfully (18526 jobs).` |

"Lines" lists the timed `Built` lines of the twelve lane modules (the eleven new modules and `SpectralConditional`)
and the lines for `Main`, the executable and the end of the build. No lane module has a `Replayed` line.
* Five of the six runs found no `.lake` cache (`Cache not found`). They downloaded Mathlib's prebuilt files
  (`lake exe cache get`) and built the project's modules of the default target from source, among them every
  `Barriers` module: the 35 of `839aa5f8e` in its two runs, and all 41 in the other three.
* The pull-request run of `fab0e7fbe` restored a cache. It rebuilt the twelve lane modules, all of which that commit
  changed or added, and `Main`.
* The commit that adds this section is checked by CI after it is pushed, so its runs are not recorded here.

### 16.6 Axioms: **standard only**

The audit file is `AxiomAuditBarriers6.lean`: Appendix I's `AxiomAuditBarriers5.lean` with the additions shown in
Appendix K.1:
* imports of the eleven new modules;
* six `example` lines, which check that each new theorem has its proposition as its type: `Spectral_main`,
  `Spectral_bounded`, `Spectral_linear`, `GreenSandersDir`, `GreenSanders.ArithConnectedConcentration`, and the
  statement of `GreenSanders.cosetDetermined_of_anorm_le` written out in full;
* one `example` line for `greenSandersDir_of_concentration : GreenSanders.ArithConnectedConcentration →
  GreenSandersDir`;
* `#print` of fourteen definitions: `ArithConnectedConcentration`, `IsArithConnected`, `IndepF2`, `spanSub`, `repr2`,
  `V`, `dot`, `sgn`, `chi`, `fhat`, `anorm`, `Sub`, `IsCoset` and `CosetDetermined`;
* `#print axioms` of the six new theorems and of thirteen lemmas on the way to them;
* the eleven new modules in the constant sweep.

Result:
* **`#print axioms`.** Each of the 130 theorems whose axioms are printed depends on exactly `propext`,
  `Classical.choice` and `Quot.sound`. They are the 111 theorems of §15.6, the six new theorems
  (`spectral_main`, `spectral_bounded`, `spectral_linear`, `greenSandersDir`,
  `GreenSanders.cosetDetermined_of_anorm_le` and `GreenSanders.arithConnectedConcentration`) and thirteen lemmas
  (`greenSandersDir_of_concentration`, `exists_sub_of_energy`, `energy_of_arithConnected`, `exists_relation`,
  `card_sum_mem_eq`, `balog_szemeredi_gowers`, `balog_szemeredi_gowers_energy`, `exists_popular_sums`,
  `paths_of_length_three`, `card_spanSub_le_of_card_add_le`, `card_spanSub_le_of_doubling`,
  `greenSanders_boolean` and `concentration`). Lean wraps some of these lists over three lines; a parser that joins
  them counted 130 lists, each exactly these three axioms.
* **Sweep.** It covers 1,387 constants in the 41 modules.
  * The 30 modules of §15.6 have 980 constants, as there; `SpectralConditional` still has 6.
  * The new modules have 407: `WalshFourier` 188, `AlmostInteger` 43, `SubgroupConcentration` 42,
    `GreenSandersTheorem` 25, `GreenSandersSlices` 39, `PathsOfLengthThree` 19, `BalogSzemerediGowers` 11,
    `ArithEnergy` 24, `RuzsaSpan` 8, `ArithConcentration` 3 and `SpectralTheorem` 5.
  * It finds no axiom, opaque, unsafe or partial declaration, and no dependency on a non-standard axiom.
  * The three constants of kind "other" in `WalshFourier` are the structure `Sub`, its constructor and its recursor.
    V39b printed exactly these three for the eleven new modules:

    ```
    MathProofs.Erdos86.Barriers.WalshFourier: MathProofs.Erdos86.Barriers.GreenSanders.Sub.rec (recursor)
    MathProofs.Erdos86.Barriers.WalshFourier: MathProofs.Erdos86.Barriers.GreenSanders.Sub (inductive)
    MathProofs.Erdos86.Barriers.WalshFourier: MathProofs.Erdos86.Barriers.GreenSanders.Sub.mk (constructor)
    ```
* **Statements.** The `#print` output of the 24 propositions and of `GreenSandersDir` is unchanged from §15.6 (next
  item). The `example` lines check that each new theorem has its proposition as its type.
* **Same output as §15.6, plus the new lines.** `diff` of §15.6's output (`logs/final-39-*`) and this one
  (`t5/logs/final-39-*`), without their two header lines and exit lines, exits 1 with exactly three hunks
  (`t5/logs/final-39c-*`, 21:38:45Z):
  `471a472,526` and `1003a1059,1101` add 55 and 43 lines, and `1094,1095c1192,1226` replaces the last two lines (the
  old total and the time line) by 35 lines. So every other line of §15.6's output appears here, unchanged and in
  order.

The added lines, in order (V39, `t5/logs/final-39-*`):

```
def MathProofs.Erdos86.Barriers.GreenSanders.ArithConnectedConcentration : Prop :=
∀ (m : ℕ),
  ∃ c,
    0 < c ∧
      ∀ (κ : Type) [inst : Fintype κ] [inst_1 : DecidableEq κ] (A : Finset (GreenSanders.V κ)),
        A.Nonempty →
          0 ∉ A →
            GreenSanders.IsArithConnected m A →
              ∃ H, c * ↑A.card ≤ ↑(A ∩ H.carrier).card ∧ c * ↑H.carrier.card ≤ ↑(A ∩ H.carrier).card
def MathProofs.Erdos86.Barriers.GreenSanders.IsArithConnected : {ι : Type} →
  [Fintype ι] → [DecidableEq ι] → ℕ → Finset (GreenSanders.V ι) → Prop :=
fun {ι} [Fintype ι] [DecidableEq ι] m A =>
  ∀ T ⊆ A, T.card = m → ¬GreenSanders.IndepF2 T ∨ ∃ a ∈ A, a ∉ T ∧ a ∈ (GreenSanders.spanSub T).carrier
def MathProofs.Erdos86.Barriers.GreenSanders.IndepF2 : {ι : Type} → Finset (GreenSanders.V ι) → Prop :=
fun {ι} T => ∀ S ⊆ T, S.Nonempty → ∑ x ∈ S, x ≠ 0
def MathProofs.Erdos86.Barriers.GreenSanders.spanSub : {ι : Type} →
  [inst : Fintype ι] → [inst_1 : DecidableEq ι] → Finset (GreenSanders.V ι) → GreenSanders.Sub ι :=
fun {ι} [Fintype ι] [DecidableEq ι] T =>
  { carrier := Finset.image (fun S => ∑ x ∈ S, x) T.powerset, zero_mem := ⋯, add_mem := ⋯ }
def MathProofs.Erdos86.Barriers.GreenSanders.repr2 : {ι : Type} →
  [Fintype ι] → Finset (GreenSanders.V ι) → GreenSanders.V ι → ℕ :=
fun {ι} [Fintype ι] A d => {a ∈ A | a + d ∈ A}.card
@[reducible] def MathProofs.Erdos86.Barriers.GreenSanders.V : Type → Type :=
fun ι => ι → ZMod 2
def MathProofs.Erdos86.Barriers.GreenSanders.dot : {ι : Type} →
  [Fintype ι] → GreenSanders.V ι → GreenSanders.V ι → ZMod 2 :=
fun {ι} [Fintype ι] r x => ∑ i, r i * x i
def MathProofs.Erdos86.Barriers.GreenSanders.sgn : ZMod 2 → ℝ :=
fun a => if a = 0 then 1 else -1
def MathProofs.Erdos86.Barriers.GreenSanders.chi : {ι : Type} → [Fintype ι] → GreenSanders.V ι → GreenSanders.V ι → ℝ :=
fun {ι} [Fintype ι] r x => GreenSanders.sgn (GreenSanders.dot r x)
def MathProofs.Erdos86.Barriers.GreenSanders.fhat : {ι : Type} →
  [Fintype ι] → [DecidableEq ι] → (GreenSanders.V ι → ℝ) → GreenSanders.V ι → ℝ :=
fun {ι} [Fintype ι] [DecidableEq ι] f r => (∑ x, f x * GreenSanders.chi r x) / ↑(Fintype.card (GreenSanders.V ι))
def MathProofs.Erdos86.Barriers.GreenSanders.anorm : {ι : Type} →
  [Fintype ι] → [DecidableEq ι] → (GreenSanders.V ι → ℝ) → ℝ :=
fun {ι} [Fintype ι] [DecidableEq ι] f => ∑ r, |GreenSanders.fhat f r|
structure MathProofs.Erdos86.Barriers.GreenSanders.Sub (ι : Type) [Fintype ι] [DecidableEq ι] : Type
number of parameters: 3
fields:
  MathProofs.Erdos86.Barriers.GreenSanders.Sub.carrier : Finset (GreenSanders.V ι)
  MathProofs.Erdos86.Barriers.GreenSanders.Sub.zero_mem : 0 ∈ self.carrier
  MathProofs.Erdos86.Barriers.GreenSanders.Sub.add_mem : ∀ x ∈ self.carrier, ∀ y ∈ self.carrier, x + y ∈ self.carrier
constructor:
  MathProofs.Erdos86.Barriers.GreenSanders.Sub.mk {ι : Type} [Fintype ι] [DecidableEq ι]
    (carrier : Finset (GreenSanders.V ι)) (zero_mem : 0 ∈ carrier)
    (add_mem : ∀ x ∈ carrier, ∀ y ∈ carrier, x + y ∈ carrier) : GreenSanders.Sub ι
def MathProofs.Erdos86.Barriers.GreenSanders.IsCoset : {ι : Type} →
  [Fintype ι] → [DecidableEq ι] → Finset (GreenSanders.V ι) → Prop :=
fun {ι} [Fintype ι] [DecidableEq ι] C => ∃ H y, ∀ (x : GreenSanders.V ι), x ∈ C ↔ x + y ∈ H.carrier
def MathProofs.Erdos86.Barriers.GreenSanders.CosetDetermined : {ι : Type} →
  [Fintype ι] → [DecidableEq ι] → {β : Type} → ℕ → (GreenSanders.V ι → β) → Prop :=
fun {ι} [Fintype ι] [DecidableEq ι] {β} k F =>
  ∃ 𝒞,
    𝒞.card ≤ k ∧ (∀ C ∈ 𝒞, GreenSanders.IsCoset C) ∧ ∀ (x x' : GreenSanders.V ι), (∀ C ∈ 𝒞, x ∈ C ↔ x' ∈ C) → F x = F x'
```

```
'MathProofs.Erdos86.Barriers.spectral_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.spectral_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.spectral_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.greenSandersDir' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.cosetDetermined_of_anorm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.greenSandersDir_of_concentration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.arithConnectedConcentration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.exists_sub_of_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.energy_of_arithConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.exists_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.card_sum_mem_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.balog_szemeredi_gowers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.balog_szemeredi_gowers_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.exists_popular_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.paths_of_length_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.card_spanSub_le_of_card_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.card_spanSub_le_of_doubling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.greenSanders_boolean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.Erdos86.Barriers.GreenSanders.concentration' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```
MathProofs.Erdos86.Barriers.WalshFourier: 188 constants (theorems 162, defs 23, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.AlmostInteger: 43 constants (theorems 36, defs 7, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.SubgroupConcentration: 42 constants (theorems 38, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.GreenSandersTheorem: 25 constants (theorems 19, defs 6, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.GreenSandersSlices: 39 constants (theorems 34, defs 5, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.PathsOfLengthThree: 19 constants (theorems 17, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.BalogSzemerediGowers: 11 constants (theorems 10, defs 1, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.ArithEnergy: 24 constants (theorems 23, defs 1, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.RuzsaSpan: 8 constants (theorems 8, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.ArithConcentration: 3 constants (theorems 3, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.Erdos86.Barriers.SpectralTheorem: 5 constants (theorems 5, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
total constants swept: 1387
wall=2.36 s maxrss=2925412 KB
```

### 16.7 Paper revision

`preprints/erdos86-q8-nonodd-682/paper.tex` was revised again in place: 1,518 → 1,715 lines (313 insertions, 116
deletions), 26 → 30 pages.

* **Front matter.** The title, and the PDF title metadata, now end "… a non-odd-square 682-edge subgraph of Q8 and ten
  construction barriers". The date line is unchanged. Three macros were added for the new listings: `\KAPPA` (κ),
  `\OR` (∨) and `\CALC` (𝒞).
* **Abstract, introduction, "Provenance and scope".**
  * They now name ten barriers. The abstract states the algebra-norm form: the constant `C(M, η)`, density at most
    `1/2 + o(1)` when every edge rule has algebra norm at most `M`, and at least `εn/2` directions of algebra norm
    above `M` at density `1/2 + ε`. It says that Lean proves the qualitative form of the theorem of Green and Sanders
    over `𝔽₂ⁿ`.
  * The abstract's sentence saying that Lean derives the three remaining Fourier-spectral claims from an explicit
    hypothesis, and that they are not proved and not claimed, was removed.
  * The introduction cites Green and Sanders for the new barrier and says that the qualitative form of their theorem
    is proved in Lean.
  * The provenance paragraph cites the theorem of SPECTRAL.md in its coset form and its algebra-norm form. It no
    longer names the algebra-norm form among the material that is not proved; that material is now the
    computer-assisted 683-edge exclusions only (Section 7.6).
* **Section 7, now "Ten construction barriers in every dimension".**
  * Its revision note names Theorem 7.12, Proposition 7.13 and Lemma 7.14 as added in a fifth revision. It says that
    the fourth revision derived Theorem 7.12 from Proposition 7.13(b), taken as a hypothesis and not claimed, and that
    the fifth proves that hypothesis.
  * New Theorem 7.12 (SPECTRAL.md, algebra-norm form), parts (a)–(c), states `Spectral_main`, `Spectral_bounded` and
    `Spectral_linear`. The text after it says that the constant `C(M, η)` is not explicit.
  * Definitions of `f̂(r)`, `‖f‖_A`, cosets and functions of membership on `𝔽₂^κ` follow, then new Proposition 7.13
    (Green and Sanders, qualitative form). Part (a) says that a `{0,1}`-valued `f` with `‖f‖_A ≤ M` is a function of
    membership in at most `k(M)` cosets, and part (b) says the same of the edge rule of a direction; (b) is
    `GreenSandersDir`. The remark after it gives their signed-sum form with `L ≤ 2^{2^{CM⁴}}` and says that Lean
    proves (a) without an explicit `k(M)` and does not formalize the signed-sum representation.
  * New Lemma 7.14 is their Lemma 5.3 in qualitative form, with arithmetic connectedness defined in the statement. The
    remark after it gives their bounds, the Lean bounds `2^{−2m−5}|A|` and `2^{−2^{O(m)}}|H|`, and why the two orders
    of magnitude are exchanged.
  * Renumbering: the conditional Proposition 7.14 of the fourth revision is gone. The rank lemma and the bridge
    proposition are now Lemma 7.15 and Proposition 7.16.
  * Proofs (§7.3). The paragraph of exceptions says that Proposition 7.13 and Lemma 7.14 are not proved in the notes,
    and that their Lean proofs follow Green and Sanders with the changes noted. New sketches:
    * Theorem 7.12, from Proposition 7.13(b) and Theorem 7.11 (the argument of the former conditional proposition);
    * Proposition 7.13, in three steps after their §§3, 5 and 6;
    * Lemma 7.14, the route of §16.3, with `τ = 2^{−2m−3}`, `K = 73728 τ^{−11}` and `L = ⌈4K⁴/τ⌉`.
  * §7.4.
    * The module paragraph counts forty-one modules and names the eleven new ones with their roles.
    * The sentence before the statement listings is set ragged-right and says that every listed proposition is
      proved.
    * The listings gain `Spectral_main`, `Spectral_bounded` and `Spectral_linear` (moved from §7.6) and their three
      theorem lines.
    * A new listing gives the `GreenSanders` definitions (`V`, `dot`, `sgn`, `chi`, `fhat`, `anorm`, `Sub`, `IsCoset`,
      `CosetDetermined`, `IndepF2`, `spanSub`, `IsArithConnected` and `ArithConnectedConcentration`), then
      `arithConnectedConcentration`, `GreenSanders.cosetDetermined_of_anorm_le`, `GreenSandersDir` and
      `greenSandersDir`.
  * §7.5. A new "Fifth revision" paragraph gives this lane's commits, the unchanged statement files, the builds, the
    axioms (130 theorems; 1,387 constants of 41 modules), the source scan and the kernel replays. Table 2 gains six
    rows: the three `spectral_*` theorems, `cosetDetermined_of_anorm_le`, `greenSandersDir` and
    `arithConnectedConcentration`. The rule and the three conditional rows below it are removed, and the caption marks
    the two names in the namespace `GreenSanders`.
  * Trust base: Theorem 7.12, Proposition 7.13 and Lemma 7.14 join the statements whose reading is checked by hand,
    with a pointer to §16.3 for the comparison with Green and Sanders.
  * §7.6, now "What is not formalized". Every proposition of `Statements` is proved. The finite 683-edge claims are
    not stated in Lean and are not claimed, with a pointer to §16.8. The explicit bounds of Green and Sanders are not
    formalized.
* **Section 8 (Scope).** It now names the ten barrier theorems (7.3–7.12), Propositions 7.13 and 7.16 and Lemmas 7.14
  and 7.15, and adds edge rules of bounded algebra norm to the classes of graphs. Only the finite 683-edge exclusions
  are not claimed.
* **References.** Two were added. Their data match the entries of the same works in the bibliography of the e-print
  of Green and Sanders (`BoolSpecNorm.bbl`):
  * W. T. Gowers, *A new proof of Szemerédi's theorem for arithmetic progressions of length four*, Geom. Funct.
    Anal. 8 (1998), 529–551;
  * I. Z. Ruzsa, *An analog of Freiman's theorem in groups*, in: Structure theory of set addition, Astérisque 258
    (1999), 323–326.
* **No overclaim.**
  * The paper claims exactly the Section 3 certificate, Theorems 7.3–7.12, Propositions 7.13 and 7.16, and Lemmas 7.14
    and 7.15.
  * Table 2 ties each result of Section 7 to a named Lean theorem.
  * Section 7.6 names what is not formalized.
* **Listings check** (`logs/paper5-02-*`). The checker is `listing_check5.py`, §15.7's `listing_check4.py` with the
  changes shown in Appendix K.5. It strips docstrings from the Lean source before comparing, knows the three new
  macros, and splits `abbrev` and `structure` declarations like `def`. Its SHA-256 is
  `029b86ae549c6dbc253a4a20a6b4bc5850476d3239bd4a31075eb4ee2b908f4c`. On the final worktree it reports
  `blocks=11 declarations=115 verbatim=115 leftover TeX macros=[]` and exits 0.
* **Negative control** (`logs/paper5-03-*` and `paper5-04-*`). A scratch copy of the final `paper.tex` had exactly one
  edit, made by `sed`: `0 < c \AND{}` became `0 \LE{} c \AND{}` in the listing of `ArithConnectedConcentration`
  (line 1429). On that copy the checker printed `MISS def ArithConnectedConcentration …` and
  `blocks=11 declarations=115 verbatim=114 leftover TeX macros=[]`, and exited 1.
* **Width check** (`logs/paper5-05-*`). `leancode_width5.py` is §15.7's `leancode_width.py` with widths for the three
  new macros (Appendix K.5). Its SHA-256 is `32555f7b848ed2f4ba99e15d37fcb1405563e6c4895cec6cad4c5b01c1d1b835`. With
  the limit 462 pt it reports `widest=459pt over_limit=0` and exits 0.
* **Build.** The setup is as in §15.7:
  * Tectonic 0.17.0, offline (`--only-cached --untrusted`), with `SOURCE_DATE_EPOCH=1796860800`;
  * a fresh scratch directory (`<scratch>/t5/tex2`) holding a copy of the worktree's `paper.tex`;
  * only `paper.pdf` was copied back.

  A new step (`logs/paper5-07b-*`) counts the lines containing "warning" in Tectonic's own output, which reports the
  warnings of every TeX pass; `paper.log`, searched by step 07, keeps only the last pass. Both counts are 0.
* **Earlier builds of this revision.** `paper.tex` was first edited by a script, `paper_rev5.py` (30 replacements,
  SHA-256 `7d8ab9a55cf9a6a5304bf181da1d56a26c4869f7540a8d4255b36408849bebd7`), and then by hand. Drafts were built the
  same way in scratch directories, and a first logged run (21:06:41Z) was superseded. Their logs were overwritten; the
  lines below are quoted from the session transcript.
  * The first draft build (21:03:21Z) exited 0 but reported three overfull `\hbox`es:

    ```
    Overfull \hbox (7.05368pt too wide) in paragraph at lines 671--674
    Overfull \hbox (6.02394pt too wide) in paragraph at lines 1156--1162
    Overfull \hbox (27.4097pt too wide) in paragraph at lines 1557--1597
    ```

    They were in Theorem 7.12(a), which was reworded; in the sentence before the statement listings, which is now
    set ragged-right; and in Table 2, where two long names lost their `GreenSanders.` prefix, are marked `$^*$`, and
    are explained in the caption.
  * The second draft build (21:03:59Z) had no warning in `paper.log`. Its 30 pages were inspected one at a time,
    which led to two typesetting changes:
    * non-breaking spaces in `n~:~ℕ` (page 19) and `ι~:~Type` (page 24), the second of which had been broken across
      two lines;
    * a `\clearpage` before the appendix, which had begun at the bottom of page 29, below the references.
  * The first logged run (21:06:41Z) passed every check. But Tectonic's own output, which no step searched yet,
    showed a warning of the first TeX pass, which `paper.log` does not keep:

    ```
    warning: paper.tex:155: Overfull \hbox (23.24628pt too wide) in paragraph at lines 143--155
    ```

    In the first pass, cross-references are not yet resolved. The provenance paragraph then broke differently, and the
    unbreakable path `research/erdos86-affine-seed-stability/` stuck out of its line. The earlier builds' output had
    the same warning; only `paper.log` had been searched. A build with `--reruns 0` (the first pass only) reproduced
    it.
  * The sentence was reworded: "…, all in the directory `research/erdos86-affine-seed-stability/` of the same
    branch." became "…. These three files are in the directory `research/erdos86-affine-seed-stability/` of the same
    branch." A `--reruns 0` build and a full build of the new source printed no warning. A per-page `pdftotext`
    comparison showed that only the text of page 2 changed.
  * The new source lines were then rewrapped, which left the PDF byte-identical, and step 07b was added.
* **Visual check.** Pages were rendered with `pdftoppm -r 70` and inspected one at a time:
  * all 30 pages of the second draft, and a crop of page 24 at 140 dpi;
  * after the typesetting changes, pages 19, 29 and 30, and again the crop of page 24 at 140 dpi;
  * after the rewording, page 2 at 110 dpi and pages 20–28 of the final PDF.

  Pages 1 and 3–18 are as in the second draft: the later edits are on page 2 and from page 19 on, and the rewording
  changed the text of no other page. No layout problem, clipped text or missing glyph was seen.

Recorded output of the logged run (`logs/paper5-01-*` to `logs/paper5-18-*`, 21:14:29–21:14:31Z). Private paths are
replaced by `<scratch>`, `<worktree>` and `<tectonic>`. The 115 per-declaration `OK` lines of `paper5-02` and the 114
`OK` lines of `paper5-03` are left out:

```
$ date -u: 2026-12-10T21:14:29Z
$ cmp <worktree>/preprints/erdos86-q8-nonodd-682/paper.tex <scratch>/t5/texdraft/paper.tex
exit=0
$ date -u: 2026-12-10T21:14:29Z
$ python3 -I <scratch>/t5/listing_check5.py <worktree>
blocks=11 declarations=115 verbatim=115 leftover TeX macros=[]
exit=0
$ date -u: 2026-12-10T21:14:30Z
$ python3 -I <scratch>/t5/listing_check5.py <scratch>/t5/neg
MISS def ArithConnectedConcentration : Prop := ∀ m : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (A : Finset
blocks=11 declarations=115 verbatim=114 leftover TeX macros=[]
exit=1
$ date -u: 2026-12-10T21:14:30Z
$ diff <worktree>/preprints/erdos86-q8-nonodd-682/paper.tex <scratch>/t5/neg/preprints/erdos86-q8-nonodd-682/paper.tex
1429c1429
< \ind \FA{} m : \NN{}, \EX{} c : \RR{}, 0 < c \AND{}
---
> \ind \FA{} m : \NN{}, \EX{} c : \RR{}, 0 \LE{} c \AND{}
exit=1
$ date -u: 2026-12-10T21:14:30Z
$ python3 -I <scratch>/t5/leancode_width5.py <worktree>/preprints/erdos86-q8-nonodd-682/paper.tex 462
widest=459pt over_limit=0
exit=0
$ date -u: 2026-12-10T21:14:30Z
$ <tectonic> --only-cached --untrusted --keep-logs paper.tex
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.aux" changed ...
note: Rerunning TeX because "paper.aux" changed ...
note: Running xdvipdfmx ...
note: Writing `paper.pdf` (233.2060546875 KiB)
note: Writing `paper.log` (15.79296875 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ grep -c -i -E overfull|underfull|missing character|undefined|Token not allowed|LaTeX Warning|Font Warning paper.log
0
exit=1
$ date -u: 2026-12-10T21:14:31Z
$ grep -c -i warning <scratch>/logs/paper5-06-tectonic.log
0
exit=1
$ date -u: 2026-12-10T21:14:31Z
$ pdfinfo paper.pdf
Title:           Kernel-checked results on C4-free subgraphs of hypercubes: a non-odd-square 682-edge subgraph of Q8 and ten construction barriers
Author:          Derek Blair
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 16:00:00 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           30
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       238803 bytes
Optimized:       no
PDF version:     1.5
exit=0
$ date -u: 2026-12-10T21:14:31Z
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
CAFSZL+LMRoman7-Regular              Type 1C           WinAnsi          yes yes yes     11  0
DDIEWW+LMRoman10-Regular             Type 1C           WinAnsi          yes yes yes     12  0
FKPJSN+LMMathSymbols10-Regular       Type 1C           Custom           yes yes no      13  0
PVTTLK+LMMathItalic7-Regular         Type 1C           Custom           yes yes yes     14  0
JAGKKY+MSBM10                        Type 1C           Builtin          yes yes yes     15  0
NOMARO+LMMathSymbols7-Regular        Type 1C           Custom           yes yes no      16  0
KPXLOM+LMRoman5-Regular              Type 1C           WinAnsi          yes yes yes     17  0
UTACNV+LMMathExtension10-Regular     Type 1C           Custom           yes yes no      18  0
FZDNHS+LMMathItalic5-Regular         Type 1C           Custom           yes yes yes     19  0
DZGKAF+LMMono10-Regular              Type 1C           Custom           yes yes yes     20  0
GJMHKB+LMRoman12-Bold                Type 1C           Custom           yes yes yes     25  0
NITCSQ+LMMathItalic8-Regular         Type 1C           Custom           yes yes yes     26  0
UBBQTN+LMMathSymbols8-Regular        Type 1C           Custom           yes yes no      27  0
LPOGEQ+LMRoman8-Regular              Type 1C           WinAnsi          yes yes yes     28  0
GQYLQL+LMRoman10-Italic              Type 1C           Custom           yes yes yes     32  0
WXMALW+LMRoman6-Regular              Type 1C           WinAnsi          yes yes yes     42  0
XKCNTN+LMRoman10-Regular             Type 1C           Custom           yes yes yes     59  0
AIBCOH+LMMathItalic6-Regular         Type 1C           Custom           yes yes yes    111  0
ALHFJP+LMMono10-Italic               Type 1C           Custom           yes yes yes    137  0
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ grep -c ?? paper.txt
0
exit=1
$ date -u: 2026-12-10T21:14:31Z
$ cmp <scratch>/t5/texdraft/paper.pdf <scratch>/t5/tex2/paper.pdf
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ cmp <scratch>/t5/tex2/paper.pdf <worktree>/preprints/erdos86-q8-nonodd-682/paper.pdf
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ cmp <scratch>/t5/tex2/paper.tex <worktree>/preprints/erdos86-q8-nonodd-682/paper.tex
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ sha256sum preprints/erdos86-q8-nonodd-682/paper.tex preprints/erdos86-q8-nonodd-682/paper.pdf
019c4ea9a761e166377f2b01c484a19f74d3ffb3d97bf6bce61617773c11d92c  preprints/erdos86-q8-nonodd-682/paper.tex
c90565a6218ae50a148250cbbfcfb796d7bd7e0e1c724de971814909df51db4f  preprints/erdos86-q8-nonodd-682/paper.pdf
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ git diff --numstat HEAD -- preprints/erdos86-q8-nonodd-682/paper.tex
313	116	preprints/erdos86-q8-nonodd-682/paper.tex
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ bash -c wc -l < preprints/erdos86-q8-nonodd-682/paper.tex; stat -c %s preprints/erdos86-q8-nonodd-682/paper.pdf; git show HEAD:preprints/erdos86-q8-nonodd-682/paper.pdf | wc -c
1715
238803
215875
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ bash -c pdftotext preprints/erdos86-q8-nonodd-682/paper.pdf - | grep -c $'\xef\xbf\xbd'; pdftotext preprints/erdos86-q8-nonodd-682/paper.pdf - | wc -w
0
18976
exit=0
$ date -u: 2026-12-10T21:14:31Z
$ sha256sum <scratch>/t5/listing_check5.py <scratch>/t5/leancode_width5.py <scratch>/t5/paper_rev5.py <scratch>/t5/final_pass.sh <scratch>/t5/paper_pass.sh <scratch>/audit/AxiomAuditBarriers6.lean
029b86ae549c6dbc253a4a20a6b4bc5850476d3239bd4a31075eb4ee2b908f4c  <scratch>/t5/listing_check5.py
32555f7b848ed2f4ba99e15d37fcb1405563e6c4895cec6cad4c5b01c1d1b835  <scratch>/t5/leancode_width5.py
7d8ab9a55cf9a6a5304bf181da1d56a26c4869f7540a8d4255b36408849bebd7  <scratch>/t5/paper_rev5.py
64a2c72d11a1cbb5fff5a391b8de28811b86d065d80ec8bafc37f398ad207a13  <scratch>/t5/final_pass.sh
a69ca8d8679fcc4689f32d0eb03020940fd5ccf27e54d7f30f3e8a7fd39e1de7  <scratch>/t5/paper_pass.sh
d615fda2d7d09a02d00e7fd69cd39c621eb8aecf3ec4eda1e12358ab8a68f9e1  <scratch>/audit/AxiomAuditBarriers6.lean
exit=0
```

* **Fonts** (`logs/paper5-09-*`). `pdffonts` lists 26 entries for 23 distinct fonts, all embedded and all subset: the
  same fonts as in §15.7.
* **Size** (`logs/paper5-15-*` to `paper5-17-*`). `paper.tex` has 1,715 lines (313 insertions and 116 deletions). The
  PDF has 238,803 bytes, up from 215,875. `pdftotext` finds 18,976 words in it and no replacement character.

### 16.8 Remaining gap (exact; supersedes §15.8)

Every proposition of `Statements.lean` (§12.4) is now proved. Only the following is left:

| Claim(s) | Lean `Prop`(s) | Status, and what a proof in Lean needs |
|---|---|---|
| §1.2, the 33 finite Q8 paragraphs | none | not stated in Lean. Each needs Lean definitions of the hypotheses of its step, a Lean statement of its claim, a kernel-checkable certificate for each exclusion it asserts, and Lean proofs of the external results it uses |

The explicit bounds of Green and Sanders are not formalized either: `L ≤ 2^{2^{CM⁴}}` in their Theorem 1.3, the bounds
of their Lemma 5.3 and Proposition 5.1, and the constants of their Lemma 6.1. SPECTRAL.md and the paper use only the
qualitative statements, so this is not a gap in any claim.

**Item 3 of the brief.** No Q8 paragraph was closed. Each paragraph's document was read for what its proof rests on:
* **Conditional steps.** Every paragraph is one step of the PR's case analysis of hypothetical 683-edge `C4`-free
  subgraphs of `Q8`, under hypotheses set by earlier steps. For instance, ¶5 assumes "the mixed (8,16), E=41 Q8
  hypotheses, a focal nine-crossing axis with projected shift weight 16 and a 12-point odd boundary". ¶15 refutes
  repair IDs 58–99 "under the precise assumptions of that reduction", whose "authoritative list of 205 cube-isometry
  types" it takes as given. None of these hypotheses, classes or lists is defined in Lean. So no paragraph can be
  stated faithfully before the chain of steps that sets up its hypotheses is formalized.
* **Programs.** 19 of the 33 directories hold the Python, C++, JavaScript or shell programs that replay the step
  (table below). Of the other 14, ¶17 states the counts of its search, and the rest name replay scripts, checkers or
  source archives.
* **Search sizes,** as the documents state them:
  * ¶12: "87,479 terminal models and 27,291,077 visits";
  * ¶17: "1,496 exact halo refutations in 5,067,999 grouped search visits";
  * ¶23: "78,817,200 completed paths/cycles before deduplication";
  * ¶32: its two programs loop over the 83,278,001 subsets of at most six of 64 positions (`weight12.cpp`) and the
    628,882,432 subsets of odd size at most seven (`odd-weight16.cpp`).
* **External results.**
  * ¶1 uses Theorem 1.1 of Zhou et al. (`ex(Q7,C4)=304`) and their Lemma 2.4, and ¶33 their upper bound of §5.
  * ¶27, ¶28, ¶31 and ¶33 use the edge-isoperimetric inequality of the cube (Harper).
  * The pinned Mathlib has neither. `grep -rlw -E "Harper|isoperimetric"` over it exits 1
    (`t5/logs/mathlib-harper-grep.log`), and so does
    `grep -rl -E "2611\.27284|ex\(Q_?7|C4-free|C₄-free|isoperimetric"` (`t5/logs/mathlib-zhou-grep.log`).

So closing even one paragraph would mean formalizing the definitions behind it and the earlier steps it relies on,
replacing its programs by kernel-checked certificates without `native_decide`, and, for five of them, proving the
external results. None was attempted. The table lists each paragraph's document (as in §1.2), the programs in its
directory, and the external results it uses:

| ¶ | Document (under `research/`) | Programs in its directory | External results it uses |
|---|---|---|---|
| 1 | `erdos86-physical-facets-parity-templates/strong-wedge/PROOF.md` | `control.py` | Zhou et al. |
| 2 | `q8-mixed-c9-id82-marker-complete/PROOF.md` | none | – |
| 3 | `q8-mixed-c9-id82-retained-terminal/PROOF.md` | none | – |
| 4 | `q8-mixed-c9-b12-parity57-and-id82/PARITY57.md` | none | – |
| 5 | `q8-mixed-c9-w16-b12-parity39-complete/PARITY39.md` | none | – |
| 6 | `q8-mixed-c9-w16-b12-first-exclusions/NEXT.md` | none | – |
| 7 | `q8-mixed-c9-w16-b14-complete/COMPLETE.md` | `boundary-control.py` | – |
| 8 | `q8-mixed-c9-w16-lowodd-first-seven/LOW-ODD.md` | none | – |
| 9 | `q8-mixed-c9-w16-b14-components/B14.md` | none | – |
| 10 | `q8-mixed-c9-w16-highodd-closure/HIGH-ODD.md` | none | – |
| 11 | `q8-mixed-c9-first-three-w16/CHECK.md` | none | – |
| 12 | `q8-mixed-c7-closure/CLOSURE.md` | `audit-coverage.py` | – |
| 13 | `erdos86-q8-c9-overlap-exact/OVERLAP.md` | `identity/control.py` | – |
| 14 | `erdos86-q8-mixed-c9-axis-bounds/W20.md` | none | – |
| 15 | `erdos86-q8-mixed-c7-58-to-99/SCOPE.md` | none | – |
| 16 | `erdos86-q8-mixed-c7-11-to-57/SCOPE.md` | none | – |
| 17 | `erdos86-q8-mixed-c7-first-eleven/SCOPE.md` | none | – |
| 18 | `erdos86-q8-mixed-crossing-seven/reduction.md` | none | – |
| 19 | `erdos86-q8-mixed-crossing-five/README.md` | `REPLAY.sh` | – |
| 20 | `erdos86-q8-e41-mixed-short-repair/PROOF.md` | `REPLAY.sh` | – |
| 21 | `erdos86-q8-e41-both-o8-closure/README.md` | `REPLAY.sh` | – |
| 22 | `erdos86-q8-distance-three-anchor-closure/README.md` | `REPLAY.sh` | – |
| 23 | `erdos86-q8-adjacent-anchor-closure/PROOF.md` | `REPLAY.sh` | – |
| 24 | `erdos86-q8-adjacent-low-facet-geometry/README.md` | `REPLAY.sh` | – |
| 25 | `q8-adjacent-anchors-nine-crossing-exclusion/C9.md` | `VERIFY.sh`, `c9-code.cpp`, `c9-final.py`, `c9-local-status.js`, `c9-scout.py`, `halo-check.cpp`, `halo-exact.py`, `min-cross-closed.py`, `replay-c9.sh`, `sharper-local.py` | – |
| 26 | `q8-adjacent-anchors-min-cross/SUPPORT.md` | `independent.py`, `k2-gen.py`, `k2-verify.py`, `k2.cpp`, `min-cross-closed.py`, `replay.sh` | – |
| 27 | `q8-both-odd-eight-support40/SUPPORT40.md` | `support40.js` | edge-isoperimetry of the cube (Harper) |
| 28 | `q8-both-odd-eight-support41/PROOF.md` | `control.js` | edge-isoperimetry of the cube (Harper) |
| 29 | `erdos86-q8-nine-canonical-shapes/PROOF.md` | `REPLAY.sh`, `control.js` | – |
| 30 | `erdos86-q8-seven-repair-exclusion/PROOF.md` | `REPLAY.sh`, `canonical.js`, `control.js` | – |
| 31 | `erdos86-q8-canonical-repair-distance/PROOF.md` | `REPLAY.sh`, `control.js` | edge-isoperimetry of the cube (Harper) |
| 32 | `erdos86-q8-defect-code/PROOF.md` | `REPLAY.sh`, `odd-weight16.cpp`, `weight12.cpp` | – |
| 33 | `erdos86-q8-defect-support57/PROOF.md` | `control.js` | Zhou et al., edge-isoperimetry of the cube (Harper) |

### 16.9 Placement and process

* **Placement.** As in §12.10–§15.9:
  * all eleven new modules are in `lean/MathProofs/Erdos86/Barriers/` and are wired into `lean/Main.lean` like the
    others;
  * the preprint was revised in place under `preprints/erdos86-q8-nonodd-682/`;
  * no new top-level structure was created.

  The audit file, the constant listing, the two pass scripts, the numbering replay and the changes to the two paper
  checkers are not in the repository. They are reproduced in Appendix K. The documentation check is Appendix H's
  `doccheck.py`, unchanged (SHA-256 `fd56d0a0…`).
* **Catalogue.** Unchanged, as in §12.10.
* **Structure.** The proof follows the structure of the source:
  * the Fourier analysis on `𝔽₂^κ` (`WalshFourier`);
  * their §3 (`AlmostInteger`), §5 (`SubgroupConcentration`) and §6 (`GreenSandersTheorem`);
  * the passage to cube directions (`GreenSandersSlices`);
  * their Lemma 5.3 in four modules, joined in `ArithConcentration`: the graph lemma of
    `PathsOfLengthThree`, stated for any two finite sets and any relation, `BalogSzemerediGowers`, `ArithEnergy`
    and `RuzsaSpan`.

  The forms that take Lemma 5.3 as a hypothesis (`concentration`, `greenSanders_boolean` and
  `greenSandersDir_of_concentration`) were kept, and `SpectralTheorem` only instantiates them. So the route of commit
  `839aa5f8e` stays readable, and the proof of Lemma 5.3 could be replaced, for instance by a quantitative one,
  without touching the rest. `SpectralConditional` keeps its code and its three conditional theorems.
* **Process.**
  * Only the repo-pinned toolchain was used, with no floating pin and no install.
  * No `sorry`, `admit` or `native_decide`, no new `axiom`, and no options.
  * Builds ran one at a time. `leanchecker` was always given an explicit module and a capped cgroup.
  * V1 deleted only this lane's build products, in the worktree's own `lean/.lake/build`.
  * Every push went out fast-forward only, after the `git ls-remote` check.
  * No merge to `master`, no un-draft and no PR comment.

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

## Appendix I: `AxiomAuditBarriers5.lean` (formalize4 lane, not committed as a separate file; §15.6)

Run from `lean/` as `lake env lean <scratch>/audit/AxiomAuditBarriers5.lean`, under
`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` and `timeout 900`, after the builds of §15.4. Its
SHA-256 is `a67e38e0dcbfac9c2be7e2ed8de13f78df3c6df395ee9226689e9778f95634e1`. Its complete output is quoted in §15.6.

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
import MathProofs.Erdos86.Barriers.SquareFreeAffine
import MathProofs.Erdos86.Barriers.OutCliques
import MathProofs.Erdos86.Barriers.AffineVariance
import MathProofs.Erdos86.Barriers.GeneralAffineStability
import MathProofs.Erdos86.Barriers.OrderedRamsey
import MathProofs.Erdos86.Barriers.LinearForms
import MathProofs.Erdos86.Barriers.HeavyDirections
import MathProofs.Erdos86.Barriers.QuadraticBias
import MathProofs.Erdos86.Barriers.QuadraticBarrier
import MathProofs.Erdos86.Barriers.Supersaturation
import MathProofs.Erdos86.Barriers.QuadraticApproximate
import MathProofs.Erdos86.Barriers.SpectralCosets
import MathProofs.Erdos86.Barriers.SpectralConditional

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
example : Theorem5 := general_affine_noDeletions
example : Theorem6 := general_affine_stability
example : Theorem6_particular := general_affine_particular
example : Theorem7_linearForms := linearForms_barrier
example : Theorem7_constantGrowth := linearForms_constantGrowth
example : Theorem7_quadratic := quadratic_barrier
example : Theorem7_quadraticRate := quadratic_rate
example : Theorem7_approximate := quadratic_approximate
example : Spectral_cosets := spectral_cosets
-- Conditional reductions (not proofs of the statements): the hypothesis is explicit.
example : GreenSandersDir → Spectral_main := spectral_main_of_greenSanders
example : Spectral_main → Spectral_bounded := spectral_bounded_of_main
example : Spectral_main → Spectral_linear := spectral_linear_of_main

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
#print Theorem5
#print Theorem6
#print Theorem6_particular
#print Theorem7_linearForms
#print Theorem7_quadratic
#print Theorem7_constantGrowth
#print Theorem7_quadraticRate
#print Theorem7_approximate
#print Spectral_main
#print Spectral_bounded
#print Spectral_linear
#print Spectral_cosets
#print emptyDirections
#print dirCount
#print DirFunOfLinearForms
#print quadForm
#print DirQuadratic
#print DirFunOfCosets
#print fourierCoeff
#print algebraNorm
#print GreenSandersDir
#print SquareFreeAffine.nonconstDirs
#print SquareFreeAffine.asymOut
#print OutCliques.maxOutClique
#print OutCliques.addedDirs
#print AffineVariance.ncOut
#print AffineVariance.formSign
#print AffineVariance.highDirs
#print AffineVariance.lowDirs
#print LinearForms.IsRep
#print LinearForms.denseBound
#print LinearForms.denseDirs
#print QuadraticBias.sgn
#print QuadraticBias.IsPolar
#print QuadraticBarrier.formsBound
#print HeavyDirections.heavyDirs
#print Supersaturation.fullSquares
#print Supersaturation.superBound
#print SpectralCosets.InCoset
#print SpectralCosets.sysRank
#print SpectralCosets.CosetData
#print SpectralCosets.gapSeq
#print SpectralCosets.CosetData.Meets
#check @SquareFreeAffine.affineSeed_zeroDiag
#check @SquareFreeAffine.emptyDirections_affineSeed
#check @SquareFreeAffine.card_full_le_one
#check @SquareFreeAffine.add_eq_one_of_squareFree
#check @SquareFreeAffine.not_unlinked_at_vertex
#check @OutCliques.isBlockerSystem_maxOutClique
#check @OutCliques.exists_king
#check @OutCliques.card_addedAt_le
#check @OutCliques.card_addedIn_le
#check @AffineVariance.isBlockerSystem_ncOut
#check @AffineVariance.sum_formSign_mul_le
#check @AffineVariance.card_filter_mul_le
#check @AffineVariance.card_high_mul_le
#check @AffineVariance.card_low_sq_le
#check @GeneralAffineStability.noDeletions_arith
#check @GeneralAffineStability.stability_arith
#check @GeneralAffineStability.particular_arith
#check @OrderedRamsey.exists_homogeneous
#check @LinearForms.exists_isRep
#check @LinearForms.card_le_of_homogeneous
#check @LinearForms.card_lt_of_isRep
#check @LinearForms.density_le_of_dirFun
#check @LinearForms.denseBound_le
#check @QuadraticBias.sq_sum_sgn_le
#check @QuadraticBias.card_ker_mul
#check @QuadraticBias.exists_factor
#check @QuadraticBias.exists_dirFun_of_quadratic
#check @HeavyDirections.density_le_one
#check @HeavyDirections.density_le_heavy
#check @QuadraticBarrier.exists_isRep_heavy
#check @QuadraticBarrier.density_le_of_quadratic
#check @QuadraticBarrier.denseBound_formsBound_le
#check @Supersaturation.two_pow_le_sixteen_mul_sum
#check @Supersaturation.mul_le_of_forall_powersetCard
#check @Supersaturation.sum_card_fullSquares_le
#check @Supersaturation.mul_two_pow_le
#check @QuadraticApproximate.density_le_of_approx
#check @SpectralCosets.card_inCoset_mul_le
#check @SpectralCosets.exists_forms
#check @SpectralCosets.card_le_of_gap
#check @SpectralCosets.CosetData.card_meets_le
#check @SpectralCosets.card_le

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
#print axioms SquareFreeAffine.affineSeed_zeroDiag
#print axioms SquareFreeAffine.emptyDirections_affineSeed
#print axioms SquareFreeAffine.card_full_le_one
#print axioms SquareFreeAffine.add_eq_one_of_squareFree
#print axioms SquareFreeAffine.not_unlinked_at_vertex
#print axioms OutCliques.isBlockerSystem_maxOutClique
#print axioms OutCliques.exists_king
#print axioms OutCliques.card_addedAt_le
#print axioms OutCliques.card_addedIn_le
#print axioms AffineVariance.isBlockerSystem_ncOut
#print axioms AffineVariance.sum_formSign_mul_le
#print axioms AffineVariance.card_filter_mul_le
#print axioms AffineVariance.card_high_mul_le
#print axioms AffineVariance.card_low_sq_le
#print axioms GeneralAffineStability.noDeletions_arith
#print axioms GeneralAffineStability.stability_arith
#print axioms GeneralAffineStability.particular_arith
#print axioms OrderedRamsey.exists_homogeneous
#print axioms LinearForms.exists_isRep
#print axioms LinearForms.card_le_of_homogeneous
#print axioms LinearForms.card_lt_of_isRep
#print axioms LinearForms.density_le_of_dirFun
#print axioms LinearForms.denseBound_le
#print axioms QuadraticBias.sq_sum_sgn_le
#print axioms QuadraticBias.card_ker_mul
#print axioms QuadraticBias.exists_factor
#print axioms QuadraticBias.exists_dirFun_of_quadratic
#print axioms HeavyDirections.density_le_one
#print axioms HeavyDirections.density_le_heavy
#print axioms QuadraticBarrier.exists_isRep_heavy
#print axioms QuadraticBarrier.density_le_of_quadratic
#print axioms QuadraticBarrier.denseBound_formsBound_le
#print axioms Supersaturation.two_pow_le_sixteen_mul_sum
#print axioms Supersaturation.mul_le_of_forall_powersetCard
#print axioms Supersaturation.sum_card_fullSquares_le
#print axioms Supersaturation.mul_two_pow_le
#print axioms QuadraticApproximate.density_le_of_approx
#print axioms SpectralCosets.card_inCoset_mul_le
#print axioms SpectralCosets.exists_forms
#print axioms SpectralCosets.card_le_of_gap
#print axioms SpectralCosets.CosetData.card_meets_le
#print axioms SpectralCosets.card_le
#print axioms general_affine_noDeletions
#print axioms general_affine_stability
#print axioms general_affine_particular
#print axioms linearForms_barrier
#print axioms linearForms_constantGrowth
#print axioms quadratic_barrier
#print axioms quadratic_rate
#print axioms quadratic_approximate
#print axioms spectral_cosets
#print axioms spectral_main_of_greenSanders
#print axioms spectral_bounded_of_main
#print axioms spectral_linear_of_main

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
    `MathProofs.Erdos86.Barriers.BlockAffineStability,
    `MathProofs.Erdos86.Barriers.SquareFreeAffine, `MathProofs.Erdos86.Barriers.OutCliques,
    `MathProofs.Erdos86.Barriers.AffineVariance,
    `MathProofs.Erdos86.Barriers.GeneralAffineStability, `MathProofs.Erdos86.Barriers.OrderedRamsey,
    `MathProofs.Erdos86.Barriers.LinearForms, `MathProofs.Erdos86.Barriers.HeavyDirections,
    `MathProofs.Erdos86.Barriers.QuadraticBias, `MathProofs.Erdos86.Barriers.QuadraticBarrier,
    `MathProofs.Erdos86.Barriers.Supersaturation, `MathProofs.Erdos86.Barriers.QuadraticApproximate,
    `MathProofs.Erdos86.Barriers.SpectralCosets, `MathProofs.Erdos86.Barriers.SpectralConditional]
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

## Appendix J: other formalize4-lane scripts (not committed as separate files)

### J.1 `OtherConsts.lean` (§15.6, V39b)

Run from `lean/` as `lake env lean <scratch>/audit/OtherConsts.lean`, under the same limits as Appendix I. Its
SHA-256 is `7c3298a689ddcf30b17e74aefe674b4bc650ff09843d2df62deda4bb431f50f9`. For `SpectralCosets` and `BlockingSquares`, it prints every constant that is an inductive
type, a constructor, a recursor or a quotient constant, with its kind. Its output is quoted in §15.6.

```lean
import MathProofs.Erdos86.Barriers.SpectralCosets
import MathProofs.Erdos86.Barriers.BlockingSquares

open Lean in
run_cmd do
  let env ← getEnv
  for modName in [`MathProofs.Erdos86.Barriers.SpectralCosets,
      `MathProofs.Erdos86.Barriers.BlockingSquares] do
    let some idx := env.getModuleIdx? modName
      | throwError m!"module {modName} not found"
    for c in (env.header.moduleData[idx.toNat]!).constNames do
      let some ci := env.find? c | continue
      let kind := match ci with
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quot"
        | _ => ""
      if kind != "" then logInfo m!"{modName}: {c} ({kind})"
```

### J.2 `leancode_width.py` (§15.7)

Run from the worktree root as
`python3 -I <scratch>/t4/leancode_width.py preprints/erdos86-q8-nonodd-682/paper.tex 462`. Its SHA-256 is
`5ab2aae617f4449e2786a274da942f30e6af4b119dd910ff1c223f63cb5485db`. It exits 1 when the estimated width of some listing line exceeds the limit given as its second
argument (466 pt if none is given). Its docstring rounds the text width to 468 pt; the build log gives
`\textwidth=469.75502pt`.

```python
#!/usr/bin/env python3
"""Estimate the typeset width (pt) of every leancode line of paper.tex at \\small tt (5.25pt/char), counting
math-symbol macros by their approximate widths and \\ind/\\iind as 20/40pt. Lines wider than the 468pt text width
would wrap. Prints lines over the limit and exits 1 if any."""
import re, sys
tex = open(sys.argv[1]).read()
W = {r'\AND{}': 6.7, r'\LE{}': 7.8, r'\TO{}': 10, r'\caret{}': 5.25, r'\NN{}': 7.2, r'\RR{}': 7.2, r'\FAF{}': 9.6,
     r'\FA{}': 5.6, r'\EX{}': 5.6, r'\NIN{}': 6.7, r'\IN{}': 6.7, r'\SUB{}': 7.8, r'\NE{}': 7.8, r'\NOT{}': 6.7,
     r'\IFF{}': 10, r'\TIMES{}': 7.8, r'\CUP{}': 6.7, r'\SUM{}': 10.6, r'\EPS{}': 4.1, r'\BETA{}': 5.7,
     r'\BS{}': 5.25, r'\EQUIV{}': 7.8, r'\TR{}': 5, r'\IOTA{}': 3.5, r'\SIGMA{}': 5.7, r'\CAP{}': 6.7,
     r'\ETA{}': 4.9, r'\ZEROSUB{}': 3.5, r'\iind': 40, r'\ind': 20, r'\_': 5.25, r'\{': 5.25, r'\}': 5.25,
     r'\%': 5.25, r'\#': 5.25, r'\&': 5.25}
limit = float(sys.argv[2]) if len(sys.argv) > 2 else 466
bad = 0; worst = 0
for b in re.findall(r"\\begin\{leancode\}(.*?)\\end\{leancode\}", tex, re.S):
    for line in b.strip('\n').split('\n'):
        if line.startswith(r'\vspace'):
            continue
        w, rest = 0.0, line
        for k in sorted(W, key=len, reverse=True):
            c = rest.count(k); w += c * W[k]; rest = rest.replace(k, '')
        w += 5.25 * len(rest.lstrip(' ')) if not line.startswith('\\') else 5.25 * len(rest.strip())
        worst = max(worst, w)
        if w > limit:
            bad += 1; print(f'{w:6.0f}pt  {line}')
print(f'widest={worst:.0f}pt over_limit={bad}')
sys.exit(1 if bad else 0)
```

## Appendix K: formalize5-lane files (not committed as separate files)

Private paths are replaced by `<scratch>`, `<worktree>` and `<tectonic>` below. Each SHA-256 is that of the file as it
was run, with the real paths.

### K.1 `AxiomAuditBarriers6.lean` (§16.6, V39)

Run from `lean/` as `lake env lean <scratch>/audit/AxiomAuditBarriers6.lean`, under `systemd-run --user --scope
--quiet -p MemoryMax=8G -p MemorySwapMax=0` and `timeout 900`, after the builds of §16.4. It has 452 lines, and its
SHA-256 is `d615fda2d7d09a02d00e7fd69cd39c621eb8aecf3ec4eda1e12358ab8a68f9e1`. It is Appendix I's
`AxiomAuditBarriers5.lean` (SHA-256 `a67e38e0dcbfac9c2be7e2ed8de13f78df3c6df395ee9226689e9778f95634e1`, unchanged and
identical to the text of Appendix I) with the changes below. Its new output is quoted in §16.6, and the rest of its
output is that of §15.6.

```
$ diff AxiomAuditBarriers5.lean AxiomAuditBarriers6.lean
28a29,39
> import MathProofs.Erdos86.Barriers.WalshFourier
> import MathProofs.Erdos86.Barriers.AlmostInteger
> import MathProofs.Erdos86.Barriers.SubgroupConcentration
> import MathProofs.Erdos86.Barriers.GreenSandersTheorem
> import MathProofs.Erdos86.Barriers.GreenSandersSlices
> import MathProofs.Erdos86.Barriers.PathsOfLengthThree
> import MathProofs.Erdos86.Barriers.BalogSzemerediGowers
> import MathProofs.Erdos86.Barriers.ArithEnergy
> import MathProofs.Erdos86.Barriers.RuzsaSpan
> import MathProofs.Erdos86.Barriers.ArithConcentration
> import MathProofs.Erdos86.Barriers.SpectralTheorem
55c66,74
< -- Conditional reductions (not proofs of the statements): the hypothesis is explicit.
---
> example : Spectral_main := spectral_main
> example : Spectral_bounded := spectral_bounded
> example : Spectral_linear := spectral_linear
> example : GreenSandersDir := greenSandersDir
> example : ∀ M : ℝ, ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : GreenSanders.V κ → ℝ),
>     (∀ x, f x = 0 ∨ f x = 1) → GreenSanders.anorm f ≤ M → GreenSanders.CosetDetermined k f :=
>   GreenSanders.cosetDetermined_of_anorm_le
> example : GreenSanders.ArithConnectedConcentration := GreenSanders.arithConnectedConcentration
> -- The reductions used on the way.
58a78,79
> example : GreenSanders.ArithConnectedConcentration → GreenSandersDir :=
>   greenSandersDir_of_concentration
159a181,194
> #print GreenSanders.ArithConnectedConcentration
> #print GreenSanders.IsArithConnected
> #print GreenSanders.IndepF2
> #print GreenSanders.spanSub
> #print GreenSanders.repr2
> #print GreenSanders.V
> #print GreenSanders.dot
> #print GreenSanders.sgn
> #print GreenSanders.chi
> #print GreenSanders.fhat
> #print GreenSanders.anorm
> #print GreenSanders.Sub
> #print GreenSanders.IsCoset
> #print GreenSanders.CosetDetermined
335a371,389
> #print axioms spectral_main
> #print axioms spectral_bounded
> #print axioms spectral_linear
> #print axioms greenSandersDir
> #print axioms GreenSanders.cosetDetermined_of_anorm_le
> #print axioms greenSandersDir_of_concentration
> #print axioms GreenSanders.arithConnectedConcentration
> #print axioms GreenSanders.exists_sub_of_energy
> #print axioms GreenSanders.energy_of_arithConnected
> #print axioms GreenSanders.exists_relation
> #print axioms GreenSanders.card_sum_mem_eq
> #print axioms GreenSanders.balog_szemeredi_gowers
> #print axioms GreenSanders.balog_szemeredi_gowers_energy
> #print axioms GreenSanders.exists_popular_sums
> #print axioms GreenSanders.paths_of_length_three
> #print axioms GreenSanders.card_spanSub_le_of_card_add_le
> #print axioms GreenSanders.card_spanSub_le_of_doubling
> #print axioms GreenSanders.greenSanders_boolean
> #print axioms GreenSanders.concentration
354c408,419
<     `MathProofs.Erdos86.Barriers.SpectralCosets, `MathProofs.Erdos86.Barriers.SpectralConditional]
---
>     `MathProofs.Erdos86.Barriers.SpectralCosets, `MathProofs.Erdos86.Barriers.SpectralConditional,
>     `MathProofs.Erdos86.Barriers.WalshFourier,
>     `MathProofs.Erdos86.Barriers.AlmostInteger,
>     `MathProofs.Erdos86.Barriers.SubgroupConcentration,
>     `MathProofs.Erdos86.Barriers.GreenSandersTheorem,
>     `MathProofs.Erdos86.Barriers.GreenSandersSlices,
>     `MathProofs.Erdos86.Barriers.PathsOfLengthThree,
>     `MathProofs.Erdos86.Barriers.BalogSzemerediGowers,
>     `MathProofs.Erdos86.Barriers.ArithEnergy,
>     `MathProofs.Erdos86.Barriers.RuzsaSpan,
>     `MathProofs.Erdos86.Barriers.ArithConcentration,
>     `MathProofs.Erdos86.Barriers.SpectralTheorem]
```

### K.2 `OtherConsts6.lean` (§16.6, V39b)

Run from `lean/` as `lake env lean <scratch>/audit/OtherConsts6.lean`, under the same limits as K.1. Its SHA-256 is
`02a96d88d0a1cbac28351a575076a2c2102fdf05549800299728d977d68cad9b`. For the eleven new modules, it prints every
constant that is an inductive type, a constructor, a recursor or a quotient constant, with its kind; it is Appendix
J.1's `OtherConsts.lean` with the module list changed. Its output is quoted in §16.6.

```lean
import MathProofs.Erdos86.Barriers.WalshFourier
import MathProofs.Erdos86.Barriers.AlmostInteger
import MathProofs.Erdos86.Barriers.SubgroupConcentration
import MathProofs.Erdos86.Barriers.GreenSandersTheorem
import MathProofs.Erdos86.Barriers.GreenSandersSlices
import MathProofs.Erdos86.Barriers.PathsOfLengthThree
import MathProofs.Erdos86.Barriers.BalogSzemerediGowers
import MathProofs.Erdos86.Barriers.ArithEnergy
import MathProofs.Erdos86.Barriers.RuzsaSpan
import MathProofs.Erdos86.Barriers.ArithConcentration
import MathProofs.Erdos86.Barriers.SpectralTheorem

open Lean in
run_cmd do
  let env ← getEnv
  for modName in [`MathProofs.Erdos86.Barriers.WalshFourier,
      `MathProofs.Erdos86.Barriers.AlmostInteger,
      `MathProofs.Erdos86.Barriers.SubgroupConcentration,
      `MathProofs.Erdos86.Barriers.GreenSandersTheorem,
      `MathProofs.Erdos86.Barriers.GreenSandersSlices,
      `MathProofs.Erdos86.Barriers.PathsOfLengthThree,
      `MathProofs.Erdos86.Barriers.BalogSzemerediGowers,
      `MathProofs.Erdos86.Barriers.ArithEnergy,
      `MathProofs.Erdos86.Barriers.RuzsaSpan,
      `MathProofs.Erdos86.Barriers.ArithConcentration,
      `MathProofs.Erdos86.Barriers.SpectralTheorem] do
    let some idx := env.getModuleIdx? modName
      | throwError m!"module {modName} not found"
    for c in (env.header.moduleData[idx.toNat]!).constNames do
      let some ci := env.find? c | continue
      let kind := match ci with
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quot"
        | _ => ""
      if kind != "" then logInfo m!"{modName}: {c} ({kind})"
```

### K.3 `final_pass.sh` (§16.4)

Run as `bash <scratch>/t5/final_pass.sh`. Its SHA-256 is
`64a2c72d11a1cbb5fff5a391b8de28811b86d065d80ec8bafc37f398ad207a13`. Both pass scripts log each step through `run.sh`
(`<scratch>/t3/run.sh`, SHA-256 `22b1448b9ba6c4d59599c04f6e71ff5bf9383939841151ff1182b16bbb3cd134`), which writes the
date, the command, its output and `exit=N`:

```bash
#!/usr/bin/env bash
# usage: run.sh LOG command...   (writes header, command, output, exit code)
LOG=$1; shift
{
  echo "\$ date -u: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "\$ $*"
} > "$LOG"
"$@" >> "$LOG" 2>&1
rc=$?
echo "exit=$rc" >> "$LOG"
exit $rc
```

The pass script:

```bash
#!/usr/bin/env bash
# Final verification pass of math-formalize5-293. Runs every step one after another.
set -u
S=<scratch>
W=<worktree>
R=$S/t3/run.sh
cd "$W/lean"
export PATH=$HOME/.elan/bin:$PATH
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0
MODS="SpectralConditional WalshFourier AlmostInteger SubgroupConcentration GreenSandersTheorem GreenSandersSlices PathsOfLengthThree BalogSzemerediGowers ArithEnergy RuzsaSpan ArithConcentration SpectralTheorem"
B=MathProofs/Erdos86/Barriers
FILES=""; for M in $MODS; do FILES="$FILES $B/$M.lean"; done
k=1
next() { printf -v L "%s/t5/logs/final-%02d-%s.log" "$S" "$k" "$1"; k=$((k+1)); }
count() { local c=0 M; for M in $MODS; do c=$((c+$(find .lake/build -path "*/Erdos86/Barriers/$M.*" | wc -l))); done; echo "$c"; }
# delete the build products of the 12 new or modified modules
next delete
{ echo "\$ date -u: $(date -u +%Y-%m-%dT%H:%M:%SZ)"; echo "\$ git rev-parse HEAD: $(git rev-parse HEAD)"
  echo "count=$(count)"
  for M in $MODS; do find .lake/build -path "*/Erdos86/Barriers/$M.*" -exec rm -f {} +; done
  echo "count=$(count)"; echo "exit=0"; } > "$L" 2>&1
# build each module from source, in dependency order
for M in $MODS; do next "build-$M"; $R "$L" /usr/bin/time -f 'wall=%e s maxrss=%M KB' lake build "MathProofs.Erdos86.Barriers.$M"; done
# default target
next build-default; $R "$L" /usr/bin/time -f 'wall=%e s maxrss=%M KB' lake build
# each module again with warnings as errors
for M in $MODS; do next "werror-$M"
  $R "$L" systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 timeout 1500 lake env lean -DwarningAsError=true "$B/$M.lean"; done
# kernel replay of each module
for M in $MODS; do next "leanchecker-$M"
  $R "$L" systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0 timeout 900 lake env bash -c "PATH=$TC/bin:\$PATH LEAN_PATH=$TC/lib/lean:\$LEAN_PATH /usr/bin/time -f 'wall=%e s maxrss=%M KB' leanchecker MathProofs.Erdos86.Barriers.$M"; done
# axiom audit
next audit; $R "$L" /usr/bin/time -f 'wall=%e s maxrss=%M KB' systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 timeout 900 lake env lean "$S/audit/AxiomAuditBarriers6.lean"
# scans
next scan-forbidden; $R "$L" grep -n -w -E "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial" $FILES Main.lean
next scan-options; $R "$L" grep -n -E "set_option|maxHeartbeats|maxRecDepth" $FILES
# statement layer and untouched modules unchanged since the tranche-4 head
next diff-unchanged; $R "$L" git diff --exit-code aad422be2 HEAD -- $B/Cube.lean $B/Seeds.lean $B/Statements.lean $B/C4Free.lean $B/WeightBlocksExact.lean $B/LayerSeed.lean $B/LayerDensity.lean $B/WeightBlocksDensity.lean $B/TransitiveExact.lean $B/TournamentRank.lean $B/AffineCounting.lean $B/TournamentCounting.lean $B/BlockingSquares.lean $B/CompleteBlocks.lean $B/AffineStability.lean $B/BlockAffine.lean $B/BlockAffineStability.lean $B/SquareFreeAffine.lean $B/OutCliques.lean $B/AffineVariance.lean $B/GeneralAffineStability.lean $B/OrderedRamsey.lean $B/LinearForms.lean $B/HeavyDirections.lean $B/QuadraticBias.lean $B/QuadraticBarrier.lean $B/Supersaturation.lean $B/QuadraticApproximate.lean $B/SpectralCosets.lean MathProofs/Erdos86/NonOdd682.lean MathProofs/Erdos86/NonOddVariants.lean
# documentation check
next doccheck; $R "$L" python3 -I "$S/t3/doccheck.py" $FILES
echo "final pass done: $((k-1)) steps"
```

### K.4 `paper_pass.sh` (§16.7)

Run as `bash <scratch>/t5/paper_pass.sh`. Its SHA-256 is
`a69ca8d8679fcc4689f32d0eb03020940fd5ccf27e54d7f30f3e8a7fd39e1de7`. `<scratch>/t5/texdraft` holds the last draft build
(§16.7).

```bash
#!/usr/bin/env bash
# Logged paper checks and build of math-formalize5-293 (logs/paper5-*). Runs every step one after another.
set -u
S=<scratch>
W=<worktree>
R=$S/t3/run.sh
P=$W/preprints/erdos86-q8-nonodd-682
T=<tectonic>
L=$S/logs
# negative control: a copy of paper.tex with one edit in a new listing, against the same Lean sources
rm -rf "$S/t5/neg" && mkdir -p "$S/t5/neg/preprints/erdos86-q8-nonodd-682" && ln -s "$W/lean" "$S/t5/neg/lean"
sed 's/\\EX{} c : \\RR{}, 0 < c \\AND{}/\\EX{} c : \\RR{}, 0 \\LE{} c \\AND{}/' "$P/paper.tex" \
  > "$S/t5/neg/preprints/erdos86-q8-nonodd-682/paper.tex"
$R "$L/paper5-01-cmp-draft.log" cmp "$P/paper.tex" "$S/t5/texdraft/paper.tex"
$R "$L/paper5-02-listing.log" python3 -I "$S/t5/listing_check5.py" "$W"
$R "$L/paper5-03-listing-negative.log" python3 -I "$S/t5/listing_check5.py" "$S/t5/neg"
$R "$L/paper5-04-negative-diff.log" diff "$P/paper.tex" "$S/t5/neg/preprints/erdos86-q8-nonodd-682/paper.tex"
$R "$L/paper5-05-width.log" python3 -I "$S/t5/leancode_width5.py" "$P/paper.tex" 462
# fresh build directory holding only a copy of paper.tex
rm -rf "$S/t5/tex2" && mkdir -p "$S/t5/tex2" && cp "$P/paper.tex" "$S/t5/tex2/" && cd "$S/t5/tex2" || exit 1
SOURCE_DATE_EPOCH=1796860800 $R "$L/paper5-06-tectonic.log" "$T" --only-cached --untrusted --keep-logs paper.tex
$R "$L/paper5-07-warnings.log" grep -c -i -E "overfull|underfull|missing character|undefined|Token not allowed|LaTeX Warning|Font Warning" paper.log
# warnings of every TeX pass, as Tectonic prints them (paper.log keeps only the last pass)
$R "$L/paper5-07b-tectonic-warnings.log" grep -c -i "warning" "$L/paper5-06-tectonic.log"
$R "$L/paper5-08-pdfinfo.log" pdfinfo paper.pdf
$R "$L/paper5-09-pdffonts.log" pdffonts paper.pdf
pdftotext paper.pdf paper.txt
$R "$L/paper5-10-unresolved.log" grep -c "??" paper.txt
$R "$L/paper5-11-cmp-rebuild.log" cmp "$S/t5/texdraft/paper.pdf" "$S/t5/tex2/paper.pdf"
cp "$S/t5/tex2/paper.pdf" "$P/paper.pdf"
$R "$L/paper5-12-cmp-copied.log" cmp "$S/t5/tex2/paper.pdf" "$P/paper.pdf"
$R "$L/paper5-13-cmp-source.log" cmp "$S/t5/tex2/paper.tex" "$P/paper.tex"
cd "$W" || exit 1
$R "$L/paper5-14-sha.log" sha256sum preprints/erdos86-q8-nonodd-682/paper.tex preprints/erdos86-q8-nonodd-682/paper.pdf
$R "$L/paper5-15-numstat.log" git diff --numstat HEAD -- preprints/erdos86-q8-nonodd-682/paper.tex
$R "$L/paper5-16-size.log" bash -c 'wc -l < preprints/erdos86-q8-nonodd-682/paper.tex; stat -c %s preprints/erdos86-q8-nonodd-682/paper.pdf; git show HEAD:preprints/erdos86-q8-nonodd-682/paper.pdf | wc -c'
$R "$L/paper5-17-text.log" bash -c "pdftotext preprints/erdos86-q8-nonodd-682/paper.pdf - | grep -c \$'\\xef\\xbf\\xbd'; pdftotext preprints/erdos86-q8-nonodd-682/paper.pdf - | wc -w"
$R "$L/paper5-18-script-sha.log" sha256sum "$S/t5/listing_check5.py" "$S/t5/leancode_width5.py" "$S/t5/paper_rev5.py" "$S/t5/final_pass.sh" "$S/t5/paper_pass.sh" "$S/audit/AxiomAuditBarriers6.lean"
echo "paper pass done"
```

### K.5 Changes to the two paper checkers (§16.7)

`listing_check5.py` (SHA-256 `029b86ae549c6dbc253a4a20a6b4bc5850476d3239bd4a31075eb4ee2b908f4c`) is §15.7's
`listing_check4.py` (SHA-256 `71bd28ea3b21236271622cccbdc57d67f5c1dd0f9a639ff5b651d45dd4e0b70a`) with these changes:

```
$ diff listing_check4.py listing_check5.py
4c4,5
< modules and the Erdos86 barrier modules."""
---
> modules and the Erdos86 barrier modules. Version 5: also splits on `abbrev` and `structure`, ignores
> doc comments in the source (listings omit them), and knows the macros KAPPA, OR and CALC."""
9a11
> src = re.sub(r"/--.*?-/", " ", src, flags=re.S)
18c20
<         (r"\IOTA{}", "ι"), (r"\SIGMA{}", "σ"), (r"\CAP{}", "∩"), (r"\ETA{}", "η"), (r"\ZEROSUB{}", "₀"),
---
>         (r"\IOTA{}", "ι"), (r"\SIGMA{}", "σ"), (r"\CAP{}", "∩"), (r"\ETA{}", "η"), (r"\KAPPA{}", "κ"), (r"\OR{}", "∨"), (r"\CALC{}", "𝒞"), (r"\ZEROSUB{}", "₀"),
31c33
<     for d in re.split(r"(?<!noncomputable )(?=\b(?:noncomputable def|def|theorem) )", t):
---
>     for d in re.split(r"(?<!noncomputable )(?=\b(?:noncomputable def|def|theorem|abbrev|structure) )", t):
```

`leancode_width5.py` (SHA-256 `32555f7b848ed2f4ba99e15d37fcb1405563e6c4895cec6cad4c5b01c1d1b835`) is Appendix J.2's
`leancode_width.py` (SHA-256 `5ab2aae617f4449e2786a274da942f30e6af4b119dd910ff1c223f63cb5485db`) with widths for the
three new macros:

```
$ diff leancode_width.py leancode_width5.py
11c11
<      r'\ETA{}': 4.9, r'\ZEROSUB{}': 3.5, r'\iind': 40, r'\ind': 20, r'\_': 5.25, r'\{': 5.25, r'\}': 5.25,
---
>      r'\ETA{}': 4.9, r'\KAPPA{}': 5.0, r'\OR{}': 6.7, r'\CALC{}': 7.0, r'\ZEROSUB{}': 3.5, r'\iind': 40, r'\ind': 20, r'\_': 5.25, r'\{': 5.25, r'\}': 5.25,
```

### K.6 `numbering.py` (§16.3)

Run as `python3 -I <scratch>/t5/scripts/numbering.py <scratch>/t5/gs-x/BoolSpecNorm.tex`. Its SHA-256 is
`98eb537a87189529b76e8615b1d260319cb6e7f95949ec51bfba40d15b225900`. It replays the shared `[subsection]` counter of
the source: every `\section` starts a new section number, and every `\subsection` and every theorem-like environment
that the source declares on that counter takes the next number.

```python
import re, sys
envs = {'theorem','proposition','lemma','corollary','conjecture','roughdef','definition','problem','example','question'}
sec = 0; sub = 0
for ln, line in enumerate(open(sys.argv[1], encoding='utf-8', errors='replace'), 1):
    s = line.split('%')[0] if not line.lstrip().startswith('\\%') else line
    if re.search(r'\\section\*', s):
        continue
    if re.search(r'\\section\{', s):
        sec += 1; sub = 0
        print(f'{ln}: SECTION {sec}: {s.strip()[:70]}')
        continue
    if re.search(r'\\subsection\{', s):
        sub += 1
        print(f'{ln}:   subsection {sec}.{sub}')
        continue
    for m in re.finditer(r'\\begin\{(\w+)\}(\[[^\]]*\])?', s):
        if m.group(1) in envs:
            sub += 1
            print(f'{ln}:   {m.group(1)} {sec}.{sub} {m.group(2) or ""}')
```

### K.7 Other lane files

`paper_rev5.py`, the script that made the first edits of the paper revision (§16.7), has SHA-256
`7d8ab9a55cf9a6a5304bf181da1d56a26c4869f7540a8d4255b36408849bebd7`. It is not reproduced: the committed `paper.tex`
and its diff are the record of that revision.
