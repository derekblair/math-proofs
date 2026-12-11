# VERIFY-310: verification of math-proofs PR #310 (Erdős #934, t ≥ 3)

- **Lane:** math-verify-310, run 2026-12-09 US/Pacific on nibbles (x86_64 Linux). BRIEF.md is timestamped 16:17:56 PT; the first build started 2026-12-10T00:24:49Z (16:24:49 PT).
- **PR:** #310, "Erdős #934 (t≥3): stability/globalization lemmas, counting barrier, Krein obstruction — partial/negative results (draft)".
- **Head / base:** head `393ed31e5abfe013af80041b925cd1e353e166f9`, base `master`. The worktree was checked out detached at the head and was never switched.
- **Scope of the PR:** this dossier (1,621 files) plus one Lean file, `lean/Mathproofs/Combinatorics/Erdos934SmallDelta.lean` (1,300 lines). That file is the only `.lean` file the PR adds or changes. The dossier directory itself contains no `.lean` files.
- **PR state (read only):** GitHub draft (`isDraft: true`). The PR body opens with "**Draft. Do not merge.**"

## Verdict

**FAIL at the verified-proof + PDF bar (headline bar).**

The PR's headline theorem has no Lean statement. That theorem is ω(L(G)^t) ≤ (3/2 − 10^{−(0.31t+7)})Δ^t for 3 ≤ t ≤ 200. It appears in the README title and "Bottom line", in the PR body ("Headline"), in `paper/e934.tex` (Theorem `thm:lat`) and in `notes/LATERAL_2T.md`. The other main claims have no Lean statement either; this includes everything named in the PR title (stability/globalization lemmas, counting barrier, Krein obstruction). Under the brief's rule this is a FAIL however well the ingredients verify. The headline results are AI-verified only (`verify/VERDICT*.md`), not machine-checked and not peer reviewed.

What does verify is a **component (partial-scope) result**, and it passes every check:

- **Lean proof:** the small-Δ, t = 4 bound is a clean, faithful, kernel-checked Lean proof. Its main theorem is `SimpleGraph.e934_t4_le_572`: if Δ(G) ≤ Δ ≤ 5, every clique in L(G)⁴ has ≤ 572 edges, ≤ Δ⁴ edges, and < Δ⁴ edges when Δ ≥ 2.
  - Fresh build: exit 0.
  - Proof holes: 0 `sorry`, `admit` or `native_decide`.
  - Axioms: only `propext`, `Classical.choice` and `Quot.sound`.
  - `leanchecker` replay: exit 0.
- **Paper PDF:** made. It is `paper.pdf`, 8 pages; details in "Paper PDF" below.

## 1. What is claimed and how it is scoped

There is no `PROOF*.md` in the dossier. The README and the PR body make these claims:

| Claim | Where | Dossier's own status | Lean statement? |
|---|---|---|---|
| **Headline:** ω(L(G)^t) ≤ (3/2 − 10^{−(0.31t+7)})Δ^t for 3 ≤ t ≤ 200 (t = 3: 10⁻⁸); Ω(1/(t·2^t)) for t > 200 | README title / bottom line; PR body; e934.tex thm:lat; notes/LATERAL_2T.md | AI-verified (VERDICT9), not peer reviewed; t > 200 is a sketch | **No** |
| t = 3: (3/2 − 10⁻¹⁰)Δ³; 10⁻⁹ conditional on Lemma K3 | T3_SQF.md; thm:t3, thm:t3k3 | 10⁻¹⁰ "TWICE INDEPENDENTLY AI-VERIFIED (VERDICT8 + Neon lane 2, round 37)"; README says the conditional 10⁻⁹ "is not the headline" and fails if K₃ is tripled | **No** |
| 4 ≤ t ≤ 200: c_t = 10^{−(0.62t+8)}; every t ≥ 4: some explicit c_t > 0 | SQRT_FREE.md, T_GEN.md; thm:allt | AI-verified (VERDICT7, VERDICT3) | **No** |
| Stability and globalization lemmas (master inequality, Lemmas S, S′, DS, Theorem G) | STABILITY.md, GLOBAL_S.md | README: "routine extension of CCJK; audited" (root audits plus an independent checker) | **No** |
| Two-point counting barrier: every intersection number p^k_ij of the formal array {Δ,Δ−1,Δ−1;1,1,Δ/2} is a nonnegative integer for even Δ | README § "The barrier" (which cites APPROACH2_T3.md and scripts/pk_sym.py); e934.tex thm:barrier | closed forms plus a script | **No** |
| Krein obstruction: Krein q²₃₃ < 0 for the formal array (even Δ ≥ 8); Neon's degree-4 Krein/Schur test K4 is first-order violated by it; formal Krein failure for every t ≥ 3; minimal test degree t+1 | README (§ "The barrier"; "General t" bullet); notes/GEN_T.md; e934.tex thm:mindeg | README: "PROVED for every t ≥ 3, for all sufficiently large Δ (verified for t = 3…12 in VERDICT2)" | **No** |
| 4^{−t} barrier for positivity-test arguments | BARRIER_4T.md | README: "INDEPENDENTLY AI-VERIFIED (VERDICT7), not peer reviewed; scope: monomial-ℓ¹ error model only" | **No** |
| Δ = 6, t = 4: \|E\| ≤ 1306 by a multi-root argument; \|E\| ≤ 1299 for 6-regular H = G | PR body; notes/neon26/R8.md (Thm R8.3), DELTA6_REGULAR_19.md, G6_ROUND21.md, CLOSURE_1299.md | PR body: 1306 "PROVED" (from AI reviewer Neon, re-derived); "1299 (girth 6) is still open"; "The general case 1297–1306 is OPEN" | **No** |
| h₃(4) = 71 (R6.1 at (3,4) gives 70, plus O₄) | LIT_17.md; PR body | hand proof; "Lean corollary queued" | **No** |
| **Small Δ, t = 4:** \|E\| ≤ 585 for Δ ≤ 5, refined to ≤ 572 < 625; so ω(L(G)⁴) < Δ⁴ for 2 ≤ Δ ≤ 5. Also the single-root certificate bound (all t ≥ 2) and the elementary bound 1 + 2Σ_{k≤t}(Δ−1)^k | SMALLDELTA_16.md (+ addendum, round 17); PR body | "Lean-verified" | **Yes:** `e934_t4_le_572`, `e934_t4_le_585`, `e934_root_bound`, `e934_card_le_of_near`, `e934_t4_small_delta` |

**Honest scope:** the only machine-checked mathematics in PR #310 is the last row, a **small-Δ, t = 4 component**.

- Per the dossier's own literature note (LIT_17), 585 coincides with the maximum CCJK state after their Prop. 13. The consequence "ω(L(G)⁴) < Δ⁴ for Δ ≤ 5" is therefore described there as folklore-level.
- The 572 refinement and the Lean proof are what is new. The novelty claim rests on a limited search and was not re-checked here.
- The README never mentions the Lean file or SMALLDELTA_16.md.

## 2. Fresh build from clean state

**Environment**
- Toolchain: `leanprover/lean4:v4.35.0`. `lean --version` reports 4.35.0, x86_64-unknown-linux-gnu, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release. Lake 5.0.0-src+eb6cafb, run via `~/.elan/bin`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`, the `lake-manifest.json` pin.
- File hashes (SHA-256):
  - Lean file: `6a4f3f66eb926795cb53795342a5ffaa74a398e68ba032debc41cc05f84e6af6`
  - `lean/lean-toolchain`: `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`
  - `lean/lake-manifest.json`: `9957e236de957d7118a8a018622500ae3d787ddf94ef90691c0cb79baa843350`

**Dependencies**
- The worktree had no `lean/.lake`.
- Dependency sources came from sibling worktree math-verify-323 (`cp -a …/math-verify-323/lean/.lake/packages lean/.lake/packages`, exit 0, 7.3 GB).
- Checked afterwards: all 9 manifest packages (mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries, Cli) have git HEAD equal to the manifest rev, clean trees, and matching origin URLs.
- Mathlib was not rebuilt (see the build output below).

Commands, run in `lean/`:

| # | Command | Exit | Result |
|---|---|---|---|
| 1 | `lake exe cache get` | 0 | "No files to download", "Already decompressed 9031 file(s)": Mathlib oleans came from the local cache |
| 2 | `rm -f .lake/build/lib/lean/Mathproofs/Combinatorics/Erdos934SmallDelta.* .lake/build/ir/Mathproofs/Combinatorics/Erdos934SmallDelta.*` | 0 | No artifacts existed beforehand; the module had never been built in this worktree |
| 3 | `lake build Mathproofs.Combinatorics.Erdos934SmallDelta` | **0** | `⚠ [9047/9047] Built Mathproofs.Combinatorics.Erdos934SmallDelta (24s)` then `Build completed successfully (9047 jobs).` (28.6 s wall). Only the target module was compiled: the log has exactly one `Built` line. The other 9,046 jobs were already up to date, so no Mathlib module was rebuilt |
| 4 | `lake env lean <scratch>/AxiomCheck310.lean` | **0** | `#print axioms` output, §4 |
| 5 | `lake env leanchecker Mathproofs.Combinatorics.Erdos934SmallDelta` | **0** | Kernel replay of all the module's declarations, no output. Negative control: the same command on a nonexistent module exits 1 |
| 6 | Reproducibility: repeat #2, which now deleted 8 real artifacts (`.olean`, `.ilean`, `.trace`, `.c`, hashes), then #3 | 0, **0** | Rebuilt: `Built … (31s)`, 9047 jobs, the same 130 warnings, 0 errors. New olean sha256 `e06e0979…a3ba0` |
| 7 | #4 and #5 repeated on the rebuilt olean | **0**, **0** | Axiom output byte-identical to run 1 |

**Build warnings (130, none blocking):**
- 34 unused-tactic "should be replaced", 31 "`<;>` where `;` would suffice", 26 unused-tactic "does nothing", 26 "this tactic is never executed".
- 6 `if_pos`/`if_neg` deprecations and 2 `push_neg` deprecations.
- 3 unused section variables, 1 `haveI`→`have` suggestion, and 1 note that Mathlib is designed for use with the module system.
- **No "declaration uses 'sorry'" and no errors.**

Disk: free space on `/` stayed between 195 and 210 GB for the whole run (208 GB at start, 210 GB at the end), never near the 100 GB floor. Nothing was installed or downloaded.

## 3. sorry / admit / native_decide / axiom scan

Command: `grep -n -w -E 'sorry|admit|native_decide|axiom|axioms|opaque|unsafe|implemented_by|extern|partial|csimp|ofReduceBool|reduceBool|decide!|sorryAx|elab|macro|syntax|run_cmd|run_tac|debug|skipKernelTC|trust|set_option'` on the Lean file. It exits 1: **no hits**. Substring counts of `sorry`, `native`, `admit` and `axiom` are all 0.

`decide` appears twice: lines 240 and 243 (`e934_arith_t4`, `e934_arith_t4_strict`). Plain `decide` is checked by the kernel and is not `native_decide`.

The build log has 0 occurrences of "sorry". **Sorry count: 0.**

## 4. `#print axioms` (full output; all 65 `theorem`/`lemma`/`def` declarations of the file)

```
'SimpleGraph.e934Ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934Ball_succ_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934Ball_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.mem_e934Ball_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.mem_e934Ball_of_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_exists_nbr_prev' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_card_out_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934Layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.mem_e934Layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934Layer_succ_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.card_e934Layer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_card_le_of_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_arith_t4' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_arith_t4_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_t4_small_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934NH' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934P' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934W' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.mem_e934Layer_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_out_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_sum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934P_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934P_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934P_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934P_sum_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934P_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934W_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934W_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934W_le_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_adj_layer1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_layer_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934W_of_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934W_of_short_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_sum_swap2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934Qm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934nonH' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934hh' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934T' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.mem_e934NH' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934NH_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934Qm_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934Qm_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934Qm_off' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_low_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_Qsum' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_top_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934sv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_F2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_vertex_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_far_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934yA1' depends on axioms: [propext, Quot.sound]
'SimpleGraph.e934yA2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934yA3' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934yA4' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934yA5' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934yB1' depends on axioms: [propext, Quot.sound]
'SimpleGraph.e934yB2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934yB3' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934yB4' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934yB5' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_t4_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_t4_le_572' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimpleGraph.e934_t4_le_585' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All 65 declarations use only the standard axioms, and there is no `sorryAx` and no `Lean.ofReduceBool`. The five main theorems (`e934_t4_le_572`, `e934_t4_le_585`, `e934_root_bound`, `e934_card_le_of_near`, `e934_t4_small_delta`) each report exactly `[propext, Classical.choice, Quot.sound]`.

The check file was `import Mathproofs.Combinatorics.Erdos934SmallDelta` followed by 65 lines of the form `#print axioms SimpleGraph.<name>`.

- **Which declarations:** the 65 names are every line-initial declaration in the file: 6 `theorem`, 39 `lemma` and 20 `def`.
- **Nothing hidden:** a scan for line-initial declaration keywords (`theorem`, `lemma`, `def`, `abbrev`, `instance`, `structure`, `inductive`, `class`, `example`, `opaque`, `axiom`, with optional `private`/`protected`/`noncomputable`/attribute prefixes) finds only those 65.

## 5. Statement fidelity (Lean vs. informal claim)

The informal claim is in `notes/SMALLDELTA_16.md` and its round-17 addendum, the module docstring, and the PR body's "Small Δ, t = 4" bullet. Every hypothesis of the Lean statements was read against it.

**Matches**
- **Graph model.** The model is `G : SimpleGraph V` with `[Fintype V]`, i.e. finite simple graphs. `[DecidableEq V]` and `[DecidableRel G.Adj]` are harmless instance arguments.
- **Degree.** `∀ v, G.degree v ≤ Δ` says Δ(G) ≤ Δ. This is an upper bound, slightly more general than "max degree Δ", and it yields ω(L(G)⁴) < Δ(G)⁴ when Δ := Δ(G).
- **Edges.** `E : Finset (Sym2 V)` with `∀ f ∈ E, f ∈ G.edgeSet` makes E a set of edges of G; loops are impossible.
- **Clique in L(G)⁴.** The hypothesis is `∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → ∃ x ∈ f, ∃ y ∈ f', ∃ p : G.Walk x y, p.length + 1 ≤ 4`.
  - It says min_{x∈f, y∈f'} d_G(x,y) ≤ 3, which is exactly d_{L(G)}(f,f') ≤ 4.
  - Distances are measured in **G** (walks in G), which is the correct L(G)^t / "strong clique" semantics.
- **Conclusions.**
  - `e934_t4_le_572` proves `E.card ≤ 572 ∧ E.card ≤ Δ^4 ∧ (2 ≤ Δ → E.card < Δ^4)`, matching "≤ 572 < 625; ω(L(G)⁴) < Δ⁴ for 2 ≤ Δ ≤ 5".
  - `e934_t4_le_585` proves `E.card ≤ 585`, matching.
- **`e934_root_bound`.**
  - `hj`/`hv` encode j = Δ(H), attained at the root v.
  - `hpair`, `hcert`, `hy0`, `hα`, `hγ0`, `hγ1` are exactly the certificate conditions of R6.1/R6.2.
  - The conclusion is j + Δ Σ_{r=1}^{t−1}(Δ−1)^r + α j (Δ−1)^{t−1} with t = n + 2 (in ℚ). It matches the docstring and the note.
- **`e934_card_le_of_near` / `e934_t4_small_delta`.**
  - The hypothesis only asks each f ≠ ab to be within L-distance t of one edge ab. That is weaker than the clique condition, so the theorem is stronger than claimed.
  - `s(a,b) ∈ E` is not required, which is harmless.
  - The conclusion is the stated 1 + 2Σ_{k=1}^{t}(Δ−1)^k, and at t = 4, Δ ≤ 4, `≤ Δ^4` with strict inequality for Δ ≥ 2. This matches.

**Vacuity**
- Each hypothesis set is satisfiable by nontrivial data. Example: the 15 edges of the Petersen graph (Δ = 3, diameter 2) form a clique in L(G)³ ⊆ L(G)⁴. Any single edge also works.
- No hypothesis is contradictory or makes a conclusion trivial: the bound on |E| really comes from the degree bound plus the clique condition.
- I found **no weakening** relative to the informal small-Δ claims.

**Certificates rechecked independently** (exact `fractions.Fraction`; the script is in the appendix):
- All 10 certificates satisfy y ≥ 0, (P) and (C), with α ≥ 0 and 0 ≤ γ ≤ 1. These are the R6.2 certificates `e934yA1..5` with (α, γ) = (0,1), (½,½), (⅖,⅘), (½,11/18), (6/13,9/13), and the R6.1 certificates `e934yB1..5` with (½,1). The B weights equal the closed form y_k = k/(2(j−k)) (k ≤ j/2) and 1 − (j−k)/(2k) (k > j/2).
- R6.2 per-j bounds at Δ = 5: 421, 486, 499.8, 552, 572.69, so the maximum is ⌊7445/13⌋ = **572**.
- R6.1 per-j bounds at Δ = 5: 453, 486, 519, 552, **585**.
- These match the case bounds hard-coded in the Lean proof (`E.card < 422/487/500/553/573` and `< 454/487/520/553/586`).
- Elementary bound at t = 4: 1, 9, 61, 241, 681 for Δ = 1..5.

**Scope caveats (not fidelity defects, but must not be inflated)**
- R6.1 with its closed-form weights is formalized only through `e934_root_bound` plus the explicit certificates for j ≤ 5 at t = 4. The general-(t, j) R6.1 statement is **not** formalized as a single theorem.
- The h₃(4) ≤ 71 corollary at (t, Δ) = (3, 4) is not in the file; the note says it is "queued".
- None of the asymptotic results is formalized (§1).

## 6. Paper PDF

- **Files:**
  - `research/dossiers/erdos-934-distance-t-edge-cliques/paper.tex` (new; sha256 `ae6e80f70b71f3bbba8ca4f65f758927b70a6f1e7906a1b48390c737b1e1c22c`)
  - `research/dossiers/erdos-934-distance-t-edge-cliques/paper.pdf` (new)
- **Render check:**
  - **8 pages**, US letter, PDF 1.5, **105,105 bytes**, sha256 **`c6d455af6894b725db82904728e21986d2c261b48057038dcd9616794cae5390`**.
  - `pdfinfo` reports Pages 8, Title, and Author "Derek Blair".
  - `pdffonts` shows every font embedded.
  - `pdftotext` extracts the text.
  - All 8 pages were rendered with `pdftoppm` and inspected visually.
- **Content:**
  - Title: "Distance-4 edge cliques in graphs of maximum degree at most five: a machine-checked bound (Erdős Problem #934, small-Δ case)". Author line: "Derek Blair".
  - The abstract states the exact scope, including that the dossier's asymptotic (3/2 − c_t)Δ^t claims are not established.
  - Theorem statements, each tagged with its Lean name.
  - A proof outline that follows the Lean lemmas step by step, with the certificate and bound tables.
  - A formal-verification section with commands, exit codes, the source scan and the axioms.
  - A section "Scope: what this note does not establish", the Lean statements (ASCII transliteration) and references from the dossier (CCJK, KMP, CvBK, DSN, EP934), plus Lean 4 and Mathlib.
  - It also carries an AI-assistance disclosure.
- **TeX route:**
  - This machine has no pdflatex, latexmk, TeX Live or TinyTeX; I searched PATH and the filesystem.
  - I used the already-present **tectonic 0.17.0** binary (`~/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`) in offline mode against its existing local cache. Nothing was downloaded or installed.
  - Command: `tectonic --only-cached --keep-logs -o <scratch> paper.tex` (run in the dossier directory), then `cp <scratch>/paper.pdf .`.
  - Result: exit 0, 0 TeX warnings, 0 over/underfull boxes.
  - The source is ASCII-only and uses only packages present in the offline cache.
- **Not compiled:** the dossier's existing long draft `paper/e934.tex`. It needs `mathtools` and `enumitem`, which are not in the offline cache, and its author line is a placeholder. It is not the paper of record for this lane.

## 7. Other findings (housekeeping; not blocking the component result)

1. **CI does not check this Lean file.**
   - The repo CI (`lean_action_ci.yml`) runs `lake build` on the default target, which is `Main` → `Mathproofs`.
   - `Erdos934SmallDelta` is not imported by `Mathproofs/Combinatorics.lean` (5 modules) or by anything else.
   - Both CI runs for 393ed31e passed (18,304 jobs), but their logs never mention `Erdos934`.
   - The file is also absent from `lean/formalization.yaml`.
   - So the fresh local build in this report is currently the only check of this file.
2. **The README omits the Lean result.**
   - The dossier README (title, bottom line and contents table) never mentions the Lean file, SMALLDELTA_16.md or LIT_17.md.
   - The Lean result appears only in those notes and the PR body.
3. **The PR says not to merge.**
   - The PR is a GitHub draft and its body says "Draft. Do not merge."
   - Any merge decision should take that into account, together with the FAIL above.
4. **Lint debt.** The Lean file produces 130 linter and deprecation warnings (§2). They are harmless, but they would fail a `--wfail` build.

## 8. Files changed (all uncommitted, in this worktree)

- `research/dossiers/erdos-934-distance-t-edge-cliques/paper.tex` (new)
- `research/dossiers/erdos-934-distance-t-edge-cliques/paper.pdf` (new)
- `research/dossiers/erdos-934-distance-t-edge-cliques/VERIFY-310.md` (new; this file)

Nothing else changed:
- No tracked file was modified. `BRIEF.md` and `launch-claude-lane.sh` were already present and left as they were.
- `lean/.lake/` (dependency copy plus build outputs) is git-ignored (`.gitignore:2 /lean/.lake`).
- Logs and scratch files (`build.log`, `build2.log`, `axioms.log`, `leanchecker.log`, `AxiomCheck310.lean`, `cert_check.py`, the tectonic output) are in the session scratchpad under `/tmp/claude-1000/…/v310/`, not in the repo.
- No commits, pushes, PR comments or merges were made.

## Appendix: certificate recheck script (exact arithmetic)

```python
from fractions import Fraction as Fr
from math import floor
R62 = {1: ([0,1],Fr(0),Fr(1)), 2: ([0,Fr(1,2),1],Fr(1,2),Fr(1,2)),
       3: ([0,Fr(1,5),Fr(4,5),1],Fr(2,5),Fr(4,5)), 4: ([0,Fr(1,6),Fr(1,2),Fr(5,6),1],Fr(1,2),Fr(11,18)),
       5: ([0,Fr(3,26),Fr(4,13),Fr(9,13),Fr(23,26),1],Fr(6,13),Fr(9,13))}
R61 = {1: ([0,1],Fr(1,2),Fr(1)), 2: ([0,Fr(1,2),1],Fr(1,2),Fr(1)), 3: ([0,Fr(1,4),Fr(3,4),1],Fr(1,2),Fr(1)),
       4: ([0,Fr(1,6),Fr(1,2),Fr(5,6),1],Fr(1,2),Fr(1)), 5: ([0,Fr(1,8),Fr(1,3),Fr(2,3),Fr(7,8),1],Fr(1,2),Fr(1))}
def check(j,y,a,g):
    y=[Fr(v) for v in y]; ok = all(v>=0 for v in y) and a>=0 and 0<=g<=1
    ok &= all(y[p]+y[q]>=1 for p in range(j+1) for q in range(j+1) if p+q>=j)
    ok &= all(y[k]*(j-m) <= a*k+g*max(0,k-m) for k in range(j+1) for m in range(j+1))
    return ok
bound = lambda D,j,a,t=4: j + D*sum((D-1)**r for r in range(1,t)) + a*j*(D-1)**(t-1)
# Output (run 2026-12-09): every certificate cert_ok=True;
# R6.2, Delta=5: 421, 486, 499.8, 552, 572.692 -> 572 ; Delta=4: 157,185,191.4,214 ; Delta=3: 43,52,54.6
# R6.1, Delta=5: 453, 486, 519, 552, 585 ; elementary t=4 bound: {1:1,2:9,3:61,4:241,5:681}
```
