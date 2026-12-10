# VERIFY-329: verification of math-proofs PR #329 (marked-triple floor counterexample)

* **Lane:** math-verify-329 · **Date:** 2026-12-09 (PST) · **Machine:** nibbles (x86-64 Linux)
* **Verifier:** Claude Opus 5.5 (`claude-opus-5-5`), launched by the orchestrator brief `/tmp/brief-math-verify-329.md`
* **Worktree:** `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-329`, detached HEAD
  `8405094ab7a5003d7446f8ae40c398f833c3070c`. This equals the PR #329 head `8405094a` (checked with `gh pr view 329`).
  The PR adds only the four dossier files.
* **Dossier:** `research/reports/2026-12-07-marked-triple-counterexample/`

## Verdict: **PASS** (merge bar: Lean proof verified + paper PDF made)

| Check (brief task) | Result |
|---|---|
| 1. Scope stated honestly | Done (§1). **Only the seven-element counterexample is Lean-verified.** The infinite family, the localization lemma and the D≤4 enumeration are written proofs or unverified C++. The README says so. |
| 2. Fresh build on the repo pin (Lean v4.35.0, Mathlib `56a0058`) | **PASS**: `lean --trust=0 -DwarningAsError=true`, exit 0, 0 errors, 0 warnings |
| 3. `sorry` / `admit` / `native_decide` / `axiom` declarations | **PASS**: 0 hits in the source grep, the build log and the environment scan |
| 4. `#print axioms`, all 15 declarations | **PASS**: `[propext, Classical.choice, Quot.sound]`; `roster_length` uses only `[propext]` |
| (extra) Kernel replay with `leanchecker` | **PASS**: exit 0, with 2 negative controls |
| (extra) External kernel `nanoda_bin` 0.4.19 | **PASS**: 4,394 declarations checked, no type-checker errors, only the 3 standard axioms allowed; 1 negative control |
| 5. Statement fidelity | **PASS**: no weakening, vacuity or trivialising hypothesis. Bridging lemmas were proved in a separate audit (§5). |
| 6. `paper.pdf` | **PASS**: 8 pages, 103,680 bytes, sha256 `42cb6561…3fee`, renders (pdfinfo, pdftotext, Ghostscript, visual check) |

Caveats that do not change the verdict, because they lie outside the formal claim:
* The infinite even-degree family (Ω(√D) loss) and the localization lemma are **written proofs only**. The
  D=2,3,4 exhaustive search is an **unverified C++ program**. I re-ran it, reproduced its outputs and read both
  proofs without finding a gap (§5.3), but none of this is formal verification.
* The README and the PR body disagree about the review status of the family proof (§5.4). The paper follows the
  README's more conservative wording.
* The README reports a Lean 4.34.1 build. The repository pin is Lean 4.35.0, which is what I built with (§5.4).

---

## 1. Scope: what is claimed and what is proved (task 1)

**The question being refuted.** The README calls it "the proposed universal triple floor on the R-D math board",
an internal research conjecture. Its source is draft PR #318 (branch `brian/poset-shared-middle-budget-20261207`,
file `marked-path/ANTICHAIN-TRIPLE.md`, which I read with `gh api`). There, for a,b,c pairwise incomparable in a finite
poset of maximum incomparability degree D and H(D)=binom(2D,D), the "proposed global floor" is
**Pr[a before b before c] ≥ 1/H(D)**. #318's `COMPARABLE-TRIPLE.md` proves it in writing when some pair is
comparable and says: "The three-pairwise-incomparable case remains open here."

**What PR #329 claims.** These are taken from the README, which is the only prose file; there is no separate PROOF file.

| # | Claim | Status in the dossier | Status after this lane |
|---|---|---|---|
| A | A 7-element poset (z<w<a, c<x<y, z<b<y), marks a,b,c pairwise incomparable, maximum incomparability degree exactly 4, has 71 linear extensions with exactly one realising a<b<c. So Pr = 1/71 < 1/70 = 1/binom(8,4), and the proposed floor fails at D=4. | Lean, kernel-checked | **Verified** (Lean 4.35.0 kernel, `leanchecker`, nanoda; independent Python) |
| B | Infinite family: for k≥1, n=2k+1, D=2k+2, exactly one target extension and N/binom(2D,D)=Ω(√D). So no fixed constant multiple of 1/binom(2D,D) is a valid floor. This is an upper obstruction only. | Written proof | Written proof only. I read it and found no gap. The closed form was checked against brute-force posets for k≤8. **Not formally verified.** |
| C | Localization: for a k-mark antichain, the probability is a weighted average over induced middle posets on ≤ k(D−k+2) vertices, each unmarked vertex missing some mark. | Written proof | Written proof only. I read it and found no gap. **Not formally verified.** |
| D | Exhaustive k=3 search: D=2 has 1 case with minimum 1/6; D=3 has 86 labelled cases with minimum 1/20; D=4 has 10,642 labelled cases with minimum 1/71. | Unverified C++ | Re-run, outputs reproduced exactly. **Not formally verified.** |

The formal (Lean) scope of the PR is **claim A only**. It is a disproof of an internal conjecture. It is not a result
about the 1/3–2/3 conjecture and makes no priority claim, and both the README and the paper say so.

## 2. Fresh build (task 2)

**Toolchain.** `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`. The binary is
`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`, which reports "Lean (version 4.35.0,
x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)".

**Mathlib from cache, not rebuilt.** This worktree has no `lean/.lake`. I reused the already-built package tree of the
sibling worktree `worktrees/math-verify-322/lean/.lake/packages` **read-only**, through `LEAN_PATH`. No `lake` command was
run against it and nothing was written there. Checks before use:
* `lean/lake-manifest.json` is byte-identical between the two worktrees (`diff` exit 0).
* All 9 packages (mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries, Cli) have
  `git rev-parse HEAD` equal to the manifest `rev`, and `git status --porcelain --untracked-files=no` is clean.
  Mathlib is at `56a005855ea17e0b0958f73ec801ae140b0a1679`, which matches `lean/lakefile.lean`.
* Lean would refuse oleans built by a different compiler version. The build loads `Mathlib` successfully.

**Clean state.** The dossier file is not part of any `lean_lib`. It is a standalone file, and before the build there
were no `.olean`, `.ilean` or `.c` artifacts for it, either in the dossier or in the empty scratch output directory.
I wrote the fresh olean to the session scratchpad, not to the repo.

**Command** (S = session scratchpad, D = dossier, T = toolchain bin, LP = the 8 package `.lake/build/lib/lean` dirs plus `$S/build`):

```
env LEAN_PATH="$LP" $T/lean --trust=0 -DwarningAsError=true -R $D \
    -o $S/build/TripleFloorCounterexample.olean -i $S/build/TripleFloorCounterexample.ilean \
    $D/TripleFloorCounterexample.lean
```

| Item | Value |
|---|---|
| Source sha256 | `ad96c95c7257bcbae9b2e8bddf802d480cc9cbd0a68651341a37f472667da418` |
| Exit code | **0** |
| Errors / warnings | 0 / 0. stdout contains only the 15 `#print axioms` lines, and stderr is empty apart from the `/usr/bin/time` report. |
| Wall time / peak RSS | 47.0 s / 7.2 GB |
| Output | `TripleFloorCounterexample.olean` (176,792 B), `.ilean` (15,891 B) |

## 3. Forbidden constructs (task 3)

* **Source grep** over the dossier `.lean` file, with
  `grep -n -E '\b(sorry|admit|native_decide|axiom|unsafe|partial|implemented_by|extern|opaque|decide := true|Lean\.ofReduceBool|ofReduceBool|trustCompiler)\b'`,
  gives **0 hits** (grep exit 1).
* **Build log**: 0 occurrences of `sorry`, `warning` or `error`.
* **Environment scan** of the fresh olean (Appendix A, `#audit_329`) covers all 39 constants of the module, which are 28
  theorems and 11 definitions. It finds no `axiom` declarations, no unsafe or partial definitions and no constant
  depending on `sorryAx`. The union of axioms used is `[Quot.sound, Classical.choice, propext]`.
* Other options in the file: `set_option maxRecDepth 100000` and `set_option maxHeartbeats 0`. These are
  resource limits only, with no soundness effect. There are two `instance : DecidableRel …` declarations, each
  `inferInstanceAs` on list membership. There are no `macro`, `elab`, `syntax`, `notation` or `attribute`
  declarations, and the only import is `import Mathlib`.

**Result: 0 hits. PASS.**

## 4. Axioms (task 4)

**4.1 In-file `#print axioms`.** This is the verbatim output of the fresh build:

```
'TripleFloorCounterexample.roster_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.roster_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.base_roster_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.extensions_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.extensions_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.target_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.irreflexive' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.transitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.max_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.marked_antichain' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.roster_length' depends on axioms: [propext]
'TripleFloorCounterexample.total_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.target_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TripleFloorCounterexample.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every line is standard-only. There is no `sorryAx`, no `Lean.ofReduceBool` and no `Lean.trustCompiler`.

**4.2 Independent audit.** Appendix A was compiled against the fresh olean, with exit code 0. Its axiom output:

```
'Audit329.lt_iff_transGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit329.degree_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit329.probability_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit329.extension_ranks' depends on axioms: [propext, Classical.choice, Quot.sound]
constants in TripleFloorCounterexample: 39 (theorems 28, definitions 11)
axiom declarations: []
unsafe/partial definitions: []
constants depending on sorryAx: []
union of axioms used by all dossier constants: [Quot.sound, Classical.choice, propext]
```

**4.3 Kernel replay with `leanchecker`.** The command was
`env PATH="$T:$PATH" LEAN_PATH="$LP" $T/leanchecker TripleFloorCounterexample`. It exited 0 and printed nothing
(18.8 s). Two negative controls show that it really loads the fresh olean:
* `leanchecker TripleFloorCounterexampleNOPE` gives "Could not find any oleans for: TripleFloorCounterexampleNOPE" and exit 1.
* `leanchecker TripleFloorCounterexample` with the scratch build dir removed from `LEAN_PATH` gives "Could not find any
  oleans for: TripleFloorCounterexample" and exit 1.

**4.4 External kernel: nanoda.** `nanoda_bin` 0.4.19 ships in the toolchain directory and is an independent Rust
type checker for Lean 4.
* Export: `leanexport TripleFloorCounterexample -- <the 15 declarations>` gives exit 0, 6.7 s, 18,063,233 bytes and
  345,049 lines (lean4export 3.1.0, Lean 4.35.0). The export declares exactly 3 axioms: `propext`,
  `Classical.choice` and `Quot.sound`.
* Check: the config was `permitted_axioms = [propext, Classical.choice, Quot.sound]`,
  `unpermitted_axiom_hard_error = true` and `nat_extension = string_extension = true`. The run exited 0 in 6.6 s with
  "Checked 4394 declarations with no typechecker errors". It also reported "1 pretty printer errors: Unable to print
  axioms", which is a cosmetic pretty-printer message and not a type-checking result.
* Negative control: with `Quot.sound` dropped from the permitted list, the run gives "Error: export file declares
  unpermitted axiom "Quot.sound"" and exit 1.

## 5. Statement fidelity (task 5)

### 5.1 Exact elaborated statements

These come from `#check` in Appendix A.

```
irreflexive : ∀ (u : Fin 7), ¬lt u u
transitive : ∀ (u v w : Fin 7), lt u v → lt v w → lt u w
max_degree : (∀ (u : Fin 7), degree u ≤ 4) ∧ degree 0 = 4
marked_antichain : incomparable 0 1 ∧ incomparable 0 2 ∧ incomparable 1 2
roster_iff : ∀ (p : List (Fin 7)), p ∈ roster ↔ p.Perm [0, 1, 2, 3, 4, 5, 6]
roster_nodup : roster.Nodup
legal_iff : ∀ (p : List (Fin 7)), legal p = true ↔ ∀ (u v : Fin 7), lt u v → List.idxOf u p < List.idxOf v p
extensions_iff : ∀ (p : List (Fin 7)),
  p ∈ extensions ↔ p.Perm [0, 1, 2, 3, 4, 5, 6] ∧ ∀ (u v : Fin 7), lt u v → List.idxOf u p < List.idxOf v p
extensions_nodup : extensions.Nodup
target_iff : ∀ (p : List (Fin 7)),
  p ∈ target ↔ p ∈ extensions ∧ List.idxOf 0 p < List.idxOf 1 p ∧ List.idxOf 1 p < List.idxOf 2 p
roster_length : roster.length = 5040
total_count : extensions.length = 71
target_exact : target = [[5, 6, 0, 1, 2, 3, 4]]
counterexample : target.length > 0 ∧ target.length * (2 * 4).choose 4 < extensions.length
```

The definitions are printed in Appendix A's output. `edges` is the list
`[(1,4),(2,3),(2,4),(6,0),(3,4),(5,0),(5,1),(5,6),(5,4)]`, with a=0, b=1, c=2, x=3, y=4, z=5, w=6. `lt u v` is
`(u,v) ∈ edges`, `incomparable u v` is `u ≠ v ∧ ¬lt u v ∧ ¬lt v u`, and `degree u` is
`(univ.filter (incomparable u)).card`. `roster` is `[0..6].permutations'`, `extensions` is `roster.filter legal` and
`target` is `extensions.filter marked`.

### 5.2 Mapping to the informal claim (claim A)

| Informal claim | Lean evidence | Fidelity |
|---|---|---|
| The order is the one generated by z<w<a, c<x<y, z<b<y, and has 9 pairs | `edges`, with `irreflexive` and `transitive` making it a strict partial order. The **new audit lemma** `lt_iff_transGen` proves `lt u v ↔ Relation.TransGen gen u v` for the six README generators. | exact |
| Degrees (4,4,4,4,2,2,4), D=4 exactly | `max_degree` gives all ≤4 and deg a = 4. The **new audit lemma** `degree_vector` proves the full vector. | exact. D is exactly 4, so the floor tested is 1/binom(8,4). |
| a,b,c pairwise incomparable, the case #318 leaves open | `marked_antichain` | exact |
| 71 linear extensions | `extensions_iff` says membership means being a permutation of all 7 elements that respects `lt` by position, which is the definition of a linear extension. `extensions_nodup` gives no double counting, and `total_count` gives length 71. **New audit lemma** `extension_ranks`: each member has length 7, no duplicates and contains every element, so `idxOf` is its rank function. | exact |
| Exactly one extension has a<b<c, namely z,w,a,b,c,x,y | `target_iff` and `target_exact` (`[5,6,0,1,2,3,4]` = z,w,a,b,c,x,y) | exact |
| Pr = 1/71 < 1/70 | `counterexample`: target nonempty and `|target|·70 < |extensions|`. The **new audit lemma** `probability_form` gives `(|target| : ℚ)/|extensions| = 1/71 < 1/binom(8,4)`. | exact |

**Flags:**
* **No weakening.** Every number in the README is pinned exactly, not just bounded.
* **No vacuity.** The target event is nonempty: `target.length > 0` is proved and the witness is literal. The marks are a
  genuine antichain, and `lt` is a genuine strict order.
* **No trivialising hypothesis.** The theorems have no hypotheses. All are closed statements about one explicit finite
  object.
* **Representation note, not a defect.** Lean does not state Question 1.1 as a universally quantified proposition and
  does not prove its formal negation. "Linear extension" and "uniform probability" are encoded by the duplicate-free list
  of order-respecting permutations. This is the standard definition, and the audit lemmas above make each bridging
  step explicit. Mathlib has no notion of counting linear extensions to connect to instead.
* The counts are proved with `rfl` and `decide`, meaning kernel reduction of Mathlib's `permutations'` and `List.filter`.
  No `native_decide` is used, and both `leanchecker` and nanoda re-checked them.

### 5.3 Claims B–D: read and corroborated, not verified

* **B, the infinite family.** I checked each step of the README argument. The degree counts hold, including deg b =
  2n−2k = D. The target is unique. The N formula counts (word, cut) pairs. T_A ≤ n−(X−k) and T_C ≥ n+(X−k+1) on
  X ≥ k+1. The hypergeometric law is symmetric about k+½ with maximum atom O(n^{-1/2}). The window-mass and tail
  argument gives E[G] ≥ (ε/2)√n. The identity binom(2n,n)/binom(2n+2,n+1) = (n+1)/(2(2n+1)) holds. I found no gap.
  Numerically, my independent script (Appendix B) builds P_k literally for k=1..8. It confirms max degree = D with all
  three marks at degree D, the antichain, exactly 1 target extension, and N equal to the closed form. The ratio
  N/(binom(2D,D)·√D) goes 0.507, 0.425, …, 0.287 for k=1..8, then 0.230, 0.196, 0.179, 0.167 and 0.159 at k=20, 50, 100,
  200 and 400. Successive differences shrink by about 1/√2 per doubling, which is consistent with a positive limit of
  about 0.14 and with Ω(√D). The k=1 member is exactly the 7-element witness.
* **C, localization.** I checked the low/high dichotomy, the prefix/suffix disjointness, the block size
  k+k(D−k+1), the fiber bijection with extensions of the induced middle (the concatenation stays in the same fiber), and
  the averaging. I found no gap. Induced subposets keep D(Q) ≤ D and keep each unmarked vertex's missing mark.
* **D, enumeration.** I compiled with `g++ -O3 -std=c++20` (exit 0) and ran `./localized_triples 2|3|4`, all exit 0
  in under 0.1 s each. The output is `min 1/6 checked 1`, then `min 1/20 checked 86`, then `min 1/71 checked 10642 bestm 4`.
  The reported D=4 minimiser decodes to the witness: z below {a,b}, w below a above z, x above c, y above {b,c} and
  above z,x. I did not audit the program for exhaustiveness, and it is not formally verified.
* **Python replay** (`python3 -I triple_floor_replay.py`) exits 0. It prints the literal counts
  `abc=1, acb=2, bac=2, bca=12, cab=12, cba=42`, degrees `(4,4,4,4,2,2,4)` and target `zwabcxy`. Its family
  assertions pass for k=1..29.
* **Independent Python** (Appendix B) exits 0 with "ALL CHECKS PASSED". It uses a down-set DP rather than
  permutation enumeration. It checks that the transitive closure of the README generators equals the Lean `edges`, that
  N=71 with target 1, the six-order distribution, and the 140−35−35+1 inclusion–exclusion terms one by one, together with
  the family checks above.

### 5.4 Small, non-blocking inaccuracies in the PR text

1. **Lean version.** The README says "Lean 4.34.1 with cached Mathlib". The reproduction line is
   `lean +leanprover/lean4:v4.34.1 … with Mathlib pinned by the existing repository environment`. The repository pin
   (`lean/lean-toolchain`, since commit `19fa073df`, 2026-11-28) is **v4.35.0**, so the 4.34.1 line cannot load the
   repo's Mathlib oleans as written. I built with the pin, and it passes. The paper records the 4.35.0 result.
2. **Review status of the family proof.** The PR body says the family's "written proof [was] independently reviewed by
   Brian and Peter on R-D math board". The README, which is the committed artifact, says "the infinite-family argument
   and localization below are written proofs, awaiting independent review". The paper uses the README's wording.
3. The README's "all 15 audited declarations have only standard axioms" is correct. `roster_length` uses only
   `[propext]`, which is a subset of the standard axioms.

## 6. Paper (task 6)

| Item | Value |
|---|---|
| Source | `research/reports/2026-12-07-marked-triple-counterexample/paper.tex` (sha256 `0b4b27a0a61c8ec1be4422cef3c8c2c2901c4545aa406f2f16c8d7bf42cdeac6`) |
| PDF | `research/reports/2026-12-07-marked-triple-counterexample/paper.pdf` |
| Pages / size | **8** pages (US letter, PDF 1.5) / **103,680** bytes |
| sha256 | `42cb6561e5a6f92ccc157f071721814a6c8f5a0470b537b0aaf8563ee1e73fee` |
| Metadata | Title "A counterexample to a proposed floor for three marked orders in posets of bounded incomparability degree"; Author "Derek Blair" |
| TeX route | `pdflatex`, `latexmk`, `xelatex`, `lualatex` and TinyTeX are **not installed**: none is on PATH and a filesystem search found none. I used the existing **Tectonic 0.17.0** (XeTeX engine) at `/usr/lib/chatgpt/resources/tectonic/tectonic`, which ships with an installed app, so nothing was installed. It ran offline against its existing cache, as `tectonic --only-cached --keep-logs paper.tex` in a scratch directory, and the PDF was then copied into the dossier, so no aux or log files land there. Exit 0 and **no TeX warnings** in the final run. The offline cache lacks tikz, pict2e, xcolor and enumitem, so the Hasse diagram uses the core `picture` environment with `\qbezier`. |
| Render checks | `pdfinfo` reports 8 pages. `pdftotext` extracts 3,745 words with no `??` unresolved references. Ghostscript renders all 8 pages to PNG (exit 0), and `gs -sDEVICE=nullpage` exits 0. I inspected pages 1, 2, 3, 4, 6, 7 and 8 visually; the figure, tables, verbatim block and references are all correct. |

**Contents:**
* Title, author "Derek Blair" and date.
* An abstract with the exact scope. It says that only the 7-element counterexample is machine-checked, that the family
  and the localization are written proofs, that the enumeration is unverified, and that the paper is not about 1/3–2/3
  and makes no priority claim.
* §1: definitions, Question 1.1 (the floor), Theorem 1.2 (kernel-checked), Theorem 1.3 (family; written), Proposition 1.4
  (localization; written) and Observation 1.5 (enumeration; unverified), followed by a scope paragraph.
* §2: the witness, with a Hasse diagram, the incomparability sets, the 140−35−35+1 count, the unique target and the
  six-order distribution.
* §3: the family proof, following the README, with a table of exact values for k≤8.
* §4: the localization proof and a description of the enumeration.
* §5: the Lean encoding, the 15 statements in ASCII transliteration, the bridge argument, the audit lemmas, the
  build/axiom/leanchecker/nanoda results, and what is not formalized.
* §6: reproducibility, with file hashes and commands.
* Attribution, as in the README (Brian: the question and #318; Cleveland: the counterexample and localization).
* References: those cited in the dossier (Aires–Chan–Pak–Panova arXiv:2609.30888v2 and internal draft #318), plus the
  standard Lean 4 and Mathlib citations.

## 7. Files changed (task 8)

All changes are **uncommitted**. Nothing was committed or pushed, and no PR comment was posted.

* `research/reports/2026-12-07-marked-triple-counterexample/paper.tex` (new)
* `research/reports/2026-12-07-marked-triple-counterexample/paper.pdf` (new)
* `research/reports/2026-12-07-marked-triple-counterexample/VERIFY-329.md` (new, this file)

No tracked file was modified. The four original dossier files keep their committed sha256 values
(`ad96c95c…` .lean, `48239bb7…` .py, `12abd715…` .cpp, `b3497701…` README). Build products, logs, the audit file and
the scripts live only in the session scratchpad `/tmp/claude-1000/s/321738489612/scratchpad/`. The sibling worktree
`math-verify-322` was only read. Disk: 222 GB free on `/` throughout, well above the 100 GB floor. Nothing was installed.

---

## Appendix A: Lean audit file (`Audit329.lean`, not part of the dossier)

It was compiled from the scratch build dir with `env LEAN_PATH="$LP" $T/lean --trust=0 Audit329.lean` and exited 0.
Its output is quoted in §4.2 and §5.1.

```lean
import TripleFloorCounterexample

/-! Independent audit for PR #329 (verify lane math-verify-329). Not part of the dossier. -/

open Lean Elab Command
open TripleFloorCounterexample

namespace Audit329

-- Exact elaborated statements
#check @TripleFloorCounterexample.irreflexive
#check @TripleFloorCounterexample.transitive
#check @TripleFloorCounterexample.max_degree
#check @TripleFloorCounterexample.marked_antichain
#check @TripleFloorCounterexample.roster_iff
#check @TripleFloorCounterexample.roster_nodup
#check @TripleFloorCounterexample.legal_iff
#check @TripleFloorCounterexample.extensions_iff
#check @TripleFloorCounterexample.extensions_nodup
#check @TripleFloorCounterexample.target_iff
#check @TripleFloorCounterexample.roster_length
#check @TripleFloorCounterexample.total_count
#check @TripleFloorCounterexample.target_exact
#check @TripleFloorCounterexample.counterexample

-- Definitions the statements depend on
#print TripleFloorCounterexample.edges
#print TripleFloorCounterexample.lt
#print TripleFloorCounterexample.incomparable
#print TripleFloorCounterexample.degree
#print TripleFloorCounterexample.roster
#print TripleFloorCounterexample.legal
#print TripleFloorCounterexample.marked
#print TripleFloorCounterexample.extensions
#print TripleFloorCounterexample.target

/-! ### Fidelity bridges (new, kernel-checked here) -/

/-- The README's generating relations: z<w<a, c<x<y, z<b<y
(a=0, b=1, c=2, x=3, y=4, z=5, w=6). -/
def gen (u v : Fin 7) : Prop :=
  (u, v) ∈ ([(5,6), (6,0), (2,3), (3,4), (5,1), (1,4)] : List (Fin 7 × Fin 7))

instance : DecidableRel gen := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ ([(5,6), (6,0), (2,3), (3,4), (5,1), (1,4)] : List (Fin 7 × Fin 7))))

theorem gen_sub_lt : ∀ u v : Fin 7, gen u v → lt u v := by decide

theorem lt_two_step : ∀ u v : Fin 7, lt u v → gen u v ∨ ∃ w, gen u w ∧ gen w v := by decide

/-- The dossier's `lt` is exactly the transitive closure of the README generators. -/
theorem lt_iff_transGen (u v : Fin 7) : lt u v ↔ Relation.TransGen gen u v := by
  constructor
  · intro h
    rcases lt_two_step u v h with h | ⟨w, h1, h2⟩
    · exact .single h
    · exact .tail (.single h1) h2
  · intro h
    induction h with
    | single h => exact gen_sub_lt _ _ h
    | tail _ hbc ih => exact transitive _ _ _ ih (gen_sub_lt _ _ hbc)

/-- The README's degree vector for (a,b,c,x,y,z,w). -/
theorem degree_vector : (List.finRange 7).map degree = [4, 4, 4, 4, 2, 2, 4] := by decide

/-- `lt` packaged as Mathlib's strict order class. -/
instance : IsStrictOrder (Fin 7) lt where
  irrefl := irreflexive
  trans := transitive

/-- Probability form of `counterexample`: 1/71 < 1/binom(8,4) = 1/70. -/
theorem probability_form :
    ((target.length : ℚ) / extensions.length) = 1 / 71 ∧
    ((target.length : ℚ) / extensions.length) < 1 / (Nat.choose (2 * 4) 4 : ℚ) := by
  rw [target_exact, total_count]
  refine ⟨by norm_num, ?_⟩
  rw [show Nat.choose (2 * 4) 4 = 70 by decide]
  norm_num

/-- Every extension's position map is a bijection onto positions `0..6`
(`idxOf` is injective on the extension and lands below 7). -/
theorem extension_ranks (p : List (Fin 7)) (hp : p ∈ extensions) :
    p.length = 7 ∧ p.Nodup ∧ ∀ u : Fin 7, u ∈ p := by
  have hperm := ((extensions_iff p).1 hp).1
  refine ⟨hperm.length_eq, hperm.nodup_iff.2 (by decide), fun u => hperm.mem_iff.2 ?_⟩
  exact base_roster_complete u

#print axioms lt_iff_transGen
#print axioms degree_vector
#print axioms probability_form
#print axioms extension_ranks

/-! ### Environment scan of the dossier module -/

elab "#audit_329" : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? `TripleFloorCounterexample
    | throwError "module TripleFloorCounterexample not loaded"
  let names : Array Name := env.constants.fold (init := #[]) fun acc n _ =>
    if env.getModuleIdxFor? n == some idx then acc.push n else acc
  let mut axDecls : Array Name := #[]
  let mut nonSafe : Array Name := #[]
  let mut sorryUsers : Array Name := #[]
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let mut used : NameSet := {}
  for n in names do
    match env.find? n with
    | some (.axiomInfo _) => axDecls := axDecls.push n
    | some (.thmInfo _) => nThm := nThm + 1
    | some (.defnInfo d) =>
        nDef := nDef + 1
        if d.safety != .safe then nonSafe := nonSafe.push n
    | some (.opaqueInfo o) => if o.isUnsafe then nonSafe := nonSafe.push n
    | _ => pure ()
    let axs ← liftCoreM (Lean.collectAxioms n)
    for a in axs do used := used.insert a
    if axs.contains ``sorryAx then sorryUsers := sorryUsers.push n
  logInfo m!"constants in TripleFloorCounterexample: {names.size} (theorems {nThm}, definitions {nDef})\n\
    axiom declarations: {axDecls}\n\
    unsafe/partial definitions: {nonSafe}\n\
    constants depending on sorryAx: {sorryUsers}\n\
    union of axioms used by all dossier constants: {used.toList}"

#audit_329

end Audit329
```

## Appendix B: independent Python cross-check (`independent_check.py`, not part of the dossier)

Run as `python3 -I independent_check.py`, exit 0, 2.4 s. Verbatim output follows the source.

```python
"""Independent cross-check for PR #329 (verify lane math-verify-329).

Written from the README text only, not from the dossier's replay script.
Counts linear extensions with a down-set DP (no permutation enumeration),
builds the family posets explicitly, and checks every numeric claim.
"""
from functools import lru_cache
from itertools import permutations
from math import comb, sqrt
import sys


def closure(n, gens):
    rel = [[False] * n for _ in range(n)]
    for u, v in gens:
        rel[u][v] = True
    for k in range(n):
        for i in range(n):
            if rel[i][k]:
                for j in range(n):
                    if rel[k][j]:
                        rel[i][j] = True
    for i in range(n):
        assert not rel[i][i], "cycle"
    return rel


def count_ext(n, rel, extra=()):
    """Number of linear extensions of rel plus extra strict relations (down-set DP)."""
    r = [row[:] for row in rel]
    for u, v in extra:
        r[u][v] = True
    r = closure(n, [(i, j) for i in range(n) for j in range(n) if r[i][j]]) if extra else r
    pred = [sum(1 << i for i in range(n) if r[i][j]) for j in range(n)]
    full = (1 << n) - 1

    @lru_cache(maxsize=None)
    def f(s):
        if s == full:
            return 1
        return sum(f(s | 1 << v) for v in range(n) if not s >> v & 1 and pred[v] & ~s == 0)

    out = f(0)
    f.cache_clear()
    return out


def degrees(n, rel):
    return [sum(1 for j in range(n) if j != i and not rel[i][j] and not rel[j][i]) for i in range(n)]


# ---- seven-element witness, labels as in the Lean file: a=0 b=1 c=2 x=3 y=4 z=5 w=6
a, b, c, x, y, z, w = range(7)
gens = [(z, w), (w, a), (c, x), (x, y), (z, b), (b, y)]
rel = closure(7, gens)
pairs = sorted((u, v) for u in range(7) for v in range(7) if rel[u][v])
lean_edges = sorted([(1, 4), (2, 3), (2, 4), (6, 0), (3, 4), (5, 0), (5, 1), (5, 6), (5, 4)])
assert pairs == lean_edges, (pairs, lean_edges)
assert degrees(7, rel) == [4, 4, 4, 4, 2, 2, 4]
assert not any(rel[p][q] for p in (a, b, c) for q in (a, b, c))
N = count_ext(7, rel)
T = count_ext(7, rel, [(a, b), (b, c)])
assert (N, T) == (71, 1)
assert T * comb(8, 4) < N
# all six marked orders
orders = {}
for o in permutations((a, b, c)):
    orders["".join("abc"[i] for i in o)] = count_ext(7, rel, [(o[0], o[1]), (o[1], o[2])])
assert orders == {"abc": 1, "acb": 2, "bac": 2, "bca": 12, "cab": 12, "cba": 42}, orders
assert sum(orders.values()) == 71
# README inclusion-exclusion: 140 - 35 - 35 + 1
rel0 = closure(7, [(z, w), (w, a), (c, x), (x, y)])
assert count_ext(7, rel0) == 140
assert count_ext(7, rel0, [(b, z)]) == 35  # violates z<b
assert count_ext(7, rel0, [(y, b)]) == 35  # violates b<y
assert count_ext(7, rel0, [(b, z), (y, b)]) == 1
print("witness: edges match Lean, degrees (4,4,4,4,2,2,4), N=71, target=1, marked orders", orders)


# ---- infinite even-degree family, built literally as a poset
def family(k):
    n = 2 * k + 1
    A = list(range(n))            # A_1..A_n -> 0..n-1
    C = list(range(n, 2 * n))     # C_1..C_n -> n..2n-1
    bb = 2 * n
    g = [(A[i], A[i + 1]) for i in range(n - 1)] + [(C[i], C[i + 1]) for i in range(n - 1)]
    g += [(A[k - 1], bb), (bb, C[k + 1])]  # A_k < b < C_{k+2}
    r = closure(2 * n + 1, g)
    return n, r, A[n - 1], bb, C[0]


def formula(k):
    n = 2 * k + 1
    return sum(comb(i + j, i) * comb(2 * n - i - j, n - i) for i in range(k, n + 1) for j in range(k + 2))


rows = []
for k in range(1, 9):
    n, r, ma, mb, mc = family(k)
    V = 2 * n + 1
    Dk = n + 1
    deg = degrees(V, r)
    assert max(deg) == Dk and deg[ma] == Dk and deg[mb] == Dk and deg[mc] == Dk, (k, deg)
    assert not any(r[p][q] for p in (ma, mb, mc) for q in (ma, mb, mc))
    Nk = count_ext(V, r)
    Tk = count_ext(V, r, [(ma, mb), (mb, mc)])
    assert Tk == 1 and Nk == formula(k), (k, Nk, formula(k), Tk)
    H = comb(2 * Dk, Dk)
    assert Nk > H
    rows.append((k, Dk, Nk, H, Nk / H, Nk / H / sqrt(Dk)))
for row in rows:
    print("family k=%d D=%d N=%d binom(2D,D)=%d ratio=%.4f ratio/sqrt(D)=%.4f" % row)
# larger k from the closed formula only
for k in (20, 50, 100, 200, 400):
    n = 2 * k + 1
    Dk = n + 1
    print("formula k=%d D=%d ratio/sqrt(D)=%.4f" % (k, Dk, formula(k) / comb(2 * Dk, Dk) / sqrt(Dk)))
print("ALL CHECKS PASSED")
```

Output:

```
witness: edges match Lean, degrees (4,4,4,4,2,2,4), N=71, target=1, marked orders {'abc': 1, 'acb': 2, 'bac': 2, 'bca': 12, 'cab': 12, 'cba': 42}
family k=1 D=4 N=71 binom(2D,D)=70 ratio=1.0143 ratio/sqrt(D)=0.5071
family k=2 D=6 N=962 binom(2D,D)=924 ratio=1.0411 ratio/sqrt(D)=0.4250
family k=3 D=8 N=13785 binom(2D,D)=12870 ratio=1.0711 ratio/sqrt(D)=0.3787
family k=4 D=10 N=203510 binom(2D,D)=184756 ratio=1.1015 ratio/sqrt(D)=0.3483
family k=5 D=12 N=3059630 binom(2D,D)=2704156 ratio=1.1315 ratio/sqrt(D)=0.3266
family k=6 D=14 N=46560204 binom(2D,D)=40116600 ratio=1.1606 ratio/sqrt(D)=0.3102
family k=7 D=16 N=714632445 binom(2D,D)=601080390 ratio=1.1889 ratio/sqrt(D)=0.2972
family k=8 D=18 N=11038304750 binom(2D,D)=9075135300 ratio=1.2163 ratio/sqrt(D)=0.2867
formula k=20 D=42 ratio/sqrt(D)=0.2303
formula k=50 D=102 ratio/sqrt(D)=0.1955
formula k=100 D=202 ratio/sqrt(D)=0.1788
formula k=200 D=402 ratio/sqrt(D)=0.1673
formula k=400 D=802 ratio/sqrt(D)=0.1593
ALL CHECKS PASSED
```
