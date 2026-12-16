# VERIFY-322: verification of math-proofs PR #322 (kmedian Problem 5.2, convex K_{2,3} or Q3^-)

* **Lane:** math-verify-322 · **Date:** 2026-12-09 (PST) · **Machine:** nibbles (x86-64 Linux, 16 threads, 30 GB RAM)
* **Verifier:** Claude Opus 5.5 (`claude-opus-5-5`), launched by the orchestrator's `BRIEF.md`
* **Worktree:** `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-322`, detached HEAD
  `085098a36ea7b007e28e9adab527bf229e4480e9` (PR #322 head `085098a3`). Relative to the master merge `c8cec2d7c`,
  the PR adds only the 15 dossier files (+1940 lines).
* **Dossier:** `research/kmedian-p52-convex/`

## Verdict: **PASS** (merge bar: Lean proof verified + paper PDF made)

| Check (brief task) | Result |
|---|---|
| 2. Fresh build on the repo pin (Lean v4.35.0, Mathlib `56a0058`), 8/8 modules | **PASS**: every module exit 0, 0 errors |
| 3. `sorry` / `admit` / `native_decide` / `axiom` declarations | **PASS**: 0 hits in the source grep, the build logs and an environment scan |
| 4. `#print axioms`, main theorems | **PASS**: `[propext, Classical.choice, Quot.sound]` only |
| (extra) Kernel replay with `leanchecker` | **PASS**: 8/8 modules exit 0 |
| 5. Statement fidelity vs arXiv:2612.06800v1 | **PASS**: no weakening, vacuity or trivialising hypothesis found |
| 6. `paper.pdf` | **PASS**: 10 pages, 112,646 bytes, renders (pdfinfo, pdftotext, Ghostscript, visual check) |

Caveats that do not change the verdict:
* Independent human expert review is still pending, as the README says.
* The README has a few small, non-blocking inaccuracies (§5.3).

---

## 1. Scope: what is claimed and what is proved (task 1)

**Problem 5.2** (Yan–Xie–Huang–Xu, arXiv:2612.06800v1, §5), verbatim: *"Does every non-median K2,4-free k-median graph
contain a convex Q3- or a convex K2,3?"*

**Informal claim** (README "Theorem", PROOF.md "Claim"): let G be a connected graph with a medico vertex μ. If G is not
median and has no K_{2,4}, then G contains a convex K_{2,3} or a convex induced Q3^-. The README states this for finite
graphs.

**Formal statements.** Both were built here and their axioms checked. Exact elaborated types (`#check`, from the audit
in Appendix A):

```
@P52.problem_5_2 : ∀ {V : Type u_1} [DecidableEq V] {G : SimpleGraph V},
  G.Connected →
    (∃ μ, P52.Medico G μ) →
      ¬P52.IsMedian G →
        P52.K24free G →
          (∃ t x1 x2 x3 y12 y13 y23, P52.IsQ G t x1 x2 x3 y12 y13 y23 ∧ P52.Convex G {t, x1, x2, x3, y12, y13, y23}) ∨
            ∃ a b c1 c2 c3, P52.IsK23 G a b c1 c2 c3 ∧ P52.Convex G {a, b, c1, c2, c3}
@P52.Fin.problem_5_2_fin : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {G : SimpleGraph V},
  G.Connected →
    (∃ μ, P52.Fin.MedicoF G μ) →
      ¬P52.Fin.IsMedianF G →
        P52.K24free G →
          (∃ t x1 x2 x3 y12 y13 y23,
              P52.IsQ G t x1 x2 x3 y12 y13 y23 ∧ P52.Fin.ConvexF G {t, x1, x2, x3, y12, y13, y23}) ∨
            ∃ a b c1 c2 c3, P52.IsK23 G a b c1 c2 c3 ∧ P52.Fin.ConvexF G {a, b, c1, c2, c3}
```

* `P52.Fin.problem_5_2_fin` (`P52/Fin.lean`) uses a finite vertex type, `Finset` intervals and `card = 1`. This is
  Problem 5.2 as posed: §2 of the paper says *"all graphs are finite, simple, and undirected unless otherwise stated"*.
* `P52.problem_5_2` (`P52/Main.lean`) allows an arbitrary vertex type and uses `Set` intervals with `∃!`. It is a strict
  generalisation to possibly infinite connected graphs, and `problem_5_2_fin` is derived from it.

**Scope assessment.** This is a full answer, not a partial or checkpoint result. Problem 5.2 is answered affirmatively
for every k ≥ 1:
* A k-median graph is connected and has at least one medico vertex.
* The proof uses only one medico vertex.
* The paper defines k-median graphs only for 1 ≤ k ≤ |V(G)|, so k = 0 is outside the question.

The formal results claim nothing beyond Problem 5.2. Release status, per the README: draft, human expert review pending,
and no adversarial model review (the agy quota is exhausted).

## 2. Fresh build (task 2)

### Environment

| Item | Value |
|---|---|
| Toolchain | `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`. `lake env lean --version` gives `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`, Lake `5.0.0-src+eb6cafb`. |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679`, as pinned in `lean/lakefile.lean` and `lean/lake-manifest.json` |
| Lake workspace | Worktree-local `lean/.lake`, which is gitignored (`.gitignore:2:/lean/.lake`). The worktree had no `.lake` beforehand. |
| Package sources | Copied with `rsync -a --exclude='/.lake/'` from a clean local checkout at exactly the manifest revisions (`/home/derekblair/projects/math-proofs-mw26a-review-20261202/lean/.lake/packages`). I checked all 9 packages: rev equals the manifest rev, no local changes, origin URL equals the manifest URL. No build products were copied. |

### Mathlib oleans: fetched from the cache, Mathlib not rebuilt

```
cd lean && PATH=$HOME/.elan/bin:$PATH lake exe cache get        # exit 0 (CACHE_GET_EXIT=0)
```

Output summary:

```
Decompressing 1574 already-cached file(s)
Attempting to download 7457 file(s) from leanprover-community/mathlib4 cache at https://cache.mathlib.org/mathlib4-master
Decompressed 7457 file(s)
Decompressed 1574 already-cached file(s)
Completed successfully in 10471 ms!
```

The result is 8,643 Mathlib `.olean` files (`Mathlib.olean` present). Lake compiled only the cache tool itself: 42 jobs
(`Cache.*`, `Batteries.Tactic.OpenPrivate`, `cache:exe`). No Mathlib library module was built.

**Shared lean-cache mismatch** (reported as `~/lean-cache/mathlib-d13f23b7/README` requires):
* The shared cache is Mathlib `d13f23b` on Lean v4.34.1, but this repo pins `56a0058` on v4.35.0. I did not use the
  shared cache.
* That README also says lanes "NEVER fetch their own copy with lake exe cache get". I read the rule as applying to lanes
  on the cache's own pin, since no shared cache exists for `56a0058`.
* I therefore fetched the pinned oleans with `lake exe cache get`, as the brief ("Mathlib oleans from cache") and
  `lean/README.md` direct. The coordinator may want to seed a shared `56a0058` cache so lanes stop fetching their own.

### Clean state, then a sequential build in dependency order

* **Stale oleans:** `find <worktree> -path '*P52*' \( -name '*.olean' -o -name '*.ilean' \)` found 0 files before the
  build, so nothing needed removing.
* **Output directory:** `OUT` was created fresh (`rm -rf $OUT; mkdir -p $OUT/P52`) and held 0 files.
* **Sources:** `sha256sum -c SHA256SUMS` gave 8/8 OK, both before the build and after all work was finished.

Run from `lean/`, with `R=…/research/kmedian-p52-convex` and
`OUT=/tmp/claude-1000/-home-derekblair-projects-math-math-proofs-worktrees-math-verify-322/7862aaa6-a7bc-4ce0-bf6e-1eb82abcbfd4/scratchpad/out-pin`:

```
for m in Base Conv L1 L2 LM Main Fin Distinct; do
  lake env bash -c "LEAN_PATH=\$LEAN_PATH:$OUT lean --root=$R -o $OUT/P52/$m.olean -i $OUT/P52/$m.ilean $R/P52/$m.lean"
done
```

| Module | exit | wall (s) | max RSS (kB)\* | errors | warnings | `.olean` bytes |
|---|---|---|---|---|---|---|
| Base | 0 | 26.16 | 6,689,112 | 0 | 0 | 1,216,696 |
| Conv | 0 | 4.76 | 6,854,892 | 0 | 12 | 2,228,744 |
| L1 | 0 | 6.90 | 7,186,576 | 0 | 8 | 3,452,960 |
| L2 | 0 | 6.87 | 7,272,016 | 0 | 0 | 1,712,800 |
| LM | 0 | 5.20 | 6,938,008 | 0 | 0 | 1,208,528 |
| Main | 0 | 4.04 | 6,770,248 | 0 | 7 | 868,432 |
| Fin | 0 | 4.11 | 6,730,836 | 0 | 0 | 195,936 |
| Distinct | 0 | 5.26 | 6,725,744 | 0 | 2 | 203,656 |

**ALL_EXIT=0** (build window 12:28:20 to 12:29:24 PST). \*GNU `time -v` maximum RSS includes memory-mapped Mathlib
`.olean` pages.

## 3. `sorry` / `admit` / `native_decide` / `axiom` (task 3): 0 hits

**Source grep** (run in the dossier):

```
grep -nE '\b(sorry|admit|native_decide|axiom|axioms|decide|opaque|implemented_by|extern|unsafe|partial|csimp|skipKernelTC|ofReduceBool|ofReduceNat|trustCompiler|sorryAx)\b' P52/*.lean
```

There are exactly 4 hits, all of them `#print axioms` commands rather than declarations: `Main.lean:227`,
`Distinct.lean:67`, `Distinct.lean:68` and `Fin.lean:63`.

The other source checks are also clean:
* The only `set_option` lines are `linter.unusedSectionVars false` and `linter.unusedVariables false`, in 6 files.
* There is no `maxHeartbeats`, `debug.*` or trust option.
* There are no `macro`, `elab`, `syntax`, `notation`, `instance` or `attribute` declarations.
* All imports are `Mathlib` or other `P52.*` modules.

**Build logs:**
* There are 0 occurrences of "sorry" across all 8 logs, and 0 errors.
* There are 29 warnings, all style lints: 27 `linter.unusedSimpArgs` (Conv 12, L1 8, Main 7) and 2
  `linter.unusedSectionVars` (`Distinct.lean:17` and `:50`, where `[DecidableEq V]` is unused in `IsQ.distinct` and
  `IsK23.distinct`).

**Environment scan** (Appendix A, `#audit_p52`, run on the fresh oleans) covered all 482 constants defined in the 8
modules: 453 theorems and 23 definitions. It found:
* no `axiom` declarations;
* no unsafe or partial definitions;
* no constant that depends on `sorryAx`.

## 4. Axioms (task 4)

**4.1 In-file `#print axioms`.** This is the verbatim build output from `Main.lean`, `Fin.lean` and `Distinct.lean`:

```
'P52.problem_5_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.Fin.problem_5_2_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.IsQ.card' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.IsK23.card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**4.2 Independent audit.** The file in Appendix A imports `P52.Main`, `P52.Fin` and `P52.Distinct` from the fresh `OUT`
and exited with code 0. Its verbatim output:

```
'P52.problem_5_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.Fin.problem_5_2_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.L1' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.convK23' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.isMedian' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.QC_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.prop33' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.medEx' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.medUn' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.Fin.card_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.IsQ.distinct' does not depend on any axioms
'P52.IsQ.nodup' depends on axioms: [propext]
'P52.IsQ.card' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.IsK23.distinct' does not depend on any axioms
'P52.IsK23.nodup' depends on axioms: [propext]
'P52.IsK23.card' depends on axioms: [propext, Classical.choice, Quot.sound]
modules found: 8/8
constants in dossier modules: 482 (theorems 453, definitions 23)
axiom declarations: []
unsafe/partial definitions: []
constants depending on sorryAx: []
union of axioms used by all dossier constants: [Quot.sound, Classical.choice, propext]
```

**4.3 Kernel replay.** `lake env bash -c "LEAN_PATH=\$LEAN_PATH:$OUT leanchecker P52.<m>"` exited with code 0 and printed
nothing for each of `Base Conv L1 L2 LM Main Fin Distinct` (4.0 to 8.5 s each). Two negative controls show that
`leanchecker` really loads the fresh oleans:
* `leanchecker P52.DoesNotExist` gives "Could not find any oleans for: P52.DoesNotExist" and exit 1.
* `leanchecker P52.Main` without `OUT` on `LEAN_PATH` gives exit 1.

## 5. Statement fidelity (task 5)

I compared the statements against the arXiv:2612.06800v1 HTML full text, read on 2026-12-09. Quotes are from the paper.

| Notion | Paper | Lean | Assessment |
|---|---|---|---|
| Conventions | "all graphs are finite, simple, and undirected unless otherwise stated" (§2) | `SimpleGraph V`; `[Fintype V]` in the Fin version, any `V` in the general one | Fin version faithful; general version is a strict extension |
| Interval | "I(u,v) the set of all vertices lying on shortest u,v-paths" | `I G a b := {w \| G.dist a w + G.dist w b = G.dist a b}`; `IF` = same as `Finset` | Faithful under `G.Connected`, where Mathlib's `dist` is the graph distance |
| Median graph | "\|I(x,y,z)\|=1 for all x,y,z∈V(G)", with I(x,y,z) := I(x,y)∩I(x,z)∩I(y,z) | `IsMedian`: `∀ u v w, ∃! m, m ∈ I u v ∩ I v w ∩ I u w`; `IsMedianF`: `card = 1` | Faithful |
| Medico vertex | "\|I(μ,u,v)\|=1 for all u,v∈V(G)" (Introduction, unnumbered) | `Medico` / `MedicoF` require it only for `u ≠ μ`, `v ≠ μ`, `u ≠ v` | The hypothesis is formally weaker, so the theorem is at least as strong. The omitted cases hold automatically in connected graphs. Faithful. |
| k-median graph | "at least k distinct vertices μ1,…,μk" are medico, with "1≤k≤\|V(G)\|" | `∃ μ, Medico G μ` | Covers every k ≥ 1, since k = 1 is the weakest case |
| Connectedness | "Every k-median graph is connected." (§2) | hypothesis `G.Connected` | Harmless: every k-median graph satisfies it |
| H-free | "contains no induced subgraph isomorphic to H" | `K24free`: no `a ≠ b` and pairwise-distinct `c1..c4` with the 8 edges and 7 non-edges | Faithful (induced). Medico graphs are bipartite, so this equals subgraph-freeness. |
| Convex | "S⊆V(G) is convex if I(u,v)⊆S for all u,v∈S, and an induced subgraph G[S] is convex if S is convex" | `Convex G S` / `ConvexF G S` on the witness vertex set | Faithful |
| Q3^- | "Q_n^- … obtained from Q_n by deleting one vertex"; Fig. 1(b): Q3^- = Q3 − {111} | `IsQ`: 9 edges and 12 non-edges, i.e. all 21 pairs | Faithful as an induced Q3^-. `IsQ.distinct` and `IsQ.card = 7` give 7 distinct vertices. |
| K_{2,3} | complete bipartite K_{a,b} | `IsK23`: a ≠ b, the c's distinct, 6 edges and 4 non-edges (all 10 pairs) | Faithful as an induced K_{2,3}; `IsK23.card = 5` |
| Problem 5.2 | "Does every non-median K2,4-free k-median graph contain a convex Q3- or a convex K2,3?" | `(∃ IsQ ∧ Convex) ∨ (∃ IsK23 ∧ Convex)` | Faithful |

### 5.2 Vacuity and triviality checks

* **The hypotheses can all hold at once.** I checked this with an independent Python script (§6) on two graphs:
  * K_{2,3} has medico vertices on its 2-side, is non-median and is K_{2,4}-free.
  * Q3^- has 4 medico vertices, is non-median and is K_{2,3}-free.

  So the theorem is not vacuous. Each disjunct is also needed: K_{2,3} contains no Q3^-, and Q3^- contains no K_{2,3}.
* **The conclusion is not trivially satisfiable.**
  * `IsQ` and `IsK23` force 7 and 5 distinct vertices with the exact induced pattern (`Distinct.lean`).
  * `Convex` is interval convexity in G itself.
* **The K_{2,4}-free hypothesis does real work.** K_{2,4} is a non-median 2-median graph with no convex K_{2,3} and no
  Q3^- (checked).
* **`¬ IsMedian` is the genuine non-median condition.** In a connected graph, degenerate triples always have unique
  medians, so the hypothesis cannot be met through a degenerate triple.
* **`[DecidableEq V]` adds no restriction.** It is only an instance argument, and every type has one classically.
* **I found no weakening, vacuity or trivialising hypothesis.**

### 5.3 Non-blocking documentation notes (no change to the proof needed)

* (a) README §Lean says *"The only warnings are `linter.unusedSimpArgs` style lints."* This build also reports 2
  `linter.unusedSectionVars` warnings (`Distinct.lean:17` and `:50`). Both are style lints.
* (b) README §Statement fidelity says `Medico G μ` *"is Definition 3.1 of Hellmuth–Thekkumpadan Puthiyaveedu"*.
  * arXiv:2612.06800 defines medico vertices in an unnumbered paragraph of its introduction.
  * I did not check the numbering in Hellmuth–Thekkumpadan Puthiyaveedu.
  * The definition's content matches.
* (c) README §Replay says *"Each module peaks below 1 GiB RSS"*, while GNU `time` here reports 6.7–7.3 GB.
  * GNU `time` counts memory-mapped Mathlib `.olean` pages, so the two figures measure different things.
  * This has no bearing on correctness, and I did not investigate further.
* (d) Pre-existing on master and outside this PR: `lean/README.md` still says Lean v4.34.1 and Mathlib `d13f23b`. The pin
  files (`lean-toolchain`, `lakefile.lean`, `lake-manifest.json`) say v4.35.0 and `56a0058`, since commit `19fa073`.
* (e) PROOF.md and the Lean case structure agree; I traced L1 types A and B, `noK2`, `noK3`, `mixed`/`inward`, `stepM`
  and `medUn` against the prose. The exclusions in PROOF.md map onto the Lean proof as follows:
  * E1 is the `b ≁ y12` step in `tA_geo`;
  * E2 is the `t ≁ u` step in `tB_y2`;
  * E3 is the `t ≁ b` step in `core` inside `tB_g2`.

## 6. Independent consistency checks (not part of the proof; Appendix B)

I wrote a separate Python checker, independent of the dossier's C code. It enumerates, for each n, every bipartite graph
on n labelled vertices with a fixed bipartition. This covers every connected bipartite graph up to isomorphism, with
repetitions, and medico graphs are bipartite. Run with `python3 -I indep_check.py 9`: exit 0, 115.2 s.

| n | graphs scanned | connected | hypotheses hold | convex K_{2,3} | only convex Q3^- | counterexamples |
|---|---|---|---|---|---|---|
| 2–4 | 30 | 8 | 0 | 0 | 0 | 0 |
| 5 | 80 | 20 | 1 | 1 | 0 | 0 |
| 6 | 800 | 271 | 26 | 26 | 0 | 0 |
| 7 | 5,184 | 2,007 | 322 | 298 | 24 | 0 |
| 8 | 102,528 | 51,204 | 9,994 | 8,866 | 1,128 | 0 |
| 9 | 1,327,360 | 745,210 | 152,935 | 132,415 | 20,520 | 0 |

`TOTAL_COUNTEREXAMPLES 0`. The n ≤ 9 run used the script before I added the K_{2,4} example. That change added 2
lines (`report_example("K_{2,4}", …)` and a comment) and did not touch the exhaustive part. The K_{2,4} line comes from
a later run of the final script, `python3 -I indep_check.py 1`. The example lines it printed:

```
K_{2,3}: n=5 connected=True medico=[0, 1] median=False K24free=True convexK23=(0, 1, 2, 3, 4) convexQ3minus=None
Q_3^-: n=7 connected=True medico=[0, 1, 2, 3] median=False K24free=True convexK23=None convexQ3minus=(0, 1, 2, 3, 4, 5, 6)
K_{2,4}: n=6 connected=True medico=[0, 1] median=False K24free=False convexK23=None convexQ3minus=None
```

I did not re-run the dossier's own nauty search to n ≤ 15, because `geng` is not installed on nibbles.

## 7. `paper.pdf` (task 6)

| Item | Value |
|---|---|
| Path | `research/kmedian-p52-convex/paper.pdf` (source `research/kmedian-p52-convex/paper.tex`) |
| Pages | **10** (`pdfinfo`; US letter; PDF 1.5; Title "Convex K23 or convex Q3- in non-median K24-free k-median graphs"; Author "Derek Blair") |
| Size | **112,646 bytes** |
| SHA-256 | **`a8315b8d87eabee547ba93a1dee17fda67a3692b6b79c56cc1f291c0aa30853e`** |
| `paper.tex` | 649 lines, 37,795 bytes, SHA-256 `fff024e83a06538df299aa78372e2e6cfe34ecc04f1af0d9d5f44cc6ae54f776` |
| TeX route | `pdflatex`, `latexmk`, `xelatex`, `lualatex` and TinyTeX are **not installed**: none is on PATH and a filesystem search found none. I used the existing **Tectonic 0.17.0** (XeTeX engine) at `/usr/lib/chatgpt/resources/tectonic/tectonic`, which ships with an installed app; nothing was installed. It ran offline against its existing package cache: `tectonic --only-cached --keep-logs paper.tex`, in a scratch directory, with the PDF then copied into the dossier so no aux or log files land there. Exit 0. |
| Log | 0 overfull or underfull boxes, 0 missing characters, 0 undefined references |
| Render checks | `pdfinfo` gives 10 pages; `pdftotext` extracts 6,148 words; Ghostscript renders all pages to PNG (exit 0); `gs -sDEVICE=nullpage` exits 0; all pages inspected visually |

**Contents of the paper:**
* Title, author "Derek Blair", and an abstract stating the exact scope.
* Problem 5.2 verbatim, Theorem 1.2 (the general statement) and Corollary 1.3 (Problem 5.2 for every k ≥ 1).
* Scope remarks, including why the K_{2,4}-free hypothesis is needed and that both alternatives occur.
* A proof outline in §§2–6. It follows PROOF.md and the Lean case structure and cites Lean names: medico facts,
  Lemma A, L1 (types A and B, impossible patterns), L2 (`mixed` and `inward`), Lemma M (descent, existence,
  uniqueness), and the assembly of the main theorem.
* A Lean section with:
  * the module table and definition-fidelity notes;
  * the exact finite statement and definitions;
  * this run's build commands, exit codes and warnings;
  * the `#print axioms` output, the axiom audit and the `leanchecker` results.
* Consistency checks, status and review, and an AI/tool disclosure faithful to the README (Grok Bot / Cursor agent for
  proof and formalisation; this preprint and verification by Claude Opus 5.5).
* 8 references: YXHX, Hellmuth–Thekkumpadan Puthiyaveedu, Chepoi 2000, Mulder 1980, Bandelt–Chepoi 2008,
  McKay–Piperno 2014, Lean 4, Mathlib.

## 8. Files changed (task 8; all uncommitted, nothing staged)

**New (untracked) files in `research/kmedian-p52-convex/`:**
* `paper.tex`
* `paper.pdf`
* `VERIFY-322.md` (this file)

**Repository state:**
* No tracked file was modified: `git diff --stat HEAD` is empty and `SHA256SUMS` is still 8/8 OK.
* `BRIEF.md` and `launch-claude-lane.sh` at the worktree root are untracked files I did not create (the orchestrator
  placed them). I left them untouched.

**Side effects outside tracked files:**
* `lean/.lake` (gitignored, 7.3 GB) is the worktree-local Lake workspace holding the `56a0058` oleans. It is safe to
  delete after harvest.
* `~/.cache/mathlib`, the shared Mathlib download cache, gained 7,457 `.ltar` files; it now holds 35,740 files.
* Scratch outputs are in
  `/tmp/claude-1000/-home-derekblair-projects-math-math-proofs-worktrees-math-verify-322/7862aaa6-a7bc-4ce0-bf6e-1eb82abcbfd4/scratchpad/`:
  * `out-pin/` holds the fresh oleans;
  * `logs-pin/` holds the per-module build logs and `time -v` output;
  * `audit/` holds the audit and `leanchecker` logs;
  * `cache-get.log`, `indep_check*.log` and `texbuild/` hold the remaining logs and the TeX build.
* Disk: 222 GB free on `/` after the run, against a 100 GB floor.

**Actions not taken:** no installs, no branch switch, no commit, push, PR action or comment.

---

## Appendix A: axiom/environment audit file (`audit/AxiomAudit.lean`, not part of the dossier)

Compiled from `lean/` with `lake env bash -c "LEAN_PATH=\$LEAN_PATH:$OUT lean AxiomAudit.lean"`; exit 0. Output is in §1 and §4.2.

```lean
import P52.Main
import P52.Fin
import P52.Distinct

open Lean Elab Command

/-! Independent audit for PR #322 (verify lane math-verify-322). Not part of the dossier. -/

-- Exact elaborated statements of the two headline theorems
#check @P52.problem_5_2
#check @P52.Fin.problem_5_2_fin

-- Definitions the statements depend on
#print P52.I
#print P52.Medico
#print P52.IsMedian
#print P52.Convex
#print P52.K24free
#print P52.IsQ
#print P52.IsK23
#print P52.Fin.IF
#print P52.Fin.MedicoF
#print P52.Fin.IsMedianF
#print P52.Fin.ConvexF

-- Axioms of every headline theorem and of the key lemmas
#print axioms P52.problem_5_2
#print axioms P52.Fin.problem_5_2_fin
#print axioms P52.main
#print axioms P52.L1
#print axioms P52.convK23
#print axioms P52.isMedian
#print axioms P52.QC_all
#print axioms P52.prop33
#print axioms P52.medEx
#print axioms P52.medUn
#print axioms P52.Fin.card_one_iff
#print axioms P52.IsQ.distinct
#print axioms P52.IsQ.nodup
#print axioms P52.IsQ.card
#print axioms P52.IsK23.distinct
#print axioms P52.IsK23.nodup
#print axioms P52.IsK23.card

/-- Scan every constant whose defining module is one of the eight dossier modules. -/
elab "#audit_p52" : command => do
  let env ← getEnv
  let mods : List Name := [`P52.Base, `P52.Conv, `P52.L1, `P52.L2, `P52.LM, `P52.Main,
    `P52.Fin, `P52.Distinct]
  let idxs := mods.filterMap env.getModuleIdx?
  let names : Array Name := env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i => if idxs.contains i then acc.push n else acc
    | none => acc
  let mut axDecls : Array Name := #[]
  let mut nonSafe : Array Name := #[]
  let mut sorryUsers : Array Name := #[]
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let mut used : NameSet := {}
  for n in names do
    match env.find? n with
    | some (.axiomInfo _) => axDecls := axDecls.push n
    | some (.defnInfo d) =>
        nDef := nDef + 1
        if d.safety != .safe then nonSafe := nonSafe.push n
    | some (.thmInfo _) => nThm := nThm + 1
    | some (.opaqueInfo d) => if d.isUnsafe then nonSafe := nonSafe.push n
    | _ => pure ()
    for a in (← collectAxioms n) do
      used := used.insert a
      if a == ``sorryAx then sorryUsers := sorryUsers.push n
  logInfo m!"modules found: {idxs.length}/8\nconstants in dossier modules: {names.size} (theorems {nThm}, definitions {nDef})\naxiom declarations: {axDecls}\nunsafe/partial definitions: {nonSafe}\nconstants depending on sorryAx: {sorryUsers}\nunion of axioms used by all dossier constants: {used.toList}"

#audit_p52
```

## Appendix B: independent consistency checker (`indep_check.py`, not part of the dossier)

Run with `python3 -I indep_check.py 9` (the n ≤ 9 table in §6; 115.2 s) and `python3 -I indep_check.py 1` (example lines only, including K_{2,4}). Standard library only.

```python
#!/usr/bin/env python3
"""Independent sanity check for PR #322 (verify lane math-verify-322).

Not part of the dossier and not a proof: the Lean development is the certificate.
Purpose: (1) non-vacuity -- exhibit graphs satisfying all hypotheses of Problem 5.2
(connected, >=1 medico vertex, non-median, K_{2,4}-free) and show each disjunct of the
conclusion occurs; (2) an exhaustive re-check of the statement on all connected bipartite
graphs with n <= NMAX vertices, written independently of the dossier's C checker.
Medico graphs are bipartite, so restricting to bipartite graphs loses nothing, and in a
bipartite graph every K_{2,3}/K_{2,4} subgraph is induced.
"""
import sys
from itertools import combinations
from collections import deque

def dist_matrix(n, adj):
    D = [[-1] * n for _ in range(n)]
    for s in range(n):
        D[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            m = adj[u]
            while m:
                v = (m & -m).bit_length() - 1
                m &= m - 1
                if D[s][v] < 0:
                    D[s][v] = D[s][u] + 1
                    q.append(v)
    return D

def intervals(n, D):
    return [[sum(1 << w for w in range(n) if D[a][w] + D[w][b] == D[a][b]) for b in range(n)]
            for a in range(n)]

def is_medico(n, I, mu):
    return all(bin(I[mu][u] & I[mu][v] & I[u][v]).count("1") == 1
               for u in range(n) for v in range(n))

def is_median(n, I):
    return all(bin(I[u][v] & I[v][w] & I[u][w]).count("1") == 1
               for u in range(n) for v in range(n) for w in range(n))

def convex(I, S):
    mask = sum(1 << s for s in S)
    return all((I[p][q] | mask) == mask for p in S for q in S)

def k24free(n, adj):
    return all(bin(adj[a] & adj[b]).count("1") < 4 for a, b in combinations(range(n), 2))

def convex_k23(n, adj, I):
    for a, b in combinations(range(n), 2):
        common = [c for c in range(n) if (adj[a] & adj[b]) >> c & 1]
        for cs in combinations(common, 3):
            if convex(I, (a, b) + cs):
                return (a, b) + cs
    return None

def convex_q3minus(n, adj, I):
    nb = lambda v: [w for w in range(n) if adj[v] >> w & 1]
    A = lambda u, v: bool(adj[u] >> v & 1)
    for t in range(n):
        for x1, x2, x3 in combinations(nb(t), 3):
            for y12 in nb(x1):
                if y12 == t or not A(y12, x2) or A(y12, x3):
                    continue
                for y13 in nb(x1):
                    if y13 == t or not A(y13, x3) or A(y13, x2):
                        continue
                    for y23 in nb(x2):
                        if y23 == t or not A(y23, x3) or A(y23, x1):
                            continue
                        S = (t, x1, x2, x3, y12, y13, y23)
                        assert len(set(S)) == 7
                        if convex(I, S):
                            return S
    return None

def analyse(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    D = dist_matrix(n, adj)
    if any(D[0][v] < 0 for v in range(n)):
        return None  # disconnected
    I = intervals(n, D)
    medico = [mu for mu in range(n) if is_medico(n, I, mu)]
    return dict(adj=adj, I=I, medico=medico, median=is_median(n, I), k24free=k24free(n, adj))

def report_example(name, n, edges):
    r = analyse(n, edges)
    k23 = convex_k23(n, r["adj"], r["I"])
    q3 = convex_q3minus(n, r["adj"], r["I"])
    print(f"{name}: n={n} connected=True medico={r['medico']} median={r['median']} "
          f"K24free={r['k24free']} convexK23={k23} convexQ3minus={q3}")

def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    # K_{2,3}: parts {0,1} and {2,3,4}
    report_example("K_{2,3}", 5, [(a, c) for a in (0, 1) for c in (2, 3, 4)])
    # Q_3^- = Q_3 - {111}; vertices 0..6 encode 000,100,010,001,110,101,011
    q = [0b000, 0b100, 0b010, 0b001, 0b110, 0b101, 0b011]
    report_example("Q_3^-", 7, [(i, j) for i, j in combinations(range(7), 2)
                                if bin(q[i] ^ q[j]).count("1") == 1])
    # K_{2,4}: shows the K_{2,4}-free hypothesis cannot simply be dropped
    report_example("K_{2,4}", 6, [(a, c) for a in (0, 1) for c in (2, 3, 4, 5)])
    # Exhaustive: every connected bipartite graph on n vertices is isomorphic to one with
    # parts {0..a-1}, {a..n-1}; enumerate all edge sets between those parts (with repeats).
    print("n | labelled bipartite graphs scanned | connected | hyp (medico, non-median, K24-free)"
          " | via K23 | via Q3- only | counterexamples")
    total_cex = 0
    for n in range(2, nmax + 1):
        scanned = conn = hyp = viaK = viaQ = cex = 0
        for a in range(1, n // 2 + 1):
            pairs = [(u, v) for u in range(a) for v in range(a, n)]
            for m in range(1 << len(pairs)):
                scanned += 1
                edges = [pairs[i] for i in range(len(pairs)) if m >> i & 1]
                r = analyse(n, edges)
                if r is None:
                    continue
                conn += 1
                if not r["medico"] or r["median"] or not r["k24free"]:
                    continue
                hyp += 1
                if convex_k23(n, r["adj"], r["I"]):
                    viaK += 1
                elif convex_q3minus(n, r["adj"], r["I"]):
                    viaQ += 1
                else:
                    cex += 1
                    print("COUNTEREXAMPLE", n, edges)
        total_cex += cex
        print(f"{n} | {scanned} | {conn} | {hyp} | {viaK} | {viaQ} | {cex}")
    print("TOTAL_COUNTEREXAMPLES", total_cex)

if __name__ == "__main__":
    main()
```
