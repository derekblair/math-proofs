# VERIFY-315: verification of math-proofs PR #315 (every finite regular k-median graph is a hypercube)

* **Lane:** `math-verify-315`, 2026-12-09, on nibbles. Verifier: Claude Code, model Claude Opus 5.5.
* **Worktree:** `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-315`, detached at the PR head
  `9c08b5e9c63081574c28ab8451468288dfdf2a2c` (base `master`). No branch switch, commit, push, PR action or comment.
* **Dossier:** `research/kmedian-regular-hypercube/` (`README.md`, `PROOF.md`, `KMed.lean`, `AXIOMS.txt`, `SHA256SUMS`).

## Verdict: **PASS** (merge bar: Lean proof verified + paper PDF made)

| Task | Result |
|---|---|
| 1. Scope | The full theorem is claimed and proved; it is not a partial or checkpoint result. Lean proves the single-medico-vertex theorem. The k-median corollary (answer to Problem 5.1) follows from it in one informal line, and that line is not formalised (see §1). |
| 2. Fresh build | **PASS.** The dossier has one Lean file, `KMed.lean`. Built from a clean state on the pinned toolchain v4.35.0, with Mathlib `56a0058` taken from the local cache and not rebuilt. Exit 0, 0 errors, 0 warnings. |
| 3. `sorry`/`admit`/`native_decide`/`axiom` | **PASS: 0 hits** by grep, 0 build warnings, and 0 axiom/opaque/unsafe/partial declarations in the module. |
| 4. `#print axioms` | **PASS.** `KMed.main` and all 269 module constants use only `propext`, `Classical.choice`, `Quot.sound`. `leanchecker`, `leanchecker-paranoid` and the independent checker `nanoda` (9136 declarations) all accept it. |
| 5. Statement fidelity | **PASS.** The Lean statement matches the README/PROOF theorem exactly. The hypotheses are non-vacuous and the conclusion is not trivial. No weakening and no hidden hypothesis. |
| 6. `paper.pdf` | **PASS.** 11 pages, 112,323 bytes, SHA-256 `e7053ad82b281bcf742a41a90e43f2f17a0cb83f0b134a57559ad1b87adf52f7`. It renders, with all fonts embedded. |
| 7. This file | `research/kmedian-regular-hypercube/VERIFY-315.md` |
| 8. Changes | Three new untracked files in the dossier, uncommitted. No tracked file changed (§8). |

## 1. Scope: what is claimed and what is proved (task 1)

**Informal theorem** (`README.md` "Theorem", `PROOF.md`): let G be a finite connected r-regular graph with a vertex
μ such that |I(μ,u) ∩ I(μ,v) ∩ I(u,v)| = 1 for all distinct u, v ≠ μ. Then G ≅ Q_r.

**Consequence claimed:** for every k ≥ 1, every finite r-regular k-median graph is isomorphic to Q_r. This is an
affirmative answer to Problem 5.1 of Yan–Xie–Huang–Xu, arXiv:2612.06800 ("Is every finite r-regular k-median graph
isomorphic to Q_r?").

**What the Lean file proves:** exactly the informal theorem, as `KMed.main : Hyp G μ r → Nonempty (G ≃g cube (Fin r))`
(§5). It is a complete proof of that statement, with no `sorry` and no partial or checkpoint scope.

**What is not formalised:** the step from the theorem to k-median graphs. It is one line: a k-median graph with k ≥ 1
is connected and has a medico vertex, and a medico vertex satisfies `Medico`. `README.md` states this step in prose,
and `paper.tex` labels it as not formalised. The step is correct (see source check below).

**Not claimed:** infinite graphs, and priority. The README says priority is "not an absolute priority claim", and that
Bandelt–van de Vel–Verheul 1993 has not been read in full.

**Source check.** I read the arXiv:2612.06800v1 HTML full text on 2026-12-09.

* Problem 5.1 is "Is every finite r-regular k-median graph isomorphic to Q_r?", verbatim as the README quotes it.
* Theorem 1.3 reads: "For every integer 1 ≤ k ≤ |V(G)|, if G is a finite, r-regular, K_{2,3}-free k-median graph,
  then G ≅ Q_r." The README's description is accurate.
* The paper defines a medico vertex by |I(μ,u,v)| = 1 for all u, v ∈ V(G), and k-median graphs "for some positive
  integer k" (1 ≤ k ≤ |V(G)|).
* It also states that "every k-median graph is connected".
* So the README's "yes, for every k ≥ 1" is the full question. It is not a restricted case.

## 2. Fresh build (task 2)

### Environment

| Item | Value |
|---|---|
| Toolchain pin | `lean/lean-toolchain` = `leanprover/lean4:v4.35.0` |
| Lean | `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` |
| Lake | `Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)` |
| Mathlib pin | `56a005855ea17e0b0958f73ec801ae140b0a1679`, in both `lean/lakefile.lean` and `lean/lake-manifest.json` |
| Disk | 214 GB free at start and 207 GB at end; the 100 GB floor was never approached |

### Clean state

* The worktree had no `lean/.lake` before this lane ran.
* `find <worktree> <scratch>/olean \( -name KMed.olean -o -name KMed.ilean -o -name KMed.c \) -print -delete` found
  nothing (exit 0), so there were no stale artefacts for the dossier module.
* `KMed.lean` is not a target in `lean/lakefile.lean`. The README says so, and it is still true. The module is
  therefore compiled directly with `lake env lean`, which is the README's replay command.

### Commands and exit codes (run sequentially)

| # | Command (from `lean/`) | Exit | Notes |
|---|---|---|---|
| 1 | `lake exe cache get` | **0** | Cloned the pinned dependencies, then: `Decompressing 9030 already-cached file(s)`, `No files to download`, `Completed successfully`. Wall time 57 s. **Mathlib was not rebuilt.** |
| 2 | `lake env lean ../research/kmedian-regular-hypercube/KMed.lean` | **0** | The only output is the file's own last line: `'KMed.main' depends on axioms: [propext, Classical.choice, Quot.sound]`. **0 errors, 0 warnings.** Wall time 29.9 s (cold cache). |
| 3 | `lake env lean -R ../research/kmedian-regular-hypercube -o <scratch>/olean/KMed.olean -i <scratch>/olean/KMed.ilean ../research/kmedian-regular-hypercube/KMed.lean` | **0** | Same single output line, 0 warnings, wall time 7.8 s. It writes `KMed.olean` (3,867,488 bytes) to scratch, outside the dossier, for the audits below. |

`sha256sum KMed.lean` gives `d73281a9d373ae235996516e850f225bb810e5e419f7dfff451271fabc815f34`, which equals the entry in
`SHA256SUMS`.

## 3. `sorry` / `admit` / `native_decide` / `axiom` (task 3): **0 hits**

```
$ grep -n -E '\b(sorry|admit|native_decide|axiom)\b' KMed.lean
(no output; exit 1 = no match)
$ grep -n -E '\b(sorryAx|unsafe|implemented_by|extern|opaque|partial|csimp|ofReduceBool|trustCompiler|skipKernelTC|decide|macro|elab|syntax|run_cmd|run_tac|#eval|instance|attribute|local notation|notation|Lean\.|Classical\.choice|import)\b|set_option' KMed.lean
1:import Mathlib
13:set_option linter.unusedSectionVars false
```

* Neither build in §2 produced a warning, so there is no `declaration uses 'sorry'`.
* The module sweep in §4 finds 0 `axiom` declarations, 0 `opaque` declarations, 0 `unsafe` and 0 `partial`
  definitions.
* The only `set_option` is a linter switch. It does not affect checking.
* The file has no `decide` at all, so there is no `decide` on large data.

## 4. Axioms (task 4)

**The file's own `#print axioms`** (last line of `KMed.lean`; identical in builds 2 and 3, and identical to `AXIOMS.txt`):

```
'KMed.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Audit file.** `AxiomAudit.lean` (Appendix A) imports the freshly built `KMed` olean. It was run as
`cd lean && lake env bash -c 'LEAN_PATH=<scratch>/olean:$LEAN_PATH lean <scratch>/audit/AxiomAudit.lean'` and exited
**0**.

* `#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for each of these 25 declarations:
  `KMed.main`, `KMed.cubeCongr`, and `KMed.Hyp.` followed by `layer_adj`, `card_D_add_U`, `dist_parity`, `P`,
  `U_inter_unique`, `E`, `star`, `lemmaZ`, `good_one`, `key`, `pairlab`, `Qlemma`, `dlow`, `dexact`, `labz`, `adjup`,
  `injup`, `realup`, `good_succ`, `good_all`, `lab_inj`, `lab_surj`, `adj_iff`.
* It also sweeps every constant whose home module is `KMed`, including auxiliary ones, through `Lean.collectAxioms`:

```
KMed module constants: 269 (theorems 247, defs 16, axioms 0, opaques 0, inductives 2, other 4; unsafe 0, partial 0)
union of axioms over all KMed constants: [Quot.sound, Classical.choice, propext]
constants with a non-standard axiom: 0 []
```

  The first run of the audit file failed: my sweep's counters were inferred as `MessageData`, an error in the audit
  script itself. After adding type annotations the file ran with exit 0. `KMed` was not affected.

**Kernel replay of the module** (from `lean/`, with `LEAN_PATH=<scratch>/olean:$LEAN_PATH`):

| Command | Exit | Output |
|---|---|---|
| `leanchecker KMed` | **0** | (silent: success) |
| `leanchecker-paranoid KMed` | **0** | (silent: success) |
| `leanchecker KMedDoesNotExist` (negative control) | 1 | `Could not find any oleans for: KMedDoesNotExist` |
| `lean4lean KMed` | 1 | `failed to read file '.../KMed.olean', incompatible header`. **Not usable here:** the bundled `lean4lean` binary was built from `4.35.0-nightly-2026-09-06`, so it rejects v4.35.0 release oleans. This is a checker/toolchain mismatch, not a proof problem, and it is not part of the merge bar. |

**Independent external checker (`nanoda` 0.4.19).** This re-checks the entire dependency closure from scratch,
Mathlib and core included.

* `lake env bash -c 'LEAN_PATH=<scratch>/olean:$LEAN_PATH leanexport KMed -- KMed.main' > KMed.main.ndjson` exited
  **0**. It wrote 40,832,952 bytes in 779,985 lines, SHA-256
  `c788f23a70b9c3dbbd4fd2b407d85d9614d67f9b7366d884f5e66caafb3c924b`, containing exactly 3 axiom records.
* `nanoda_bin nanoda.json` exited **0**. The config has `permitted_axioms: [propext, Classical.choice, Quot.sound]`,
  `unpermitted_axiom_hard_error: true` and both kernel extensions on.
* The first nanoda attempt exited 101 because I wrote the config's `pp_options` with JSON `null`s, which nanoda
  rejects (it wants booleans). After that fix it ran cleanly, with this output:

```
theorem KMed.main.{u_1} :
  forall {V : Type u_1} [inst : Fintype V] [inst : DecidableEq V] {G : SimpleGraph V}
    [inst : DecidableRel (SimpleGraph.Adj G)] {μ : V} {r : Nat},
  KMed.Hyp G μ r → Nonempty (SimpleGraph.Iso G (KMed.cube (Fin r))) :=
  _
...
axiom propext {a b : Prop} : Iff a b → Eq a b
axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)
axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α
Checked 9136 declarations with no errors
```

The instance binder names are abbreviated here; nanoda prints hygienic names such as `inst._@.KMed.868829758._hygCtx._hyg.3`.

## 5. Statement fidelity (task 5)

**Elaborated statement** (`#check @KMed.main`):

```
@KMed.main : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {G : SimpleGraph V}
  [inst_2 : DecidableRel G.Adj] {μ : V} {r : ℕ}, KMed.Hyp G μ r → Nonempty (G ≃g KMed.cube (Fin r))
```

**Definitions** (`#print`):

```
structure KMed.Hyp ... (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V) (r : ℕ) : Prop
  conn : G.Connected      med : KMed.Medico G μ      reg : G.IsRegularOfDegree r
def KMed.Medico ... G μ := ∀ (u v : V), u ≠ μ → v ≠ μ → u ≠ v → (KMed.I G μ u ∩ KMed.I G μ v ∩ KMed.I G u v).card = 1
def KMed.I ... G a b := {w | G.dist a w + G.dist w b = G.dist a b}
def KMed.cube (α) [DecidableEq α] : SimpleGraph (Finset α) := { Adj := fun s t => (symmDiff s t).card = 1, .. }
SimpleGraph.IsRegularOfDegree G d := ∀ (v : V), G.degree v = d
SimpleGraph.Connected G : Preconnected ∧ Nonempty V
```

| Informal (README/PROOF, source paper) | Lean | Verdict |
|---|---|---|
| G finite | `[Fintype V]` | Faithful |
| G connected | `G.Connected` (Mathlib's version also requires `Nonempty V`, which is harmless because μ : V) | Faithful. k-median graphs are connected (source paper §2). |
| G r-regular | `G.IsRegularOfDegree r`: every degree is r | Faithful |
| Interval I(a,b) | `KMed.I`, using `SimpleGraph.dist` (the graph distance; it is 0 across components, but G is connected) | Faithful |
| μ medico: \|I(μ,u,v)\| = 1 for all distinct u, v ≠ μ | `KMed.Medico` | **Identical** to the README theorem. It is formally weaker than the source/HTP definition (all u, v), so the Lean theorem is at least as strong. The omitted cases hold automatically in connected graphs: I(μ,u,u) = {u}, I(μ,μ,v) = {μ}. |
| Conclusion G ≅ Q_r | `Nonempty (G ≃g cube (Fin r))`: a graph isomorphism onto the graph on `Finset (Fin r)` with s ~ t iff \|s Δ t\| = 1 | Faithful. This is Q_r, including r = 0 (one vertex). The conclusion is not trivial. |
| No K_{2,3}-freeness or other extra hypothesis | `Hyp` has exactly three fields | Confirmed. The typeclass arguments (`DecidableEq`, `DecidableRel`) are bookkeeping, and the theorem holds for every instance. |

**Vacuity and triviality checks** (independent Python, §6):

* **The hypotheses are satisfiable.** `Hyp(Q_r, μ = ∅, r)` holds for r = 0..6, using the literal Lean definitions.
  This is also known mathematically: Q_r is median, so every vertex is medico.
* **`Medico` is the intended notion.** On every connected labelled graph with n ≤ 6, at every vertex, Lean's restricted
  `Medico` agrees with the full HTP/source definition. For n = 6 that is 26,704 graphs and 160,224 graph–vertex pairs.
* **`Medico` discriminates.** K_{3,3}, Petersen, C_6, K_4 and the prism have no medico vertex. K_{2,3} has exactly
  its two degree-3 vertices, and Q_3^- has 4. This matches the source paper's Fig. 1, where K_{2,3} is a "2-median"
  graph and Q_3^- a "4-median" graph.

**Conclusion:** no weakening, no vacuity, and no hypothesis that makes the statement trivial. The only part of the
README's headline claim outside Lean is the one-line k-median corollary in §1.

**Non-blocking notes** (no change needed for the merge bar):

* The README's "Lean check peaking at about 750 MiB" was measured on another box. Here GNU `time` reports a maximum
  RSS of 6.9 GB for build 2. That figure includes resident pages of the memory-mapped Mathlib oleans, so the two
  numbers are different metrics. This is informational only.
* `KMed.lean` is still not wired into `lean/lakefile.lean`, as the README says. The replay path is `lake env lean` on
  the file.
* Outside this PR's dossier: `lean/README.md` still names toolchain v4.34.1 and Mathlib `d13f23b`, while the pins are
  v4.35.0 and `56a0058`. This is pre-existing and not part of PR #315.

## 6. Independent consistency checks (not part of the proof)

`python3 -I <scratch>/checks/medico_checks.py` is pure Python with no third-party modules. It exited **0** with
`overall: PASS` after 15.5 s.

1. **Definition agreement.** `Medico` (Lean form) and the HTP medico condition agree at every vertex of every connected
   labelled graph with n = 1..6.
2. **Non-vacuity.** For Q_0..Q_6, the graph is connected and r-regular, `Medico(∅)` holds, and the proof's label map φ
   is an isomorphism onto Q_r.
3. **Controls.** As listed in §5.
4. **Exhaustive search.** I enumerated every connected r-regular graph with n ≤ 9 (all r) and every cubic graph with
   n = 10, as labelled graphs with N(0) = {1..r}. That covers every isomorphism class.
   * The counts match the known labelled totals divided by C(n−1, r): 553 = 19,355/35; 14,634 = 1,024,380/70;
     133,105 = 11,180,820/84.
   * The only graphs with a medico vertex are labelled copies of Q_0, Q_1, Q_2 and Q_3 (24 copies of Q_3).
   * Each of those copies is Q_r via the label map.

The dossier's larger searches (nauty `geng`, cubic bipartite graphs with n ≤ 24 and 4-regular graphs with n ≤ 20, and
a SAT model) were **not** re-run.

## 7. `paper.pdf` (task 6)

| Item | Value |
|---|---|
| Path | `research/kmedian-regular-hypercube/paper.pdf`, built from `research/kmedian-regular-hypercube/paper.tex` |
| Pages | **11** (`pdfinfo`; US letter; PDF 1.5; Title "Every finite regular k-median graph is a hypercube"; Author "Derek Blair") |
| Size | **112,323 bytes** |
| SHA-256 | **`e7053ad82b281bcf742a41a90e43f2f17a0cb83f0b134a57559ad1b87adf52f7`** |
| `paper.tex` | 662 lines, ASCII only, SHA-256 `90df49fa27f07a0127b3bfc83a8aaa4a6eafbcfee57116157715ffd06a901562` |
| TeX route | `pdflatex`, `latexmk`, `xelatex`, `lualatex`, `tectonic`, `pandoc` and TinyTeX are **not on PATH**. I used the existing **Tectonic 0.17.0** (XeTeX engine) at `/usr/lib/chatgpt/resources/tectonic/tectonic`, which ships with an installed app; nothing was installed. It ran offline against its existing cache: `tectonic --only-cached --keep-logs paper.tex`, in a scratch directory. The PDF was then copied into the dossier (`cmp`: identical), so no aux or log files land there. **Exit 0.** |
| TeX log | **0** overfull/underfull boxes, **0** missing characters, **0** undefined references. Earlier drafts had two overfull lines (a SHA string and a model name), fixed before the final build. |
| Render checks | `pdffonts`: all 19 fonts embedded. `pdftotext`: 5,464 words. `pdftoppm`: all 11 pages rendered to PNG (exit 0). `gs -sDEVICE=nullpage`: exit 0. Pages 1, 3, 5, 6, 7, 8, 9 and 10 inspected visually. |

**Contents**

* Title, author "Derek Blair", and the date line "Draft preprint, 9 December 2026".
* An abstract that states the exact scope: finite graphs, one medico vertex, the k ≥ 1 corollary, Lean verification,
  and no human review yet.
* §1: definitions, Problem 5.1 quoted from the source, Theorem 1.3 (the Lean statement), Corollary 1.4 marked as not
  formalised, and remarks on scope.
* §§2–3: a full proof that follows `PROOF.md` S0–S6, with the Lean declaration names after each step.
* §4: the Lean statement and definitions verbatim, fidelity notes, a paper↔Lean correspondence table, and the
  verification record (build, axiom and kernel results from §§2–4 above) with reproduction commands.
* §5: computational checks, separating those the dossier reports from those this lane re-ran.
* §6: prior work and priority, with the README's caveats ("not an absolute priority claim"; BvdVV 1993 not read in
  full).
* §7: an AI and tool disclosure mirroring the README's Leiden section, adding that this lane wrote the preprint.
  Human review is listed as pending.
* References: bibliographic data cross-checked against the arXiv:2612.06800v1 bibliography, the arXiv API (five arXiv
  IDs) and Crossref (Laborde–Rao Hebbare 1982, Mulder 1982, Alvarez 1965). Hedman–Pong was left out, because the
  dossier knows it only as cited by the source paper.

## 8. Files changed (task 8; all uncommitted, nothing staged)

New, untracked:

* `research/kmedian-regular-hypercube/paper.tex`
* `research/kmedian-regular-hypercube/paper.pdf`
* `research/kmedian-regular-hypercube/VERIFY-315.md` (this file)

Not to be committed:

* `lean/.lake/` (7.3 GB). This is the build output of `lake exe cache get`, and it is **git-ignored** (`/lean/.lake` in
  `.gitignore`).

`git diff --name-only HEAD` is empty: no tracked file was modified.

Evidence kept outside the worktree, in the session scratchpad `/tmp/claude-1000/s/192064160415/scratchpad/` (may be
cleared later):

* `logs/01-cache-get.log` … `logs/09-pdf-checks.log`
* `audit/AxiomAudit.lean`
* `olean/KMed.olean`
* `export/KMed.main.ndjson` and `export/nanoda.json`
* `checks/medico_checks.py`
* `src-arxiv/` (fetched source-paper HTML)
* `texbuild/` (TeX build and log)

## Appendix A: `AxiomAudit.lean` (scratch file, not part of the dossier)

```lean
import KMed
open Lean Elab Command

#check @KMed.main
#print KMed.Hyp
#print KMed.Medico
#print KMed.I
#print KMed.cube
#print SimpleGraph.IsRegularOfDegree
#print SimpleGraph.Connected

#print axioms KMed.main
#print axioms KMed.cubeCongr
-- … and `#print axioms KMed.Hyp.X` for X in: layer_adj card_D_add_U dist_parity P U_inter_unique E star lemmaZ
--   good_one key pairlab Qlemma dlow dexact labz adjup injup realup good_succ good_all lab_inj lab_surj adj_iff

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `KMed | throwError "module KMed not loaded"
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then names := names.push n
  -- for each name: classify the ConstantInfo (thm/defn/axiom/opaque/induct/other), flag isUnsafe and
  -- partial safety, run `collectAxioms`, accumulate the union, and record any constant using an axiom outside
  -- [propext, Classical.choice, Quot.sound]; then logInfo the three summary lines quoted in §4.
```
