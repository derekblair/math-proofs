# C₈-free strong cliques: ω′₂ ≤ 7(Δ − 3) extended from Δ ≥ 14 down to Δ ≥ 13 (k = 4, Lean, unconditional)

**Status:** `[PROVED IN LEAN, UNCONDITIONAL]`. **Provenance: built partly by Hydrogen, finished natively; Neon peer review done 2026-12-03, ACCEPT-AFTER-FIXES (see below).**
- Lean 4 v4.33.1, Mathlib `0df444a3` (`lean/lean-toolchain`, `lean/MATHLIB-REVISION.txt`).
- Axioms are within {propext, Classical.choice, Quot.sound} (`lean/axioms.out`, verbatim). There is no `sorry`, no `admit`, no
  `native_decide`, no custom axiom and no SAT step.
- Size: 13 new modules in `lean/K4D13/` (2,522 lines) on top of 21 `KGen` and 38 `KGLow` modules of #226, used unchanged.

Stacked on #226 (and so on #220, #217, #214, #210, #208, #204 and #188). **Do not merge without review.**

## Provenance and review status (read this first)

- **Plan and critique:** `proof/PROOF_K4D13.md` and `proof/PLAN_K4D13.md` (Neon), a fresh adversarial critique
  `proof/CRITIQUE_K4D13.md` (Neon), and binding errata E1–E9 `proof/PLAN_K4D13_ERRATA.md` (coordinator).
- **Build, part 1 (Hydrogen):** an agy Hydrogen session drafted all 13 modules and compiled four of them
  (`HamConn7`, `P7Free_N7`, `N9_P7Free`, `Staircase_Realize_Low`) before its quota ran out at about 16:07 PST on 2026-11-30.
  Those four files are unchanged since.
- **Build, part 2 (native):** the coordinating session (not an agy model) finished the build by hand. It changed 7 files after
  Hydrogen stopped: `Arith_D13`, `T3_K47`, `Dense7_Core`, `Wall1_D13`, `Wall2_Case2_D13`, `Wall2_D13`,
  `StabilityUnique_D13`. `Main` and `Sanity_HairyK` are Hydrogen's drafts unchanged, so the headline statements were not
  touched natively. The native changes are proof repairs (casts, `omega` side bounds, instance-independent cardinality
  rewrites, a `G`-relative edge-count lemma). One internal lemma signature changed: the private-scope helper
  `case2a_refute_d13` in `Wall2_Case2_D13` gained a hypothesis `d + b ≤ 7`, discharged at its only call site. No public
  statement in the plan was changed. Details: `audit/BUILD_REPORT.md`.
- **Verification so far:** done natively by the same coordinating session (V1–V6 in `audit/VERIFY_NATIVE.md`). This is
  **not** an independent verification.
- **Neon peer review (2026-12-03, Gemini 4 Neon xhigh, fresh session):** `audit/NEON_REVIEW_237.md`, verdict
  ACCEPT-AFTER-FIXES: 0 blocking, 1 major, 4 minor; mathematics and statements SOUND / EXACT. The major item (the
  `Arith_D13.olean` build/replay hash difference) was already explained in V1; the review read the working directory, not this
  dossier. The follow-up is native and not independent: errata N1–N5 in `proof/CRITIQUE_K4D13.md`. The fixes are docs and
  `tools/replay.sh` only. No Lean source or olean changed.

## Exact statements (namespace `K4D13`)

Elaborated statements are in `audit/types.out` (verbatim `#check` output); the source is `lean/K4D13/Main.lean`.

- **Main theorem** `c8free_strongClique_le_d13`:

  ```lean
  theorem c8free_strongClique_le_d13
      {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {Δ : ℕ} (hΔ : 13 ≤ Δ)
      (hmax : G.maxDegree ≤ Δ)
      (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
      (C : Finset (Sym2 V))
      (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
      (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
        ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
        G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
      C.card ≤ 7 * (Δ - 3)
  ```

  That is, every C₈-free graph (no cycle of length exactly 8, chords allowed) with maximum degree at most Δ ≥ 13 has
  ω′₂ ≤ 7(Δ − 3). This is CvBKP Conjecture 7 at k = 4; #226 proved it for Δ ≥ 14 (`KGLow.c8free_strongClique_le_d14`).
  The statement is word-for-word the one fixed in `proof/PLAN_K4D13.md` §1.1.
- **Variants:** `c8free_strongClique_le_maxDegree_d13` (Δ = `G.maxDegree`) and `c8free_strongClique_le_fin_d13` (`Fin N`).
- **Sharpness and non-vacuity** (`Sanity_HairyK`): `hairyKDelta_attains_d13` (the hairy K₇ attains the bound for every
  Δ ≥ 13, by applying the main theorem); `boundary_k4_d13` (`KGLow.hairyKDelta 4 13` has 70 edges and maximum degree 13);
  `empty_graph_nonvacuity_d13`.
- **Stability** (`StabilityUnique_D13`, with an extra `[DecidableEq V]`):
  - `c8free_strongClique_stability_d14`: for Δ ≥ 14 and |C| ≥ 6Δ − 7 there is a 7-set U spanning a K₇ of G such that every
    edge of C meets U, every vertex outside U has at most one neighbour in U, and each u ∈ U has at most Δ − 6 C-edges leaving U.
    This lowers #226's k = 4 stability (Δ ≥ 15, |C| ≥ 6Δ − 6).
  - `c8free_strongClique_stability_d13_eq`: the same conclusion at Δ = 13 when |C| = 70.
- **Uniqueness** `c8free_strongClique_unique_d13`: for Δ ≥ 13, if |C| = 7(Δ − 3) then the graph formed by C (on its
  non-isolated vertices) is isomorphic (`≃g`) to `KGLow.hairyKDelta 4 Δ`. #226 had this for Δ ≥ 15 at k = 4.
- **Reusable small-graph lemmas:** `hamConn_seven_of_edges_ge_19` (every 7-vertex graph with ≥ 19 edges is
  Hamilton-connected), `p7free_n7_edges_le_15` (ex(7, P₇) ≤ 15), `c8free_n_le_9_edges_le_29` (a C₈-free graph on ≤ 9
  vertices has ≤ 29 edges).

## What is not covered

- **k = 4 with 7 ≤ Δ ≤ 12.** Still open. The tamper tests show only that **this proof** needs Δ ≥ 13, not that the bound fails
  below it. Δ = 12 and 11 are the next planned steps.
- All other k: unchanged from #226.

## The proof

`proof/PROOF_K4D13.md` is the paper proof, refined by `proof/PLAN_K4D13_ERRATA.md`. As in #226 it starts from the corrected
CCKP Lemma 4.3 with a Tutte–Berge barrier U, |U| + T ≤ 7, and covers all 36 cells (|U|, T):
- **T ≥ 4 (Wall 1A):** a sharpened per-component edge table h = (0, 3, 10, 21, 29, 39, 42, 56), superadditive over components.
  The new entry 29 (was 32 via Woodall in #226) comes from ex(9, C₈) ≤ 29, proved via ex(7, P₇) ≤ 15 on a vertex neighbourhood.
- **T = 3 (Wall 1B):** for |U| ≤ 3 a trivial count. For |U| = 4, either |E(H − U)| ≤ 18 (a K₄,₇ refutation handles equality),
  or there is a dense 7-vertex component with ≥ 19 edges. It is Hamilton-connected, so no outside vertex has two neighbours in it;
  then either it is a K₇ of G (giving the bound and the stability structure) or `Step5Bipartite_Sharp` gives |C| ≤ 6Δ − 12.
- **T ≤ 2, |U| ≤ 4:** strict deficit, |C| ≤ 4Δ + 10.
- **T ≤ 2, |U| ∈ {5, 6, 7} (Wall 2):** #226's NO-3T and staircase argument, using a copy of `KGLow.Staircase_Realize` with the
  threshold relaxed to 2k ≤ Δ (`K4D13/Staircase_Realize_Low.lean`, diff in `audit/PORT_DIFF_LOG.md`), and exact arithmetic
  at k = 4, Δ ≥ 13 (`Arith_D13`).

## How it was checked

See `audit/VERIFY_NATIVE.md` (native, by the coordinating session) and `audit/BUILD_REPORT.md`.
- **V1, rebuild parity:** a cold from-source rebuild of all 72 modules in a separate directory gave 71/72 byte-identical
  `.olean` files. The one difference, `K4D13/Arith_D13.olean`, embeds its absolute source path once. Recompiling it under a
  different directory of the same path length and substituting the path string gave a byte-identical file (same SHA-256 as the build).
  The path is there because `Arith_D13` raises one unused-variable linter warning (`hb1`, line 73), and the stored message
  includes the file name. It is the only K4D13 warning. This was re-checked on 2026-12-03 without Lean: substituting the path
  in the existing path-parity olean gives SHA-256 863ebdea…, and among the K4D13 build oleans only `Arith_D13` contains an absolute path.
- **V2, axioms:** `lean/axioms.out`, verbatim: 12 declarations, each `[propext, Classical.choice, Quot.sound]`.
- **V3, hygiene:** no `sorry`, `admit` or `native_decide` in `lean/K4D13/`. The only `open scoped Classical` is in the
  `ClassicalBridge` section of `Wall1_D13`, as allowed by erratum E2. `Main` and `StabilityUnique_D13` each have one local
  `let _ : DecidableEq V := Classical.decEq V` inside a proof. `decide` is used only on small numeric literals and Fin indices,
  and once on the superadditivity of the 8-entry table h over Fin 8 × Fin 8.
- **V4, statement fidelity:** the headline matches `PLAN_K4D13.md` §1.1 word-for-word (k = 4, Δ ≥ 13, bound 7(Δ − 3) = 70 at
  Δ = 13), and `lean/audit/AuditTypes.lean` restates it in plain Mathlib and closes it with the theorem.
- **V5, tamper tests:** 14 tampers, all rejected by the build. The threshold was lowered by one (13 → 12) in the headline,
  the `Fin` form, Wall 1 and Wall 2. The bound was lowered by one. The cycle length was changed from 8 to 9. The degree
  hypothesis was weakened to Δ + 1. The staircase was relaxed to 2k − 1. Stability was moved from 14 to 13 (the 14 → 13
  boundary). The T = 3 refutation was moved from 70 to 69, and the superadditivity range from 7 to 8. Three hypotheses
  were removed (C₈-freeness, the degree bound, and distance ≤ 2 → ≤ 3). Finally, a `sorry` placed in `HamConn7` showed up
  as `sorryAx` in the headline's axioms. Two caveats: the stability 14 → 13 tamper is rejected only structurally, because at
  Δ = 13 the hypothesis 6Δ − 7 = 71 ≤ |C| is impossible, so the changed statement is still true. As above, the 13 → 12
  rejections show only that this proof needs 13. Results: `audit/tamper_results*.json`.
- **V6, portable script:** `lean/replay_k4d13.py` was run end to end on a merged source tree (#226's `lean/KGen`,
  `lean/KGLow` plus this `lean/K4D13`); see `audit/VERIFY_NATIVE.md`.
- **Memory:** every Lean process stayed under 1000 MiB total VmRSS. The peak for a final module was 954.6 MiB (`P7Free_N7`).
  The highest during the build, including failed iterations, was 968.3 MiB (`N9_P7Free`, before a split).
  All figures are MiB from the kernel's VmHWM.

## Reproduce

```
mkdir S && cp -r <#226 dossier>/lean/KGen <#226 dossier>/lean/KGLow lean/K4D13 S/
python3 lean/replay_k4d13.py --lean <lean v4.33.1> --mathlib-path "<lake env printenv LEAN_PATH>" --src S --out <empty dir> \
  --audit lean/audit/AuditAxioms.lean lean/audit/AuditTypes.lean
```

Pin Mathlib to `lean/MATHLIB-REVISION.txt`. The 59 #226 files are byte-identical to #226's dossier (checked). `tools/` holds
the build's drivers. They are kept for transparency, but they hard-code the build machine's paths.

## Prior work

No new literature search was run for this PR; #220's search (see its `audit/PRIOR_WORK.md`) found no proof of CvBKP
Conjecture 7 for any k ≥ 3, and the same caveats apply (no Google Scholar, MathSciNet or zbMATH; paywalled versions not
read; very recent or unindexed work cannot be excluded).
