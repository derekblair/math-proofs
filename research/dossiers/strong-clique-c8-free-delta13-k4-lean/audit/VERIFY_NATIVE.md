# K4D13: native verification V1–V6 (coordinating session, 2026-11-30, ~16:58–17:45 PST)

**This verification is by the same coordinating session that finished the build natively, so it is not independent.**
A fresh Neon verify is pending the agy quota reset (~Dec 2, 11 PM PST); its result will be appended here and to the PR.

Every Lean start below waited for `sched/memacct.py` effective_free ≥ 0 and went through `run_low_lean_candidate_v3.sh 600`.

## V1. From-scratch rebuild and `.olean` parity
- **Cold replay** (`tools/replay.sh` into the fresh directory `/tmp/k4d13_nv`): all 72 modules (21 `KGen`, 38 `KGLow`, 13 `K4D13`)
  were copied from source and compiled with rc 0. 71/72 `.olean` SHA-256 values are identical to the build's
  (`OLEAN_HASHES_build.sha256` vs `OLEAN_HASHES_replay.sha256`).
- **The one difference is `K4D13/Arith_D13.olean`:** 863ebdea… (build, 22216 bytes) vs c967bd71… (replay, 22192 bytes).
  - This file embeds its absolute source path once. No other K4D13 `.olean` does.
  - Recompiling it in the build directory reproduces 863ebdea… (deterministic).
  - Compiling the same source under `/tmp/k4d13_pathparity_aaaaaaaaa/src`, which has the same length as the build's
    `/workspace/research/STRC6/k4d13/src`, then replacing that one path string, gave a file byte-identical to the build's
    (SHA-256 863ebdea…, 22216 bytes).
  - So the difference is only the embedded path.
- **Portable script** (`lean/replay_k4d13.py`, see V6): 71/72 identical again; `Arith_D13` differs for the same reason
  (`OLEAN_HASHES_dossier.sha256`).

## V2. Axioms (verbatim, `lean/axioms.out`)
```
'K4D13.c8free_strongClique_le_d13' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.c8free_strongClique_le_maxDegree_d13' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.c8free_strongClique_le_fin_d13' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.hairyKDelta_attains_d13' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.boundary_k4_d13' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.empty_graph_nonvacuity_d13' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.c8free_strongClique_stability_d14' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.c8free_strongClique_stability_d13_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.c8free_strongClique_unique_d13' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.hamConn_seven_of_edges_ge_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.c8free_n_le_9_edges_le_29' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D13.p7free_n7_edges_le_15' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The output was the same against the cold-replay oleans and against the portable script's oleans.

## V3. Hygiene
`rg -n "sorry|admit|native_decide|axiom "` over `lean/K4D13/` finds nothing.
- The only `open scoped Classical` is in `Wall1_D13`'s `section ClassicalBridge` (erratum E2).
- `Main` and `StabilityUnique_D13` each contain one local `let _ : DecidableEq V := Classical.decEq V` inside a proof.
- `decide` closes only small numeric facts and Fin index facts, plus one finite check: superadditivity of the 8-entry table
  h over Fin 8 × Fin 8.

## V4. Statement fidelity
- `lean/K4D13/Main.lean` states `c8free_strongClique_le_d13` with exactly the binders and conclusion of
  `PLAN_K4D13.md` §1.1 lines 29–39: k = 4 (C₈ = cycle of length 8), `13 ≤ Δ`, `G.maxDegree ≤ Δ`, a strong clique, and
  `C.card ≤ 7 * (Δ - 3)`, which is 70 at Δ = 13.
- The elaborated `#check` output is in `audit/types.out`.
- `lean/audit/AuditTypes.lean` restates the theorem in plain Mathlib, with no K4D13 definitions in the statement, and proves
  it by `exact K4D13.c8free_strongClique_le_d13 …`.
- `boundary_k4_d13` confirms that the bound is attained at Δ = 13: 70 edges and maxDegree 13.

## V5. Tamper tests (`lean/audit/tamper.py`; `audit/tamper_results.json`, `audit/tamper_results_hyp_removal.json`)
Each tamper edits one place in a copy of the replay sources and recompiles the affected chain against the replay oleans.

| id | change | result |
|---|---|---|
| A | headline `13 ≤ Δ` → `12 ≤ Δ` | rejected (type mismatch) |
| B | `_fin_d13` 13 → 12 | rejected |
| C | bound `7 * (Δ - 3)` → `7 * (Δ - 3) - 1` | rejected |
| D | cycle length 8 → 9 | rejected |
| E | `G.maxDegree ≤ Δ` → `≤ Δ + 1` | rejected |
| F | Wall 1 `13 ≤ Δ` → `12 ≤ Δ` | rejected |
| G | Wall 2 `13 ≤ Δ` → `12 ≤ Δ` | rejected |
| H | staircase `2 * k ≤ Δ` → `2 * k - 1 ≤ Δ` | rejected (`omega`) |
| I | stability `14 ≤ Δ` → `13 ≤ Δ` (the 14 → 13 boundary) | rejected, but only structurally: at Δ = 13 the hypothesis 6Δ − 7 = 71 ≤ \|C\| contradicts the bound, so the tampered statement is still true |
| J | T = 3 refutation `70 ≤ C.card` → `69 ≤` | rejected (`omega`) |
| K | superadditivity range `a + b ≤ 7` → `≤ 8` | rejected |
| L | remove C₈-freeness (`hC8 : True`) | rejected |
| M | remove the degree bound (`hmax : True`) | rejected |
| N | weaken distance `≤ 2` → `≤ 3` | rejected |
| S | proof of `HamConn7.dense7_ext_deg_le_one` (the last declaration in `HamConn7`) replaced by `sorry`; chain HamConn7 → T3_K47 → Dense7_Core → Wall1_D13 → Main recompiled | chain compiles; `sorryAx` appears in the headline's axioms |

Every rejection is an elaboration error inside a proof, not a parse error. The 13 → 12 rejections show only that **this
proof** needs Δ ≥ 13, not that the theorem fails at 12.

## V6. Portable script
`lean/replay_k4d13.py` was run from an empty output directory on a merged source tree. It used #226's dossier `lean/KGen`
and `lean/KGLow` plus this dossier's `lean/K4D13`, and was wrapped by the gate and the runner. Result:
- `REPLAY OK`, 72 modules;
- audits re-run, with the same axioms output;
- peak 954.3 MiB (`P7Free_N7`); per-module values are in `audit/vmhwm_dossier_replay.tsv`.

The 59 upstream files were checked byte-identical between `STRC6/kgen`, `STRC6/kglow` and #226's dossier.
