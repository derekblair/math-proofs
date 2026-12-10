# K4D12: native verification V1–V6 (coordinating session, 2026-11-30, ~18:55–19:25 PST)

**This verification is by the same coordinating session that wrote the proof and the build, so it is not independent.**
A fresh Neon review and verify is pending the agy quota reset (~Dec 2, 11 PM PST); results will be appended here and to the PR.

Every Lean start waited for `sched/memacct.py` effective_free ≥ 0 and went through `run_low_lean_candidate_v3.sh 600`.

## V1. Cold replay and olean parity
- `tools/verify_upstream.py`: 72/72 upstream oleans (13 K4D13 + 38 KGLow + 21 KGen) match #237's
  `OLEAN_HASHES_build.sha256` bit-for-bit.
- `tools/replay.sh /tmp/k4d12_replay2`: 35/35 modules rc 0 from a fresh copy of the sources; 35/35 `.olean` byte-identical
  to the build (`OLEAN_HASHES_build.sha256` = `OLEAN_HASHES_replay.sha256`). A first replay showed 10 path-only differences
  (linter logs storing the source path); fixed as described in `BUILD_REPORT.md`, then rebuilt and replayed.
- A same-module double compile into two fresh directories gave identical oleans (determinism check).

## V2. Axioms (verbatim, `lean/axioms.out`)
```
'K4D12.c8free_strongClique_le_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.c8free_strongClique_le_maxDegree_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.c8free_strongClique_le_fin_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.hairyKDelta_attains_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.boundary_k4_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.empty_graph_nonvacuity_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.c8free_n_le_9_edges_le_27' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.lemma7A_P6' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.lemma7A_AH' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.cell43_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.star5' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.w2a_c8' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.w2a_refute' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.w2b_refute' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.wall1_T_ge_4_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.wall1_T_eq_3_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
'K4D12.smallT_refute_d12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## V3. Hygiene (`hygiene.out`)
0 matches for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern`, `decide +kernel`,
`ofReduceBool`, `debug.skipKernelTC` in `lean/K4D12`. All `set_option`s are linter switches.

## V4. Statement fidelity (`types.out`)
The headline matches the `PLAN_K4D12.md` statement token for token (only line breaks differ) (k = 4 via `p.length = 8`, `12 ≤ Δ`,
`C.card ≤ 7 * (Δ - 3)`). `lean/audit/AuditTypes.lean` restates it in plain Mathlib and closes it with the theorem, and
does the same for the 63-edge, maximum-degree-12 sharpness example.

## V5. Tampers (`tamper_results.json`, `lean/audit/tamper.py`)
Each tamper copies the replay sources, changes one statement, and recompiles that module and everything downstream.
All 14 rejected:

| id | change | rejected at |
|---|---|---|
| A | headline 12 ≤ Δ → 11 ≤ Δ | Main |
| B | `Fin` form 12 → 11 | Main |
| C | bound 7(Δ − 3) → 7(Δ − 3) − 1 | Main |
| D | cycle length 8 → 9 | Main |
| E | maxDegree ≤ Δ → ≤ Δ + 1 | Main |
| F | h₁₂(4) = 27 → 26 | Wall1_D12 |
| G | Lemma 2.1 bound 27 → 26 | Ex9_27 |
| H | Prop. 3.1 bound + 40 → + 39 | Cell43 |
| I | Lemma 4.1 hypothesis 4 ≤ e(F) → 3 ≤ | Star5 |
| J | W2-a hypothesis 64 ≤ C.card → 63 ≤ | W2Special |
| K | Lemma 7A (P6) 16 ≤ e(J) → 15 ≤ | L7Gen |
| L | drop C₈-freeness | Main |
| M | drop maxDegree bound | Main |
| N | distance ≤ 2 → ≤ 3 | Main |

Sorry propagation: a `sorry` replacing the proof of `star5`, and separately of `lemma7A_P6`, compiles through to `Main`,
and `#print axioms K4D12.c8free_strongClique_le_d12` then lists `sorryAx` in both cases.
Caveat: A/B show only that this proof needs Δ ≥ 12; I is rejected where the 4-edge hypothesis is passed to the halves.

## V6. Portable script
`lean/replay_k4d12.py` was run from an empty output directory on a merged source tree: #226's dossier `lean/KGen` and
`lean/KGLow`, #237's dossier `lean/K4D13`, and this dossier's `lean/K4D12`, wrapped by the gate and the runner. Result:
- `REPLAY OK`, 104 modules (the 35 K4D12 modules and the 69 upstream modules they import), then both audits;
- K4D12: 35/35 `.olean` byte-identical to the build; upstream: 68/69 identical to #237's manifest, the one difference
  being #237's `Arith_D13`, whose olean embeds its source path (as documented in #237) (`OLEAN_HASHES_dossier.sha256`);
- the axioms output (`lean/axioms.out`) is identical to V2; `AuditTypes.lean` (with the plain-Mathlib restatements)
  compiled (`types.out`);
- peak 959.2 MiB overall (#237's `P7Free_N7`), 908.8 MiB for a K4D12 module (`Wall2_Case2_D12`); per-module values in
  `vmhwm_dossier_replay.tsv`.
