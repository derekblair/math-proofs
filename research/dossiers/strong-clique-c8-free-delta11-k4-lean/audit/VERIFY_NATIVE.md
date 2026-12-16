# K4D11: native verification V1–V6 (coordinating session, 2026-12-01, ~10:40–11:25 PST)

**This verification is by the same coordinating session that wrote the proof and the build, so it is not independent.**
A fresh Neon review and verify is pending the agy quota reset; results will be appended here and to the PR.

- **V1, cold replay:** `tools/replay.sh` rebuilt all 105 modules from a fresh copy of the sources into an empty
  directory; 105/105 `.olean` byte-identical to the build (`audit/OLEAN_HASHES_{build,replay}.sha256`). The 107 upstream
  oleans (35 K4D12 + 13 K4D13 + 38 KGLow + 21 KGen) match the manifests of #244 and #237 bit-for-bit
  (`tools/verify_upstream.py`). A first comparison showed 5 path-only differences (linter warnings that store the
  source path); those modules now switch the linters off, were rebuilt, and the replay was rerun from scratch.
- **V2, axioms:** `lean/axioms.out`, 19 declarations, all `[propext, Classical.choice, Quot.sound]`.
- **V3, hygiene:** no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`
  (`audit/hygiene.out`). The only `set_option`s silence linters.
- **V4, statement fidelity:** `lean/audit/AuditTypes.lean` prints the headline types and restates the headline (and
  the 56-edge sharpness at Δ = 11) in plain Mathlib, closed by the theorem (`audit/types.out`).
- **V5, tampers:** 17 tampers, all rejected with a Lean elaboration error at the expected module: threshold 11 → 10
  (headline, `Fin` form), bound − 1, cycle 8 → 9, degree Δ + 1, h₁₁(5) 34 → 33, `l8_23` 23 → 22, Lemma B 24 → 23, (2,5)
  bound 34 → 33, `miss4` 18 → 17, `qp3_fin5` 8 → 7, W5 out ≤ 7 → ≤ 8, `sparse43` out ≤ 15 → ≤ 16, Lemma Q n ≥ 3 → ≥ 2,
  and removal of C₈-freeness, of the degree bound, and distance ≤ 2 → ≤ 3. A `sorry` inside `lemmaQ`, `hc7_fin7` and
  `w70_refute` each shows up as `sorryAx` in the headline's axioms (`audit/tamper_results.json`). Caveat: the 11 → 10
  rejections show only that this proof needs Δ ≥ 11.
- **V6, portable clean rebuild:** `lean/replay_k4d11.py` was run end to end from an empty output directory on a merged
  source tree (#226's `lean/KGen`, `lean/KGLow`, #237's `lean/K4D13`, #244's `lean/K4D12`, this `lean/K4D11`): `REPLAY
  OK`, 208 modules, then both audits. K4D11 oleans 105/105 identical to the build; upstream 102/103 identical, the one
  difference being #237's `Arith_D13`, whose olean embeds its source path (as documented in #237 and #244); axioms output
  identical to V2 (`audit/OLEAN_HASHES_dossier.sha256`, `audit/vmhwm_dossier_replay.tsv`).
- **Memory:** every Lean start waited for `sched/memacct.py` effective_free ≥ 0 and went through the memory-capped
  runner, one Lean process at a time. Every kept module is under 1000 MiB: build peak 965.4 MiB (`W70P4_15`), V1 peak
  955.5 MiB, V6 peak 957.0 MiB (`W70P4_15`); outside the 76 generated `W70P*` modules the build peak is 885.6 MiB
  (`W70Graph`). See the memory cap note above for the one discarded over-cap attempt.

## Build fixes on 2026-12-01 (native)
Compile errors fixed in the first compile of Ex9_24, Ex11_34, Wall1_D11, Realize and QExists (let-bound atoms bridged for omega, Sym2 image direction, `Finset.add_sum_erase` direction, `interval_cases` replaced by explicit case splits, a classical instance for the sparse-cell hypothesis of `wall1_T_eq_3_d11` with a `convert` bridge, and removal of a `le_trans (by omega)` that hit the heartbeat limit). No statement was weakened; the statements tampered in V5 are unchanged from PROOF_K4D11 §10. One portability fix to `tools/replay.sh`: its gate loop ran under `set -e` and aborted when memacct.py exits 75 (effective_free < 0); it now waits.
