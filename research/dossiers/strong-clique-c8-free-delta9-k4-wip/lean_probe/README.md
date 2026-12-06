# gate 0C: K4D9P Lean checker + memory probe (native, Neon review pending)
K4D9P is the Δ=9 port of the K4D10G (4,3) certificate checker (Check/CtxT/Cert). Only the three Δ constants changed: capU, free
and cond, 10 → 9. gen/ holds the ported gen43cert (ctx.py, gencert.py, emit.py). Built with k4d10/lean/c.sh (memacct gate,
run_low_lean_candidate_v3.sh flock, 1000 MiB VmHWM cap, one Lean at a time). Oleans live in /workspace/research/STRC6/k4d9_olean,
outside the PR tree (since the 2026-12-03 box replacement; before that they were in /tmp). Mathlib comes from the
formal-conjectures lake cache. src/K4D10M is a symlink to the k4d10 sources (Cyc8, SL; read-only) and is excluded from the PR sync.
Full rebuild: ./rebuild0C.sh (restartable).

## Checker extensions (all proved sound in Lean, standard axioms only, no sorry/native_decide)
- CertX.lean (Bool level, sound against recL itself, so check43/wcheck and the graph soundness are unchanged):
  - early cap in `.node` (capAny);
  - early-R2 `.r2E u a b`;
  - E6 `.fullD` (wcheck refuted on the cover-DFS list DF, not List.range 2^q);
  - `recL_consX` chained combine, `check43_of_certX`.
  - Helper names were renamed SubX/hamfree_subX/mem_orX/mem_zeroX so they don't clash with the graph chain.
- Graph chain (PathSpec … Sound): Δ=9 port of K4D10G check43_sound / not_hyp_of_closed (sed K4D10G→K4D9P; Δ edits in
  World.deg, Count, Sound.free_eq).
- R6B.lean (Bool) + R6.lean (graph, Mathlib): rule R6, W-pair C8 + per-Q-vertex spare.
  - `recL6` = recL with the leaf test `wcheck && r6all wit`.
  - r6all: for every u, nW_u ≤ Σ_{S∈adm u} cap6 S, where:
    - cap6 = 1 for a kernel-checked self-conflict witness (two disjoint Q-paths, 6 vertices, ends in S → C8 through two
      W-vertices; `selfOK_c8` via c8_qpath_w);
    - cap6 = min_{b∈S}(9 − |lam b| − deg_Q b) otherwise (`fiber_cap` via nbr_split);
    - cap6 = 1000 for S = 0.
  - `r6_true` (fibres of a choice map t ↦ admissible T ⊆ S_t), `recL6_true`, `not_hyp_of_rec6`.
  - GX6/chkX6 trees reuse every CertX leaf via `recL6_le`; `recL6_consX` combine.

## Vectors (gen/emitX.py, gen/emit6.py)
- X1 = H1 C7_16_813 (q=7, F17, m=(5,8,5,8)).
- X2 = D53_13_20_1 (q=8, m=(3,9,9,9)).
- X3 = synthetic Q=K5+K5 (q=10).
- K25 = C7_10_289 (q=7, Q=K_{2,5}, the only vector needing R6).
- Logs: build_X1/X2/X3.log (pre-replacement), build_X*_r2.log (rebuild with final sources), build_G.log, build_R6.log,
  rebuild0C.log.
- Old-checker probes: probe_*.log, H1/H2/H3.
