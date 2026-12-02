# WORK IN PROGRESS — C8-free strong clique, k=4, Δ=10 (target bound 7(Δ−3) = 49)

**Status: computer-assisted, native, Neon review pending. NO Lean. The bound is NOT yet fully proved.**
Stacked on #265 (Δ=11). Draft; never merge.

- Counterexample search (simulated annealing `search/sa.py`, CP-SAT relaxations): nothing above 49 found (the best is a hairy K7 with 49).
- Solver-free progress (2026-12-01, native, Neon review pending, not Lean):
  - (3,4) is explicit (§J QH + Hub′).
  - (7,0): all 13 residues are closed by hand (§M).
  - (4,3): all 233 QH-open jobs are closed by ext43 (§N, 151 jobs), Lemma STAR (§O, 37 jobs) and the labelled lemmas of
    gen43 (§P, 45 jobs). gen43 has been checked against CP-SAT and against sampled real graphs, with 0 conflicts. It still needs
    an independent re-derivation.
  - Still open for a full proof: the geng exterior facts, the other cells' solver results, and all Lean work.
- Cell status (barrier U with |U|+T ≤ 7, cells (|U|,T)): see `PROOF_K4D10.md` (cell table and §J) and `PLAN_K4D10.md` §6.
  - Closed by abstraction or hand arguments: (6,·), (5,·), (4,2), (3,3), (2,5) (Lemma K7C + K6·K6), and all of (3,4) (Lemma QH + Lemma Hub′, PROOF §J).
  - Closed only by solver or enumeration (no Lean-checkable certificate yet): (7,0) residues (typecp on 13 bad vectors), the (4,3) residues (233 jobs; sweep complete, all INFEASIBLE, PROOF §K), (1,6)/(0,7) exterior facts (geng plus `tools/c8prune.c`).
- Lean: NO-GO for now. `bv_decide`/LRAT uses `Lean.ofReduceBool` (not a standard axiom), so the route is explicit-witness trees.
  Kernel LRAT via the box's verified LRATK2 checker is a possible later route (it needs graph-level CNFs and bridges). See `LEAN_PLAN_K4D10.md` rev 2.
- Critique and binding errata: `CRITIQUE_K4D10.md` (E1–E19).

Requirements: Python 3 with networkx and ortools 9.15 (`search/typecp2.py`, `one_job.py`); nauty 2.8.9 geng with the PRUNE hook
`tools/c8prune.c` (`-DDENSE7` variant) for `search/rungeng.sh`. Memory-gate wrappers (`gatepause.sh`, `rerun34.sh`) refer to box-local paths.

- LRATK2 feasibility test (`LRAT_TEST_K4D10.md`, `lean/`, `lrat/`):
  - The checker uses [propext, Quot.sound] (fresh build).
  - The graph CNF "8 vertices with ≥ 23 edges ⇒ C8" is Lean-certified in 113 modules (max 865 MiB), with no graph bridge yet.
  - n = 9 is already 25× bigger, so the geng facts are a dead end by plain CNF.
  - The typecp residues need a count-level CNF plus a soundness bridge.
