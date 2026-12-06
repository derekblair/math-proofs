# CRITIQUE_RELAX_K4D10: self-critique of PLAN_RELAX rev 1 (native, Neon review pending); binding errata
- **X1 (size, binding).** LRATK2 needs about 600 MiB per 400 literal CNF clauses (measured). A count-level CNF with
  thousands of types and sequential counters easily has 10^5–10^6 clauses, i.e. hundreds to thousands of modules *per
  residue* just to load the CNF, times 246 residues. Binding: phase C must not start before G1. C-CNF is kept only if
  the CNF is ≲ 20k clauses per residue.
- **X2 (CDCL on counting).** Infeasibility here is driven by sums (|C| ≥ 50 against degree budgets). CDCL is weak on
  PB/pigeonhole-type reasoning, so LRAT can blow up exponentially even if the CNF is small. CP-SAT closes these jobs with LP
  reasoning; the C-LP route mirrors that. Binding: measure both.
- **X3 (soundness scope).** typecp2's ext/ext sharp constraint, connector Hall and core/ext cover each rest on graph
  lemmas (sharp lemma min ≤ 2 via K₃,₃ + C8; the cover fact; the Hall/SDR → C8 construction). The Lean soundness must
  prove exactly the constraints the certificate uses. Binding: the certificate generator records which constraint
  families each leaf uses, and Lean proves all of them.
- **X4 (W = singletons).** typecp2 assumes every external vertex is a singleton component of H−U with C-neighbours only in U,
  and G = G[V(C)]. Both must be derived in Lean from the barrier setup (for (7,0): T = 0 means H−U has no edges; for (4,3): Q is
  the only non-singleton component). The (4,3) cell decomposition itself (Tutte–Berge, |U|+T ≤ 7, components) must
  already be formalized. K4D11's Lean has it for Δ=11; check reuse at Δ=10 before claiming.
- **X5 (the whole theorem).** Even with R1–R2 certified, Lean Δ=10 also needs every hand/abstraction cell (§J, K7C, K4P,
  Hub′, QH, the abstraction trees) and R3. Realistic by Wed 23:00: the measurements, B0 and possibly B1/B2 for (7,0) only.
  Binding: no claim of a Lean Δ=10 theorem unless Main_D10 type-checks with standard axioms.
- **X6 (float LP).** Farkas multipliers from GLOP are floats. Binding: certificates are exact (Fractions → Int), and the
  Lean checker verifies them. The float solver is only an oracle.

## G1 measurements (2026-12-01 ~18:10 PST), binding
- Models captured exactly from typecp/typecp2 (search/relaxexport.py; relax/*.pb):
  - (7,0) B3-vector r70_b2: 3,053 variables (2,186 integer), 2,879 linear, 387 bool_or.
  - (4,3) r43_med (C7_12_14, F = {03,12,13,23}): 10,495 variables, 2,228 linear, **731,798 bool_or** (core/core strong-clique pairs).
- **C-CNF: FAILS X1.** Estimated sequential-counter CNF sizes (search/relaxsize.py): ≈ 6.4 M clauses for r70_b2 and
  ≈ 11.9 M for r43_med. LRATK2 takes about 400 CNF clauses per ~600 MiB module, so that is ≥ 16,000 modules per residue
  before any proof steps. Dead.
- **C-LP: FAILS X2.** The big-M LP relaxation is feasible at the root for both. DFS branch-and-bound on r70_b2 hit the cap at
  3,000 nodes (1,414 infeasible leaves, depth 196). Branching only on booleans: 3,000 nodes, depth 121, still open. The
  tree is orders of magnitude beyond the ≤ 50-modules-per-residue gate.
- Remaining certificate idea, one bounded try: C-PB (native linear constraints in OPB, a cutting-planes solver with VeriPB
  proof logging, e.g. RoundingSat). It needs a new kernel-checkable cutting-planes checker in Lean (not LRATK2). Time-box: 1 h
  to measure proof size; if not ≪ 10^5 steps per residue, stop.
- **C-PB: FAILS X1/X2.** Exact 2.x (pip `exact`, cutting planes) on the same proto (search/relaxpb.py, big-M
  linearization, order encoding): UNSAT in 10.7 s, 5,276 conflicts. This is an independent second solver agreeing with CP-SAT.
  With VeriPB proof logging, the proof is **455 MB** for one (7,0) residue (formula 8.4 MB). Kernel checking at LRATK2-like
  rates (~1 MB per 80 modules) needs ~10^4–10^5 modules per residue, and no Lean cutting-planes checker exists. Dead.
- **G1 verdict: FAIL for every certificate route (C-CNF, C-LP, C-PB) on the typecp model as it stands.** The residues are
  genuinely search-heavy: CP-SAT needs 125–150 s for (7,0) B1/B2, and Exact needs about 5k conflicts over ~3k variables.
  Per PLAN §2 this is a dead end at this scale. Phases B and C (soundness formalization + certificates) are therefore NOT
  started. Formalizing soundness of a relaxation whose infeasibility cannot be certified within the caps would be wasted work.
- What could reopen it (math, not engineering): (i) new hand lemmas that remove whole residue families, so that the
  remaining relaxations are tiny; (ii) a much coarser relaxation that still closes (e.g. types aggregated by symmetry
  of G[U]), checked first for closure by CP-SAT and then for certificate size; (iii) for (4,3), 99% of the model is the
  731k core/core strong-clique clauses, so a formulation with only the core edges that matter (Q fixed) is needed.
