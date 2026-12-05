# exp07: native review of Neon's GATE0A rules (native, Neon review pending; not Lean)
- rcheck.py: independent re-check of each certificate in neon_scripts/gate0a/results.json against exp05/orbits141.json
  (cap recomputed from G[U] and D; m taken from the orbit file). Result: 141/141 OK at D=9; 13/13 OK on the Δ=10 residues at D=10.
- rfind.py: an independent exhaustive finder for the five rules (K13P, P3W, P5_Pair, P5P4_Pair, P4_Edge).
- rsound.py: soundness self-test. Random (G[U], m, D) with D in 6..9; exp06/satw.py decides whether a C8-free witness of the
  relaxation exists (U-W strong-clique pairs, degree caps, C8-free; every hypothesis the rules use holds in such a witness).
  Any rule firing on a satw-SAT instance would be a soundness bug. Results in rsound.log.
- Hand review: each of the five rule proofs in GATE0A.md section (1) was checked line by line (case splits exhaustive, the 8 cycle
  vertices distinct, slack counts correct, SL used only on non-adjacent pairs). No gap found.
