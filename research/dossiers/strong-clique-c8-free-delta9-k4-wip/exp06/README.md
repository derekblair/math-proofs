# exp06: satw.py, an exact-up-to-C_in SAT model of cell (7,0) with lazy C8 cuts (native, Neon review pending; not Lean)
WLOG: choose X'_x within the C-neighbourhood of x with |X'_x| = m_x; W' = union, |W'| <= sum m. Rows: N = sum m (inactive rows allowed).
Constraints: exactly m_x C-edges at x, G-degree caps, W degree <= D, U-W strong-clique pairs (x !~ y), SL (redundant, implied),
lex symmetry breaking on rows, C8-freeness by CEGAR cuts. C_in-free and monotone in m, so UNSAT on the 114 g=0 orbits implies all 141.
- Δ=10 class-1 vector: UNSAT. Positive control hairy K7 (m = 3^7, D = 9): SAT. groundtruth.py: 39/39 pendant configurations SAT.
- bf_selftest.py: exhaustive brute force vs satw on 300 tiny instances: 300/300 agree (167 UNSAT, 133 SAT), 0 bad.
- run_d9.log / d9_t120.jsonl: the Δ=9 sweep over the 114 g=0 orbits (120 s/orbit).
Certificates from this route would be large (10^5 C8 cuts per orbit); it is corroboration, not the planned Lean route.
