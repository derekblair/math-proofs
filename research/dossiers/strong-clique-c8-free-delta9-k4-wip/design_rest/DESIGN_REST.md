# DESIGN_REST — remaining cells (7,0) [B2], (2,5)/(1,6) [B3], (0,7) at k = 4, Δ = 9 (native, Neon review pending)
Started 2026-12-04 04:0x PST. Living document; Neon design session NDREST adds sections 4–6.

## 1. Statement owed (K4D9F/MainC.lean `OpenCell9 G C hC u t`)
For every U with |U| = u and compHalfSum(edgeInducedGraph G C) U = t, assuming K7C density (every 7-set has ≤ 17 C-edges)
and C.card + e(G[U]) ≤ 9u + hD t, show C.card ≤ 42. Current best theorem: B8 (8 hyps); D7 (6,1) and D6 (5,2) are building,
B7 (3,4) is building (vector 171 closed by K4D9R.TwoK4).

## 2. Inventory (from PROOF_K4D9.md §(7,0),(0,7),(1,6),(2,5) and BUILD_PLAN_K4D9.md B0/B2/B3)
- (0,7): need 43; designed as CLOSED by SCCyc(9..15) + Ladder U_c,9 (15 leaves, PROOF line 88/181). No Lean yet.
- (1,6) / (2,5): B0 leaf certificates BUILT (1,331 modules, K4D9Z.*, K4D9B.*, axioms clean, BUILD_PLAN 11:59). Still missing (B3):
  e-embedding bridge (10/11 v), Norm (hsum 38, nod7 from K7C), DeltaLe3 + attachment exhaustiveness, SCCyc(9..15), part41,
  pure-math closures (7+6, 8+6, 7+7, [3,3], [3,2]), counting U_sc(11) ≤ 26 ⇒ U_sc(13) ≤ 33.
- (7,0): K4D9A rules/closers/tables built (141 vectors). Missing: Δ = 9 w70d tree (port of k4d10/w70d10/gen10.py: 791 bad →
  141 orbits), bridge extNbrs/IsStrongCliqueSet → cl9a_of context, orbit transport. w70d9/s7_try.py is the survey start.

## 3. New tool: K4D9R.TwoK4 (reviewed SOUND, REVIEW_171.md)
SC + C8-free ⇒ C has no two vertex-disjoint K4's. Corollaries to evaluate for each remaining cell: any C-component structure
with two disjoint C-K4's is impossible (prunes (0,7)/(1,6)/(2,5) component lists and (7,0) exterior shapes); same 2-matching
mechanism as SC-cut. Survey targets: fraction of the B0 survivor lists, the 11v e = 25..29 graphs, and the 141 (7,0) orbits
killed by TwoK4 (or a K4 + K4−e / K4 + C4 variant).
