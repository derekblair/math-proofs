# Neon design session NDREST (read-only on the repo)
Rules: read-only except your outputs. Python only as `nice -n 19 timeout 600 bash -c 'ulimit -v 1500000; python3 ...'`;
scratch in /workspace/research/STRC6/k4d9_lrev_scratch/rest/. No lean/lake. Output:
/workspace/research/STRC6/k4d9_lrev_scratch/rest/DESIGN_REST_NEON.md (sections 4-6 below), claims marked VERIFIED/CONJECTURE.

Read k4d9/design_rest/DESIGN_REST.md, k4d9/PROOF_K4D9.md, k4d9/BUILD_PLAN_K4D9.md, lean_probe/src/K4D9F/MainC.lean, Frame.lean,
lean_probe/src/K4D9R/TwoK4.lean, and the relevant k4d10 originals (k4d10/w70d10, k4d10/lean/src/K4D10W, K4D10Z).
4. (0,7): concrete Lean plan (SCCyc(9..15) + ladder). Can TwoK4 shorten it? Module list and estimate.
5. (2,5)/(1,6): the B3 bridge list item by item: what each lemma states, which existing K4D10Z/K4D9Z/K4D9B pieces it reuses,
   and whether TwoK4 removes any (survey: how many of the 11v e=25..29 graphs / 10v e>=22 lists / [3,3] [3,2] cases contain two
   disjoint C-K4's; find the data files and measure).
6. (7,0): the Δ = 9 w70d tree port and bridge. Survey with w70d9/s7_try.py-style code: bad vectors / orbits at Δ = 9, and
   how many TwoK4 (or other cheap structural lemmas) kill. A concrete module plan.
Finish with a recommended order (cheapest hypothesis drop first) and estimated module counts.
