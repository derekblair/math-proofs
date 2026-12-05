# Neon review brief — k4d9 cell (6,1) layer (read-only)

Rules: READ-ONLY on all repo files. Do NOT run lean/lake. Python only as
`nice -n 19 timeout 600 bash -c 'ulimit -v 1500000; python3 ...'`. Scratch ONLY in
/workspace/research/STRC6/k4d9_lrev_scratch. Do not edit, delete, or launch anything else.

Root: /workspace/research/STRC6/k4d9/lean_probe/src (Lean), /workspace/research/STRC6/k4d9/w61d9 and
/workspace/research/STRC6/k4d9/nu3 (generators). Some modules are still compiling; review the sources.

Goal: `K4D9W61.openCell9_61 : K4D9F.OpenCell9 G C hC 6 1` (K4D9W61/Cell.lean) and `K4D9F.le42_of_cells6` (K4D9F/B6.lean,
6 hypotheses (0,7),(1,6),(2,5),(4,3),(5,2),(7,0) on top of `le42_of_cells7`). Report SOUND / GAP (file:line) / NIT:

1. Band split (Cell.lean): E = #C-edges avoiding U ≤ hD 1 = 3 (avoid_hD); E ≤ 1 / 2 / 3 cases.
2. E ≤ 1 (K4D9S): Defs.lean (K4C4/K4C3 cap = 3 + Σ_j b v j with b v v = 1, W61H), Cap.lean (k4pN, k3pN: pigeonhole C8
   lemmas), Graph.lean (xs_ge, no_le, k4c_of, k3c_of, cell61_le1: accounting Σn ≥ 27 + |F|). Generator w61d9/s61.py (tree,
   K4PCap closers) + gen61.py (Lean tree; W_SMALL splits only change module packing). Check the K4PCap closer conditions
   in s61.py match K4C4/K4C3 exactly (r_i ≤ min(n_k,n_v) − 2, r_i ≥ 3, Σ r > cap).
3. E = 2, 3: K4D9W61/Bridge.lean — wset_le3 (T = 1 ⇒ |Wset| ≤ 3), tri_core, k3_label, p3_label (relabelling), cQ_p3/cQ_k3,
   hyp_of (K4D9U6.Hyp from bits + m ≤ n; nb_eq: Hyp's n = extNbrs card). K4D9T2/K4D9T3 Defs.lean (W61E: NEED 28 − E;
   job fields j<k>) from w61d9/gen61e.py; s61b.py (n-split refinement until genU job (F, m = min S)); B2/B3.lean (band
   theorems, mkband61.py), J/E<E>_<k>.lean (¬Hyp from the certificate's `closed`).
   Check: job field statements (bits b i j = [ (i,j) ∈ F ], m_x ≤ n x) match what hyp_of needs; F literal identical in J,
   B and certificate; the P3 labelling (e1 middle; s(e0,e2) ∉ C) and K3 cq lists.
4. K4D9U6 (NU = 6 port, nu3/mknu.py NU==6 branch + nu3/patch_6/Check.lean, UpSpec.lean, UW.lean + K4D9U6/UWr/R*.lean):
   upEntries is now computed from a witness table UW6 (skeletons re-validated: sq nonempty, nodup, < 6, |st|+1 = |sq|;
   F-steps re-checked). Argue soundness: `up`/upTab only used positively (badUp_skel in UpSpec). Check nodupB_spec and
   that a missing table row (none ⇒ []) is sound. Check NU-dependent constants in the generated K4D9U6 files (6, 64 labels,
   36 uv pairs, capU = 9 − (5 − dF)) — grep for leftovers of 3/8/9-pair NU = 3 constants.
5. Certificates: w61d9/emitB16.py (generated from nu3/q34/emitB13.py by w61d9/mkB16.py: 64 labels, U range 6, no wf),
   jobs61.json (69 jobs), mkjobs61.py (witness table).
6. Hygiene grep over K4D9S, K4D9T2, K4D9T3, K4D9U6, K4D9W61, K4D9F/B6.lean, AxB6.lean: no sorry/admit/native_decide/
   axiom/unsafe/implemented_by; decide only on concrete data.
Write the report to /workspace/research/STRC6/k4d9_lrev_scratch/REVIEW_61.md and print a 10-line summary.
