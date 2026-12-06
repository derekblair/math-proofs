# VERDICT3: Lemma Q (K4D11 §9) at Δ=10. Read: PROOF_K4D11.md §8-§10 (docs only). No code/checks/ read.
Scripts: w56/lemq_cases.py (exhaustive combinatorial core of Lemma Q), w56/lemq.py, w56/lemq2.py, w56/lemq3.py (Δ=10 application).
1. Lemma Q re-derived by hand: SOUND. Uses only: strong clique, C8-free, G=G[V(C)], D=C[Q] ⊇ K5 minus <=2 edges (alpha(D)=2 => cover>=3),
   P34/PH/(H) path facts, outside vertices x,y,z∈U and a,c∈W distinct from Q. No Δ anywhere (Δ enters only in the cell arithmetic).
   Exhaustive check (all 4 isomorphism types of D; all A_x,A_z,N_Q(a),N_Q(c) ⊆ Q satisfying the cover/size hypotheses; scenarios W(x)=W(z)=∅;
   W(x)=∅,c∈W(z); a≠c; W(x)=W(z)={a}; closing rules j=3 (Hamilton), j=4 (4-vertex Q path), j=5 (3-vertex Q path)): 0 failures in ~1.95M cases.
   Note: the doc's case "|A_x|>=2 when W(x)={a}" is used only in the shared-a case; the a≠c case needs no size bound (my check imposes none).
2. Δ=10 adaptation. Statement of Lemma Q: UNCHANGED. Cell closure arithmetic changes:
   cap_x = 6+d_F(x), σ_x := 6+d_F(x)-n_x >= 0, violation (|C|>=50, e_out<=10) gives Σσ <= |F| (doc at Δ=11 had |F|-2: two units of slack LOST).
   Consequences: (i) |F|<=3 (not <=4) gives n_x >= 6+d_F-|F| >= 3 for all x and a 2-path exists (G[U] has >=7 edges) -> Lemma Q.
   (ii) |F|>=4: a vertex with n<=2 costs σ >= 4+d_F; two such cost >= 8+d1+d2 > |F| (|F| <= d1+d2+3): at most one low vertex ℓ.
   If G[U-ℓ] has a 2-path, its ends have n>=3 -> Lemma Q. Else G[U-ℓ] is a matching, F[U-ℓ] ⊇ C4 and each v∈U-ℓ has d_F>=2 so n<=5 costs >=3 but leftover = |F|-(4+d_F(ℓ)) <= 2: all four n>=6, r>=4 -> C4 of F with SDR -> C8.
   (iii) no low vertex, no 2-path: G[U] is a matching (e<=2), |F|>=8; the doc's "n<=5 costs >=5" is false here (cost 1+d_F=4..5, two such vertices are affordable when F=K5: n=(5,5,10,10,10)). So the doc's argument must be adapted: take the four LARGEST-n vertices a>=b>=c>=d and F-cycle d-a-b-c: r sorted = (d-2,d-2,c-2,b-2) >= (1,2,3,4) needs d>=4,c>=5,b>=6, which follows from Σσ<=10 (d<=4 would force two deficits >=6; b<=5 four deficits >=5). Shown by hand for e=0; e=1,2 by the finite check.
3. Exhaustive application: all 34 graphs G[U] on 5 vertices, e_out=8,9,10, ALL vectors n<=cap with Σn=50-e-e_out (down-closure: both Lemma-Q hypothesis n_x,n_z>=3 and the SDR test are monotone in n):
   e_out=8: 2,491 vectors; 9: 4,167; 10: 6,638. Closed by Lemma Q (some 2-path with both ends n>=3): 1,456 / 2,625 / 4,415. Remaining 1,035 / 1,542 / 2,223 are ALL closed by the plain weight-8 SDR abstraction (4-cycle in F with sorted realizers >= (1,2,3,4); no ext lemmas and no K4P needed). RESIDUAL = 0 in all three. This covers the 4/13/34 residual orbits after K4P (and everything else).
   Hypothesis n>=2 variant (doc's SAT remark) also leaves 0 residual (plain abstraction closes the rest).
4. Doc issues for K4D11 §9 (not K4D10): case (iii) above if ever reused at Δ=10; "|F|<=4" threshold is Δ=11-specific; "(5,255 vectors)" is the Δ=11 count.
