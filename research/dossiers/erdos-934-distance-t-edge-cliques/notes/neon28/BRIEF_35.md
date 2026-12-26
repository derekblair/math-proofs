# Brief 35 (Erdős #934, Δ=6, t=4, |E|=1299 open case; girth 6, k=4 roots, n=433)
Residual: 41 root profiles in /workspace/e934_agy26/RESIDUAL_35.txt. Notation as in BRIEF_29 and ANSWER_29: type (k,m,w,mode); S(x); f_x(i) ≤ 3; δ = (f−1)^+; D_i(x); β.
Verified tools you may use: Lemma 24.1, (★) and (★') (β + F_i(y) + D_i(x) ≥ m_x − 1), the clique rule, your Theorems 1, 2, 3A and 3B, and |N5| = 0.
New verified facts (rounds 31–34):
 (F1) A (2,3,3) vertex has only (4,4,4) N4-neighbours when no non-clean type has k ≥ 4, so D = 0 for it.
 (F2) For y in N3 and P = N(y) ∩ N4: a non-clean N4-neighbour x' of some x ∈ P is not in P and is adjacent to at most one member of P.
      So Σ_{x∈P} ⌈|D(x)|/Δmax⌉ ≤ N_W − #(non-clean members of P).
 (F3) Supplier-level clique rule: units on branch i at vertices x with missing set M come only from non-clean x' with S(x') ⊇ M.
 Exact column-generation LPs built on (★'), (F2), (F3) and per-type multiplicity still leave, for example, (3,4,4)×6, (4,4,4)×9, n222=3 FEASIBLE.
REQUEST (complete proofs, exact hypotheses, write to /workspace/e934_agy26/ANSWER_35.md):
 (A) Extend Theorem 1 to w > 4 types: profiles with (2,4,4) together with (3,5,5), (4,5,5) or (5,5,5) (see the cp=e=0 lines).
     Where does the w ≤ 4 hypothesis enter, and what bound on n_{w≥4} or on Σ(6−m)Δ survives?
 (B) cp2 ∈ {1,2} families with mode-1/2 types (3,2,3,1), (3,3,4,1), (3,1,3,2), (3,2,4,2), (3,3,5,2), (4,3,4,1) (see the cp2 lines).
     Note that for mode-1 types m = k − 1 (or less), and β > 0 only at y_a and its ≤ 8 siblings. Give single-root contradictions or count
     inequalities (e.g. on Σ D, on the anchors, or via Theorem 3B's Σ e(u_i) = R(v)) that kill any of these.
 (C) If you see a structural reason why (3,4,4)×6, (4,4,4)×9/11 at cp=e=0 must fail (an extension of Theorem 2 past |W| = 4), give it.
Be explicit about every girth/clique-rule use. I will verify everything line by line before using it.
