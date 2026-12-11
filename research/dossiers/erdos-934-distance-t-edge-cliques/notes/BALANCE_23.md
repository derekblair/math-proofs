# Round 23: re-derived branch balance for girth-6 Stage 2 (1299, k=4)

Status: the derivations below are mine. The code is `scripts/lat2t/r23/balance23.py` and `g6_stage2d.py`.
Nothing from agy is used unless it is re-proved here.

## 1. Branch identity (re-derived)
Fix a root v with branches i=1..6 (u_i in N(v)). For x in N_4, f_x(i) is the number of x's neighbours in N_3 that lie
in branch i. Counting the 5*5*5 = 125 branch-i paths gives sum_x f_x(i) = 125 - loss_i, where loss_i counts paths
absorbed by p2/p3 coincidences and lateral edges. Here 0 <= loss_i <= C3+e and sum_i loss_i = 2cp2+6cp3+2e+lam2 (round 22).
Split f_x(i) = 1[i in S(x)] + (f_x(i)-1)^+, with |S(x)| = k(x), and pool E_i = sum_x (f_x(i)-1)^+. This gives:

    A_i + (n4 - B_i) + n3good(i) + bad3ind(i) + othind(i) + E_i + loss_i = 125.

- A_i: k=2 vertices with i in S.
- n4 - B_i: k=4 vertices covering i. A k=4 vertex misses exactly the pair Q, and B_i = sum_{Q containing i} b_Q.
- bad3ind, othind: indicators of the bad k=3 vertices and of the k in {1,5,6} vertices.

## 2. Caps (proved)
- **(C1) E_i <= Cmax.** By Lemma 22.1, f_x^{(v)}(u_i) = p3^{(u_i)}(x). So E_i = sum_x (p3^{(u_i)}(x)-1)^+ <= C3(u_i) <= Cmax, and sum_i E_i = Xov.
  - This is the one fact behind agy's `3*min(Xov, 2Cmax) - Xov` term. agy did not prove it; it is proved here.
  - It replaces the additive X24+oth allowances that made Dtot wide in rounds 21-22 (task (2): V4-excess allowance tightened).
- **(C2)** The loss_i cap is as above.
- **(C3)** n3good(i) has spread at most D3 = floor((T+R)/3). Proof: round 21, the K_r class count.
- **(C4)** The bad k=3 indicators total 3*n3bad, with each coordinate at most n3bad. Each one now has its own exact contribution w(S)(1 - eg/3) in the contrasts below; previously they went through a blanket spread allowance (task (2): bad k=3 allowance tightened).

## 3. The resulting Stage-2 constraints
Let X_i = E_i + loss_i + bad3ind_i + othind_i. Then 0 <= X_i <= capX and sum_i X_i = Xtot, where Xtot is determined by the profile.
- B_i - A_i - X_i lies in [M, M+D3] for one integer M (C3).
- Summing over i pins M: 6M <= 2n4 - 2n2 - Xtot <= 6M + 6D3.
- Leaf test (exact for this relaxation): for some admissible M, there are integers X_i in [max(0, z_i-M-D3), min(capX, z_i-M)] with sum exactly Xtot, where z = B - A. A prefix version prunes inside the B&B.
- Contrasts with weights w (15 pair vectors and 6 singleton vectors):
  - sum w_i z_i = (1/3) sum_good w(S)(T_x - rho_x) + sum over bad k=3 vertices of w(S)(1 - eg/3) + <w, E> + <w, loss> + <w, othind>.
  - Each term is bounded by an exact greedy maximum under its per-coordinate cap and fixed total.

## 4. Pair bound (re-derived, stronger than round 22)
Fix a pair Q, with a = |V2(Q)| and b = b_Q. The V2(Q)-V4(Q) edges form a C4-free bipartite graph (girth 6) with e >= e_lo edges. Then:
- minch(b, e) <= C(a,2) and minch(a, e) <= C(b,2), where minch(n, e) = min sum C(d,2) over n degrees summing to e.
- e <= ab and e <= 2b + Dl4.
minch is increasing in e, so substituting e_lo is valid. L_Q is the least b satisfying all of these. It contains the round-22 bound max(ceil((e-Dl4)/2), e-Dl4-C(a,2)).

## 5. Gaps found in agy's R10 strong balance / pair bound
- (a) The Xov term needs (C1), which agy states without proof. It is now proved, so no change is needed there.
- (b) U_diff: see (e). It was first flagged as unproved, then re-derived and found sound.
- (c) `check_balance_strong` with S_plus/S_minus/cap_minus: its exact-enumeration branch (slack <= 3) is sound for the constraints above. Its capped-Sigma c^2 branch is replaced here by the exact leaf test.

Consequently agy's 399 (beta=15, corrected constant) is still not independently confirmed. Section 6 gives my own count.
- (d) **The joint V₂-edge budget** (agy's `V_tot` / `gen_L` Pareto L-tuples) is **sound**. Each x ∈ V2(Q) has q_x = 6 − m_x ≤ 4 edges into N4, and at girth 6 they go only to V4(Q) or to k ∈ {5,6} vertices. Hence Σ_Q (4a_Q − e_Q) ≤ e25 + e26 + Σ(4 − q_x).
  - My round-22 and stage2d per-pair bound q_min·a_Q − (e25 + e26) was much weaker, and this was the main reason my counts were above agy's.
  - Now in g6_stage2e.py.
- (e) **U_diff is sound.** It follows from the pair contrast 6d_Q + 3Σ_{R meets Q} d_R ≤ Φ⁺ + 2(n4 − n2) together with d_R ≥ −v_R/2, which is a finite KST check for a ≤ 13. It is implied at my leaves, which check the exact contrasts on a fully fixed B.

**Net: no gap found in R10 §4.2–4.3 (unlike the β constant).** agy's 399 at β = 15 (corrected constant) now rests on components I have each re-proved. My independent count is in LOG 23.5+.
