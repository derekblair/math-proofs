# #934, t = 3, approach 2: Neon's multi-root sketch (E934-1 §3)
## REVISED VERDICT (after Neon E934-2, which found errors in my first refutation; each Neon point was re-derived by hand, see the end)
- Steps (i) to (iii) SURVIVE as a conditional "cluster lemma". Corrections: the factor in (i) is 1, not 2/3; the result is ≤ 4 clusters, not 2.
  The condition is that Lemma S also holds at near-max-H-degree roots (unproved).
- Step (iv) FAILS: it needs 2 clusters, 4 are allowed, and there is no quantitative version. So the sketch gives NO bound below 3/2. Dead end as stated.
- My objections "(ii) wrong scale" and "(iii) corrected C–S gives only Δ²/4" were WRONG (see the corrections section). The non-additivity remark is true, but it does not matter
  once (ii) is done through S6.
The original (partly wrong) analysis is kept below for the record. Sections marked [WRONG] are superseded.

Status: my analysis plus exact checks. Not peer-reviewed. Scripts: approach2.py, pk.py, pk_sym.py, krein_terms.py (this folder).

## The sketch (Neon E934-1 §3, paraphrased)
(i) At each root a ∈ B(v): 2#C4(a) ≤ jΔ'^2 − W_3(a) ≤ Def(a).
(ii) Hence C2(a) = N^2_{I_v}(a) has size ≈ Δ²/4, and these sets are almost disjoint inside the type-cluster X ∋ a.
(iii) Cauchy–Schwarz over a ∈ X: O(Σ_{a∈X} Def(a)) ≥ |X|(Δ²/4 − |X|/2), so |X| ≥ (1/2 − o(1))Δ², and B(v) has at most 2 complementary clusters.
(iv) The L(G)^3-clique count on opposite-type up-edges then "saturates with zero slack", and an exact containment argument gives a contradiction.

## Step (i): TRUE (with proof), and a little stronger
Root a, j = deg_H a, levels taken from a. A level-2 vertex z ∈ A_2 has w(z) = #(up-neighbours in A_1) and down(z) ≤ Δ − w(z) − lat(z).
So W_3 = Σ_z w(z)down(z) ≤ Δ'W_2 − Σ_z w(z)(w(z)−1) − Σ_z w(z)lat(z), with W_2 ≤ jΔ'. Since Σ_z w(z)(w(z)−1) = 2#C4(a)
(counting C4s a-u-z-u'-a with u,u' ∈ N_H(a)), we get
  2#C4(a) + Σ_z w(z)lat(z) ≤ jΔ'^2 − W_3(a) ≤ Def(a) ≤ εΔ³ at max-H-degree roots a.  [Corrected: I first wrote ≤ (2/3)Def, which is FALSE (C5: lhs = 2, (2/3)Def = 4/3; Neon E934-2). Only 2#C4 ≤ (2/3)Def holds.]
Exact check (approach2.py): at every root of O4 (35 roots), PG(2,2), PG(2,3), PG(2,5), and at the max-degree roots of the truncated Witt graph (506),
and at all roots of 400 random t=3 greedy cliques: no violation. The extremal examples have #C4 = 0 (girth ≥ 5); the random ones have up to 31 C4s per root.
(My first reading, that C4s do not reduce path counts, was wrong. A C4 at z uses up two of z's Δ edges for up-edges, which costs 2 in W_3.)

## Step (ii): [WRONG: superseded, see corrections] FAILS (wrong scale)
To get |C2(a)| ≥ (1/4 − δ)Δ², the 2-walks a→x→a'' inside I_v must have at most δΔ² coincidences, i.e. at most δΔ² in-layer C4s through a.
Step (i) only gives #C4(a) ≤ εΔ³/3. For fixed ε (we need ε = 3/2 − c > 0 fixed to beat 3/2), εΔ³/3 ≫ δΔ² as soon as Δ > 3δ/ε.
So (ii) is valid only when ε = O(1/Δ), i.e. when |E(H)| ≥ (3/2)Δ³ − O(Δ²). The master bound L(Δ) is already (3/2)Δ³ − 2Δ² + O(Δ), so this regime is lower order.

## Step (iii): [WRONG in part: superseded] FAILS (deficits at different roots do not add up), and the stated inequality is off by a factor 2 even in the ideal regime
- Each root's master inequality bounds the same global slack: |E(H)| ≤ L(j_a) − Def(a) gives Def(a) ≤ L(Δ) − |E(H)| ≤ εΔ³ for EVERY a.
  So Σ_{a∈X} Def(a) ≤ |X|εΔ³, and this is the best the per-root tools give. Since |X|(Δ²/4 − |X|/2) ≤ |X|Δ²/4 < |X|εΔ³ once Δ > 1/(4ε),
  the claimed inequality puts no constraint on |X|. Averaging over roots (the suggested "average Lemma S over all max-degree roots" repair)
  runs into the same problem: averaging per-root bounds on one global quantity gives nothing new unless some identity makes local losses add up.
- Even in the ideal case (no in-layer C4s, C2(a) ⊆ X), the correct Cauchy–Schwarz is: if the P_a ≈ Δ²/4 2-walks from each a land in X, then
  #coincident pairs at a ≥ P_a²/|X| − P_a, so Σ_{a∈X} dup(a) ≥ (Δ²/4)(Δ²/4 − |X|). This forces only |X| ≥ Δ²/4, not Δ²/2.
  So with |B(v)| ≈ 2Δ² it allows up to 8 clusters, not 2. (O4 has 6 types of size 3, but Δ = 4 is too small to tell us anything.)

## Step (iv): no leading-order contradiction is possible from counts of this kind
- It assumes (iii). Its covering identity "saturates with zero slack", and zero slack is exactly what the formal parameter set predicts.
- Key fact (pk_sym.py, exact symbolic): for the formal array {Δ, Δ−1, Δ−1; 1, 1, Δ/2} every intersection number is a nonnegative integer for all even Δ:
  p^3_12 = Δ/2, p^3_22 = Δ²/4, p^2_22 = (Δ−2)(Δ+1)/2, p^3_23 = 3Δ(Δ−2)/4, p^2_23 = Δ(Δ−1)/2, p^1_23 = (Δ−1)², p^3_33 = (Δ−2)(5Δ−2)/4,
  p^2_33 = 3(Δ−2)(Δ−1)/2, p^1_33 = (Δ−1)², p^0_33 = 2(Δ−1)², and so on. A distance-regular graph with this array would be a strong clique in L(G)^3 with
  (3/2)Δ³ − O(Δ²) edges. So any argument that only double counts pairs/edges by distance pattern from roots (all of Lemma S, the up-edge covering in (iv),
  per-root C4 counting) holds for this formal object and cannot prove (3/2 − c)Δ³.
- The "disconnected bipartite contradiction" needs exact containments (R(x_1) ⊇ B(x_2), and so on). In a near-extremal graph these hold only up to
  o(1)-fractions, and no quantitative version was given.

## What a proof of 3/2 − c must use (the repair direction)
The formal array is excluded only by (a) integrality of the eigenvalue multiplicities (fails for all even Δ ≤ 1000 except 4; drg_feas.py; this is not robust), and
(b) Krein: q^2_33 < 0 for Δ ≥ 8 (equivalently q^3_23 = (m_2/m_3)q^2_33 < 0, which is about −274 at Δ = 4096).
New quantitative check (krein_terms.py): sign(q^2_33) = sign(S), where S = Σ_h k_h u_3(h)² u_2(h). Its terms are ≈ (1, −√Δ/4, −√Δ/16, +√Δ/32),
and S/max|term| → about −1.12 (−1.019 at Δ = 1024, −1.122 at Δ = 2^20). So the Krein violation is first order inside this sum, not a cancellation effect.
It is the only first-order obstruction I found. It lives in the eigenspace θ_3 ≈ −Δ/2, whose multiplicity m_3 → 32 stays bounded.
Heuristic (first order, from Lemma S level counts): for every near-extremal root v, f_v(x) = (−1/2)^{d(v,x)} on the H-ball has Rayleigh quotient −Δ/2 + O(η)Δ.
So near-extremal graphs do carry many approximate −Δ/2 eigenvectors. The blocker for a robust Krein/absolute-bound argument is this: trace bounds
(tr A², tr A⁴ ≥ N(2Δ² − Δ)) only show that the eigenvalues ≤ −(1/2 − δ)Δ span dimension O(Δ/δ²), not O(1). The DRG value m_3 → 32 comes from exact
second-order trace identities, which an ε-perturbation (up to εΔ⁵ C4s in total) can destroy. So 4-cycle counting via trace/spectral bounds is
also blocked at present. Bounding the dimension of the approximate −Δ/2 eigenspace would be the real lemma needed.
(For reference: in that ideal case the vectors x ↦ E_3e_x would be about 3Δ² unit vectors in R^32 with pairwise inner products ≈ −1/2, 1/4, −1/8, which is impossible
for large Δ by spherical-code bounds. So "bounded eigenspace dimension + approximate Gram structure" would beat 3/2. Neither part is proved.)

## Re-check of Neon's 0.562Δ³ claim
Neon claimed: a ⌊Δ/2⌋-factor of the truncated Witt graph W (Δ = 15) has |E(H')| ≈ (253/450)Δ³ ≈ 0.562Δ³ with Δ(H') ≤ Δ/2.
Correction: 253/450 uses the fractional degree Δ/2 = 7.5. An actual ⌊Δ/2⌋ = 7-factor has 506·7/2 = 1771 = 0.5247Δ³ edges.
Exact check (approach2.py): W has a 7-factor (perfect matching plus three 2-factors of the 14-regular remainder). It is 7-regular, has 1771 edges, and is a clique in L(W)^3.
Neon's conclusion still holds with the corrected constant: 0.5247Δ³ > Δ³/2 with Δ(H') = 7 < Δ/2, so a black-box induction on (Δ_G, Δ_H) cannot give Δ³/2 for the halved sub-clique.
(An 8-factor would have 2024 = 0.5997Δ³ edges, but 8 > Δ/2. I did not check blow-ups.)

## Corrections after Neon E934-2 (each re-derived by hand)
(a) Step (i) factor: Def = (3/2)(jΔ'^2 − W_3) − Σlat + … and Σlat ≤ (jΔ'^2 − W_3)/2 give only jΔ'^2 − W_3 ≤ Def. Check on C5 (j = 2, Δ' = 1, W_3 = 0, lat_2 = 1): Def = 3 − 1 = 2, and
    jΔ'^2 − W_3 = 2 > 4/3. Also, Def(a) ≤ εΔ³ is proved only at roots of maximum H-degree, because the master inequality is audited and proved only there.
(b) Step (ii) holds at max-H-degree roots a via S6, not via (i). Let B = the balanced level-3 vertices of root a, with w(b) − m(b) ≤ 2ηj, where m(b) = |N_H(b) ∩ A_2| ≤ #up-neighbours.
    Then Σ_z (w(z) − 1)down_B(z) = Σ_{b∈B}(w(b) − up(b)) ≤ 2ηj|B| = O(η)Δ³, and Σ_z w(z)(Δ' − down_B(z)) ≤ (jΔ'^2 − W_3) + W(A_3∖B) = O(η + ε/η²)Δ³ (S1, S6).
    Use w ≤ 2(w − 1) for w ≥ 2 and take η = ε^{1/3}: Σ_{z: w(z)≥2} w(z) = O(ε^{1/3})Δ². So 2-walk coincidences at a are O(ε^{1/3})Δ², and |C2(a)| ≥ (1/4 − O(ε^{1/3}))Δ².
    My scale objection used only (i), which is too weak. The S6 route avoids it.
(c) Step (iii): my Cauchy–Schwarz missed the 2-walks x→u→x' through up-neighbours u ∈ N_2(v,S) (|N_2(v,S)| ≈ Δ²/2, Σ_u d_X(u) ≈ |X|Δ/2). Those give ≥ |X|²/2 − O(|X|Δ) walks
    inside X. The in-layer walks give |X|Δ²/4. There are ≤ |X|(|X| − 1) distinct target pairs, so Σ_{a∈X} coincidences(a) ≥ |X|(Δ²/4 − |X|/2) − O(|X|Δ), which is Neon's inequality.
    With (b): |X| ≥ (1/2 − O(ε^{1/3}))Δ². Since |B(v)| ≈ 2Δ², there are ≤ 4 clusters (two complementary pairs), not 2. Sanity check on O4: girth 6 forces |X| ≥ (Δ−1)(Δ−2)/2 = 3,
    and O4 has exactly 6 types of size 3, matching 4 + 4/(Δ−2) = 6. Averaging over a ∈ X needs no additivity of Def, because each root's coincidence bound is separate.
    Condition: Lemma S is needed at the roots a ∈ B(v), which have H-degree only (1 − O(η))Δ. Globalizing Lemma S to near-max-degree roots is UNPROVED.
(d) Step (iv): my refutation stands (Neon concedes). With 4 clusters, d(z_1, z_2) = 2 can be realised through the second pair, so the covering premise fails. No quantitative version exists.
    Scope nuance (accepted): p^k_ij feasibility rules out arguments that use only 2-point counts. Lemma S's type/S_v structure is 3-point information, so the formal-array barrier
    does not by itself kill set-system arguments over S_v. It does kill pure pair counting.
(e) Krein numbers confirmed. Exact limit S/max|term| → −9/8 (S = −(9/32)√Δ + O(1)). Neon disputes my "blocker" claim: for robust Krein a LARGE eigenspace dimension is fine.
    The real blockers are (1) an upper bound λ_2(A) < (1/4 − o(1))Δ (tr A⁴ cannot exclude O(1) positive eigenvalues of size Ω(Δ)), and (2) delocalization of the
    projection P, plus globalizing Lemma S. An O(1) dimension bound IS needed for the spherical-code route. Neon's 5-line route to m ≤ 48 + o(1):
    A² − ΔI = A_2^uniq + M', with M' row sums O(ε^{1/3})Δ² by (b); Schur test; ‖A_2^uniq u‖ ≥ (1/4 − o(1))Δ²; and Σ_i‖A_2^uniq u_i‖² ≤ ‖A_2^uniq‖_F² ≤ NΔ².
    I checked the linear algebra by hand. It needs (b) at EVERY vertex of a regular-ish core of size N = O(Δ²) that carries the eigenspace, i.e. globalization plus core extraction (unproved).
(f) Minor: "or blow-ups" in E934-1 §2 is wrong (a b-blow-up divides |E|/Δ³ by b). The 0.5247 correction is confirmed.

## Net status
- No bound below (3/2)Δ³ from approach 2.
- New conditional structure: near-extremal ⇒ (assuming Lemma S at near-max-degree roots) the level-3 types of each max-degree root
  form ≤ 4 clusters of size ≥ (1/2 − O(ε^{1/3}))Δ², and coincidences are O(ε^{1/3})Δ² at every max-degree root.
- Single common blocker for every repair route (cluster set-system, spectral m = O(1), robust Krein): GLOBALIZE Lemma S, i.e. prove the master inequality
  with deficit loss O(ηΔ³) at roots of H-degree (1 − η)Δ. After that the spectral route still needs λ_2 / delocalization or Gram-separation control.
