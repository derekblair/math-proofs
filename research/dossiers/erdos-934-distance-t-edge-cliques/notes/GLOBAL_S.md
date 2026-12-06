# #934: globalizing Lemma S to near-max-degree roots (Lemma S′) and degree stability (Lemma DS)
(DRAFT 2026-12-05. Lemma S′ is my derivation. The vertex-count form of Lemma DS and the cluster-repair constants are from the independent AI review neon/E934_3.md, which also found
three gaps in my first version; all are fixed below. I re-derived each of its steps. Exact audits are in gen_audit.py. Not peer reviewed.
These are routine extensions of the CCJK accounting in STABILITY.md.)

Notation as in STABILITY.md, but the root v is ARBITRARY with j = deg_H v ≥ 1. (j ≥ 1 is needed. For j = 0 the clique condition is vacuous; counterexample: G = O4, H = O4 − E(v),
66 > L(0) = 48. Found by E934-3.) Let J := Δ(H) ≥ j, and fix θ ∈ [0,1).
Redefine A* := {a ∈ A_t : w(a) ≥ (1−θ)j} and A' := A_t ∖ A*. For a ∈ A', put f'(a) := (3w/2 − m)/(J − m).

## Lemma S′ (generalized master inequality)
  |E(H)| ≤ L(j) − Def′ + Err, where
  Def′ := (3/2)(jΔ'^{t−1} − W_t) − Σ_m lat_m + δ′_q + δ′_e + δ′_*  ≥  (jΔ'^{t−1} − W_t) + δ′_q + δ′_e + δ′_*,
  δ′_q := Σ_{A'}(J − m − q)f′ ≥ 0,  δ′_e := Σ_{a_1a_2∈E_H(A')} Q⁺/(2(J−m)(J−n)) ≥ 0,  δ′_* := Σ_{A*}(3w/2 − J),
  Q⁺ := (2J−x−y)(x+y−j) + (x−y)² + y(x−m) + x(y−n) + 2(x−m)(y−n) ≥ 0,
  Err := Σ_{a_1a_2∈E_H(A')} (J−j)(2J−x−y)/(2(J−m)(J−n)) ≤ |E_H(A')|·(J−j)/(J−(1−θ)j)  (Err = 0 if j = J; the fraction is used only when J − j + θj > 0).
  If J ≤ (3/2)(1−θ)j, then δ′_* ≥ (3/2 − J/((1−θ)j))·W(A*) ≥ 0.
Proof.
- Classification F4 is unchanged except class (a). An endpoint at level ≥ t+1, or an R_t-endpoint, forces the other endpoint b to have |S(b)| = j,
  so w(b) ≥ j ≥ (1−θ)j and b ∈ A*. The R-count, the consecutive and lateral classes, F1 and F3 do not use the degree of v. The R-term still gives (Δ − j)Σ_{m≥1}Δ'^m.
- Class (a): at most J|A*| = (3/2)W(A*) − δ′_*.
- On A': w < (1−θ)j ≤ j, m ≤ w (each H-up-neighbour gives a path), q ≤ J − m (degree), x + y ≥ j (F2 + clique condition). So J − m > 0 and f′ ≥ 0.
- Identity (sympy-checked; asserted edge by edge in gen_audit.py): 2(J−m)(J−n)(f′_1 + f′_2 − 1) = Q⁺ − (2J−x−y)(J−j).
  Hence |E_H(A')| = Σ_{A'} q f′ − δ′_e + Err exactly, and m + q f′ = (3/2)w − (J−m−q)f′. Then Σ_{A'}m + |E_H(A')| = (3/2)W(A') − δ′_q − δ′_e + Err.
- The rest is word for word the proof of the master inequality (F3 for W_t, and Σlat ≤ (jΔ'^{t−1} − W_t)/2 for the lower bound on Def′).
- Err bound: J − m ≥ J − x, so each term is ≤ (J−j)(1/(J−x) + 1/(J−y))/2 ≤ (J−j)/(J − (1−θ)j). ∎
For j = J and θ = 0 this is exactly the old master inequality (Err = 0, f′ = f, Q⁺ = Q̂).

## Corollary S′(ζ): Lemma S at every root of H-degree ≥ (1−ζ)Δ(H)
Assume |E(H)| ≥ (3/2 − ε)Δ^t, j ≥ (1−ζ)J with 0 < ζ ≤ 1/20, and take θ = √ζ. Then (1−θ)(1−ζ) ≥ 0.737 > 2/3, so δ′_* ≥ 0.143·W(A*).
Also J − (1−θ)j ≥ θJ, so Err ≤ |E_H(A')|·√ζ ≤ (3/2)√ζΔ^t (using |E_H(A')| ≤ |E(H)| ≤ (3/2)Δ^t, from CCJK).
With L(Δ) ≤ (3/2)Δ^t and L(Δ) − L(j) = (Δ−j)(Δ'^{t−1}/2 + 1):
  (S1′) (Δ−j)(Δ'^{t−1}/2 + 1) + (jΔ'^{t−1} − W_t) + δ′_q + δ′_e + δ′_* ≤ ε′Δ^t,  where ε′ := ε + (3/2)√ζ.
  Consequences: W(A*) ≤ 7ε′Δ^t; (S2′) Σ_{A'}(J−m−q)w ≤ 2Jε′Δ^t (since f′ ≥ w/(2J)); (S3′) Σ Q⁺ ≤ 2J²ε′Δ^t, and Q⁺ ≥ Q (the j-form of S3), since J ≥ j.
  (S4′, Lemma O′) |E(H)| ≤ |T_{t,Δ}| + |E_H(A')| + (J/((1−θ)j) − 1)W(A*), so |E_H(A')| ≥ (1/2 − ε − 2.5ε′)Δ^t.
  (S5′/S6′) The proofs of S5/S6 go through with j² replaced by J² ≤ j²/(1−ζ)² in the Q-threshold count. In branch 2, q ≤ J − m ≤ (2η + 1.06ζ)j.
  So: #unbalanced ≤ 2.3ε′Δ^t/η² + (2.5η + 1.4ζ)jΔ'^{t−1}, and W(A_t∖B) = O(η + ζ + ε′/η²)Δ^t.
  (Constants: hand-derived, not separately machine-audited. The audit checks S′ itself and all its deficit signs.)

## Lemma DS (degree stability). Vertex-count version proved; the proof is Neon's (E934-3 §2C), re-derived step by step by me.
Setting: |E(H)| ≥ (3/2 − ε)Δ^t with ε ≤ 1/60, t ≥ 2, v a max-H-degree root (j = J), V(H) = non-isolated vertices of H.
1. Near-extremality forces large Δ: εΔ^t ≥ (3/2)Δ^t − L(Δ) ≥ (1/2)Δ(Δ^{t−1} − Δ'^{t−1}) ≥ Δ^{t−1}/2, so Δ ≥ 1/(2ε).
2. Σ_{a∈A'}(w(a) − m(a)) ≤ 8δ_q + 16δ_e ≤ 16εΔ^t. Per edge, Q̂/(2(j−m)(j−n)) ≥ (x−m)/(8(j−m)): if y ≥ j/4 use y(x−m), otherwise use (x−y)² > j²/4.
   Also f(a) ≥ (x−m)/(j−m). Summing over a's q incident A'-edges and its (j−m−q) slack gives ≥ (x−m)/8. [Audited exactly at max roots in gen_audit.py.]
3. Core C_0 := A_{≤t−1} ∪ {a ∈ A' : w(a) ≥ j/4}. From S1: |E(H) ∖ E_H(C_0)| ≤ 20εΔ^t, and Σ_{x∈C_0}(Δ − deg_H x) ≤ 44εΔ^t.
   For level t−1: Σ_{A'}m ≥ W_t − W(A*) − 16εΔ^t ≥ jΔ'^{t−1} − 19εΔ^t and j|A_{t−1}| ≤ jΔ'^{t−1} + 2εΔ^t, so Σ_{A_{t−1}}(j − deg_H) ≤ 21εΔ^t.
   Hence the cut satisfies |E_G(C_0, C̄_0)| ≤ 64εΔ^t.
4. For u ∈ V(H) ∖ C_0 with an H-edge uy: at most Δ^t G-edges touch B_{t−1}(y), so ≥ (1/2 − 21ε)Δ^t edges of E_H(C_0) meet B_{t−1}(u). So |B_{t−1}(u) ∩ C_0| ≥ (1/2 − 21ε)Δ^{t−1}.
5. Each close pair (u, x) ∈ (V(H)∖C_0) × C_0 crosses a cut edge, so |V(H) ∖ C_0|(1/2 − 21ε)Δ^{t−1} ≤ 64εΔ^t · Σ_k 4Δ^{t−2} and |V(H) ∖ C_0| = O(tε)Δ^{t−1}.
6. **#{x ∈ V(H) : deg_H x < (1−ζ)Δ} ≤ (44ε/ζ + O(tε))Δ^{t−1}.** Also all but O(ε/ζ)Δ^t H-edges have both endpoints of H-degree ≥ (1−ζ)Δ.
(My first version had only the edge-weighted form, a wrong constant (4.5 should be 5), and an edge claim that left out the class-(e) edges. It also wrongly said the vertex-count form was out of reach. All superseded.)

## Theorem G (globalization)
For ε-near-extremal H (ε ≤ 1/60) and 0 < ζ ≤ 1/20:
- all but (44ε/ζ + O(tε))Δ^{t−1} vertices of H (out of (3 + o(1))Δ^{t−1}) have H-degree ≥ (1−ζ)Δ ≥ (1−ζ)Δ(H);
- at every such vertex, taken as root, Lemma S holds (S1′–S6′) with ε′ = ε + 1.5√ζ.
With ζ = ε^{2/3}: an O(ε^{1/3}) fraction of exceptional vertices, and ε′ = O(ε^{1/3}). This removes the "max-degree roots only" condition everywhere it was used
(E934-2's coincidence bound (b) now holds at all good roots, with O(ε^{1/9})Δ²).

## Type drift in the cluster lemma (caveat; repair by E934-3, AUDITED 2026-12-05: verified by hand with the restricted-U detail, SPECTRAL.md §1; cluster_audit.py 2,020 exact checks, no violation)
Step (iii) of the APPROACH2 cluster lemma used X = {x : |S(x)△S(c)| ≤ 4ηj}. But in-layer 2-walks move the type by up to 4ηj, so X is not closed under them and
Σ_{a∈X}coinc(a) ≥ |X|(Δ²/4 − |X|/2) is not justified as written.
Repair (E934-3): take centres c only in the good set B_good (good degree, and (1/4 − o(1))Δ² balanced 2-walks), initial radius r = 0, and nested balls Y_m of radius 4mηj,
intersected with B_good at each step. Then |Y_m| ≥ Δ²/4 + |Y_{m−1} ∩ B_good|/2 − o(Δ²) iterates to |Y_k| ≥ (1/2 − 2^{−k−1} − o(1))Δ², provided kη → 0.
With k = 3: every good centre has ≥ (7/16 − o(1))Δ² vertices within type-distance 12ηj. So a maximal 24ηj-separated set of good centres has ≤ 4 elements
(5 · 7/16 > 2 ≥ |B(v)|/Δ²), and B_good is covered by ≤ 4 type-balls of radius 24ηj. No bound below 3/2 follows from this.
Detail added in the audit: the up-walk Cauchy–Schwarz must count only up-neighbours in N_2(v, S(c)) (unions of the drifting origins S(a) need not be small). Each good a keeps ≥ (1/2 − O(mη) − o(1))j such up-edges, hence the kη → 0 requirement.

## Audits
gen_audit.py (exact Fractions) checks, at EVERY root (not only max-degree roots) and θ ∈ {0, 1/10, 1/4}: the classification, the generalized identity edge by edge,
Q⁺ ≥ 0, x + y ≥ j, δ′_q ≥ 0, δ′_* ≥ 0 when J ≤ (3/2)(1−θ)j, the Err bound, and |E(H)| ≤ L(j) − Def′ + Err.
Instances: O4, PG(2,2), PG(2,3) (all roots, slack min 0), random G (n ≤ 22, Δ ≤ 6, t ∈ {2,3,4}) with greedy cliques and random edge deletions,
and O4/PG with 5–40% of H deleted (genuine degree deficits), plus the Witt graph with 90% of H (24 root audits).
Seeds 1–7: 160,701 random root audits, 92,325 of them with j < J (all roots with j ≥ 1), plus the Σ(w−m) ≤ 8δ_q + 16δ_e check at max roots (seed 7). NO VIOLATION (gen_audit.log).
