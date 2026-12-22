import MathProofs.StrongCliqueBound.KGen.Defs

/-!
  #6 `KGLow.Step5Bipartite_Sharp`: Sharp Step-5 Bipartite Cut (`≤ k - 2`) via the alternating
  `2k`-cycle `(u, a_0, b_0, v, b_1, a_1, ..., b_{k-2}, a_{k-2})` (`PROOF_R1.md` §5.1, Lemma 5.1).
-/

namespace KGLow

open SimpleGraph

section

private def pairAlt {V : Type*} (a b : ℕ → V) : ℕ → List V
  | 0 => []
  | n + 1 => pairAlt a b n ++ [b (n + 1), a (n + 1)]

private lemma pairAlt_length {V : Type*} (a b : ℕ → V) : ∀ n, (pairAlt a b n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [pairAlt, pairAlt_length a b n]; omega

private lemma mem_pairAlt_iff {V : Type*} (a b : ℕ → V) :
    ∀ n z, z ∈ pairAlt a b n ↔ ∃ i < n, z = b (i + 1) ∨ z = a (i + 1)
  | 0, z => by simp [pairAlt]
  | n + 1, z => by
    simp only [pairAlt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      mem_pairAlt_iff a b n z]
    constructor
    · rintro (⟨i, hi, h⟩ | rfl | rfl)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, Nat.lt_succ_self n, Or.inl rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, Or.inr rfl⟩
    · rintro ⟨i, hi, h⟩
      by_cases hil : i < n
      · exact Or.inl ⟨i, hil, h⟩
      · have hie : i = n := by omega
        subst hie; exact Or.inr h

private lemma pairAlt_nodup {V : Type*} {a b : ℕ → V} {m : ℕ}
    (ha : ∀ i ≤ m, ∀ j ≤ m, a i = a j → i = j)
    (hb : ∀ i ≤ m, ∀ j ≤ m, b i = b j → i = j)
    (hab : ∀ i ≤ m, ∀ j ≤ m, a i ≠ b j) :
    ∀ n ≤ m, (pairAlt a b n).Nodup
  | 0, _ => List.nodup_nil
  | n + 1, hn => by
    have hprev := pairAlt_nodup ha hb hab n (by omega)
    rw [pairAlt, List.nodup_append]
    refine ⟨hprev, ?_, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton]
      exact (hab (n + 1) hn (n + 1) hn).symm
    · rw [← hEq] at hz₂
      rw [mem_pairAlt_iff] at hz₁
      rcases hz₁ with ⟨i, hi, h1 | h1⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₂
      · rcases hz₂ with rfl | rfl
        · have := hb (i + 1) (by omega) (n + 1) hn h1.symm; omega
        · exact hab (n + 1) hn (i + 1) (by omega) h1
      · rcases hz₂ with rfl | rfl
        · exact hab (i + 1) (by omega) (n + 1) hn h1.symm
        · have := ha (i + 1) (by omega) (n + 1) hn h1.symm; omega

private lemma cons_pairAlt_chain {V : Type*} (G : SimpleGraph V) (y : V) (a b : ℕ → V) {m : ℕ}
    (hyb : ∀ i ≤ m, G.Adj y (b i)) (hab : ∀ i ≤ m, ∀ j ≤ m, G.Adj (a i) (b j)) :
    ∀ n, 1 ≤ n → n ≤ m →
      (y :: pairAlt a b n).IsChain G.Adj ∧
        ((y :: pairAlt a b n).getLast (List.cons_ne_nil _ _) = a n)
  | 0, h1, _ => by omega
  | 1, _, hm => by
    have h1 : G.Adj y (b 1) := hyb 1 hm
    have h2 : G.Adj (b 1) (a 1) := (hab 1 hm 1 hm).symm
    simp only [pairAlt, List.nil_append]
    refine ⟨List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.isChain_singleton _)), rfl⟩
  | n + 2, _, hm => by
    have ih := cons_pairAlt_chain G y a b hyb hab (n + 1) (by omega) (by omega)
    have hne : y :: pairAlt a b (n + 1) ≠ [] := List.cons_ne_nil _ _
    have hlast_adj : G.Adj ((y :: pairAlt a b (n + 1)).getLast hne) (b (n + 2)) := by
      rw [ih.2]; exact hab (n + 1) (by omega) (n + 2) hm
    have hba : G.Adj (b (n + 2)) (a (n + 2)) := (hab (n + 2) hm (n + 2) hm).symm
    have htail : [b (n + 2), a (n + 2)].IsChain G.Adj :=
      List.IsChain.cons_cons hba (List.isChain_singleton _)
    have hfull : ((y :: pairAlt a b (n + 1)) ++ [b (n + 2), a (n + 2)]).IsChain G.Adj :=
      ih.1.append htail fun u hu v hv => by
        rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hu
        rw [List.head?_cons, Option.mem_some_iff] at hv
        subst hu; subst hv; exact hlast_adj
    have hpair : y :: pairAlt a b (n + 2) = (y :: pairAlt a b (n + 1)) ++ [b (n + 2), a (n + 2)] := rfl
    refine ⟨hpair.symm ▸ hfull, ?_⟩
    have hne2 : [b (n + 2), a (n + 2)] ≠ [] := List.cons_ne_nil _ _
    have hgl : ((y :: pairAlt a b (n + 1)) ++ [b (n + 2), a (n + 2)]).getLast
        (List.append_ne_nil_of_right_ne_nil _ hne2) = [b (n + 2), a (n + 2)].getLast hne2 :=
      List.getLast_append_right hne2
    exact (List.getLast_congr (List.cons_ne_nil _ _) (List.append_ne_nil_of_right_ne_nil _ hne2) hpair).trans hgl

/-- A complete bipartite subgraph between `(k - 1)`-sets `A, B` avoiding non-adjacent endpoints
`x, y` whose neighborhoods cover `A` (from `x`) and `B` (from `y`) contains a `C_{2k}` (`k ≥ 3`). -/
theorem complete_bipartite_bridge_isCycle_two_mul {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {k : ℕ} (hk : 3 ≤ k)
    {x y : V} (hxy : x ≠ y)
    (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B)
    (hdisj : Disjoint A B) (hA : k - 1 ≤ A.card) (hB : k - 1 ≤ B.card)
    (hx_adj : ∀ a ∈ A, G.Adj x a) (hy_adj : ∀ b ∈ B, G.Adj y b)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  classical
  obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq hB
  refine Trunc.induction_on (Fintype.truncEquivFin A') fun eA => ?_
  refine Trunc.induction_on (Fintype.truncEquivFin B') fun eB => ?_
  have hk1 : 0 < k - 1 := by omega
  let a : ℕ → V := fun i =>
    if hi : i < k - 1 then (eA.symm ⟨i, by rw [Fintype.card_coe, hA'_card]; exact hi⟩).1
    else (eA.symm ⟨0, by rw [Fintype.card_coe, hA'_card]; exact hk1⟩).1
  let b : ℕ → V := fun i =>
    if hi : i < k - 1 then (eB.symm ⟨i, by rw [Fintype.card_coe, hB'_card]; exact hi⟩).1
    else (eB.symm ⟨0, by rw [Fintype.card_coe, hB'_card]; exact hk1⟩).1
  have ha_mem : ∀ i ≤ k - 2, a i ∈ A := fun i hi => by
    dsimp [a]; rw [dite_eq_left (by omega)]; exact hA'_sub (eA.symm _).2
  have hb_mem : ∀ i ≤ k - 2, b i ∈ B := fun i hi => by
    dsimp [b]; rw [dite_eq_left (by omega)]; exact hB'_sub (eB.symm _).2
  have ha_inj : ∀ i ≤ k - 2, ∀ j ≤ k - 2, a i = a j → i = j := fun i hi j hj h => by
    dsimp [a] at h; rw [dite_eq_left (by omega), dite_eq_left (by omega)] at h
    simpa [Fin.ext_iff] using eA.symm.injective (Subtype.ext h)
  have hb_inj : ∀ i ≤ k - 2, ∀ j ≤ k - 2, b i = b j → i = j := fun i hi j hj h => by
    dsimp [b] at h; rw [dite_eq_left (by omega), dite_eq_left (by omega)] at h
    simpa [Fin.ext_iff] using eB.symm.injective (Subtype.ext h)
  have hab_ne : ∀ i ≤ k - 2, ∀ j ≤ k - 2, a i ≠ b j := fun i hi j hj h =>
    Finset.disjoint_left.mp hdisj (ha_mem i hi) (h ▸ hb_mem j hj)
  let L : List V := x :: a 0 :: b 0 :: y :: pairAlt a b (k - 2)
  have hlen : L.length = 2 * k := by simp [L, pairAlt_length]; omega
  have h3 : 3 ≤ L.length := by rw [hlen]; omega
  have htail_nd : (pairAlt a b (k - 2)).Nodup := pairAlt_nodup ha_inj hb_inj hab_ne (k - 2) le_rfl
  have hn_x : x ∉ pairAlt a b (k - 2) := fun h => by
    rw [mem_pairAlt_iff] at h; rcases h with ⟨i, hi, rfl | rfl⟩
    · exact hxB (hb_mem (i + 1) (by omega))
    · exact hxA (ha_mem (i + 1) (by omega))
  have hn_y : y ∉ pairAlt a b (k - 2) := fun h => by
    rw [mem_pairAlt_iff] at h; rcases h with ⟨i, hi, rfl | rfl⟩
    · exact hyB (hb_mem (i + 1) (by omega))
    · exact hyA (ha_mem (i + 1) (by omega))
  have hn_a0 : a 0 ∉ pairAlt a b (k - 2) := fun h => by
    rw [mem_pairAlt_iff] at h; rcases h with ⟨i, hi, h1 | h1⟩
    · exact hab_ne 0 (by omega) (i + 1) (by omega) h1
    · have := ha_inj 0 (by omega) (i + 1) (by omega) h1; omega
  have hn_b0 : b 0 ∉ pairAlt a b (k - 2) := fun h => by
    rw [mem_pairAlt_iff] at h; rcases h with ⟨i, hi, h1 | h1⟩
    · have := hb_inj 0 (by omega) (i + 1) (by omega) h1; omega
    · exact hab_ne (i + 1) (by omega) 0 (by omega) h1.symm
  have hnd : L.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨hn_y, htail_nd⟩⟩⟩⟩
    · simp only [List.mem_cons] at h
      rcases h with rfl | rfl | rfl | h
      · exact hxA (ha_mem 0 (by omega))
      · exact hxB (hb_mem 0 (by omega))
      · exact hxy rfl
      · exact hn_x h
    · simp only [List.mem_cons] at h
      rcases h with h1 | rfl | h
      · exact hab_ne 0 (by omega) 0 (by omega) h1
      · exact hyA (ha_mem 0 (by omega))
      · exact hn_a0 h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact hyB (hb_mem 0 (by omega))
      · exact hn_b0 h
  have hcp := cons_pairAlt_chain G y a b (fun i hi => hy_adj _ (hb_mem i hi))
    (fun i hi j hj => hadj _ (ha_mem i hi) _ (hb_mem j hj)) (k - 2) (by omega) le_rfl
  have hch : L.IsChain G.Adj :=
    List.IsChain.cons_cons (hx_adj _ (ha_mem 0 (by omega)))
      (List.IsChain.cons_cons (hadj _ (ha_mem 0 (by omega)) _ (hb_mem 0 (by omega)))
        (List.IsChain.cons_cons (hy_adj _ (hb_mem 0 (by omega))).symm hcp.1))
  have hneL : L ≠ [] := List.cons_ne_nil _ _
  have hclose : G.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = a (k - 2) := by
      simp only [L, List.getLast_cons (List.cons_ne_nil _ _)]; exact hcp.2
    rw [hlast]; exact (hx_adj _ (ha_mem (k - 2) le_rfl)).symm
  obtain ⟨u, p, hp, hplen⟩ := CCKP43.list_to_isCycle L h3 hnd hch hclose
  exact ⟨u, p, hp, hplen.trans hlen⟩

/-- **Lemma 5.1 (`Step5Bipartite_Sharp`):** sharp bipartite private-cut bound `≤ k - 2` (`k ≥ 3`). -/
theorem strongClique_bipartite_cut_le_sharp {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hC2k : KGen.IsC2kFree G k)
    (hC : CCKP43.IsStrongCliqueSet G C)
    {x y : V} (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    {A_x A_y : Finset V}
    (hx_not_Ax : x ∉ A_x) (hy_not_Ay : y ∉ A_y)
    (hx_not_Ay : x ∉ A_y) (hy_not_Ax : y ∉ A_x)
    (hAx : ∀ a ∈ A_x, s(x, a) ∈ C)
    (hAy : ∀ b ∈ A_y, s(y, b) ∈ C) :
    (A_x.filter (fun a => ¬ G.Adj y a)).card ≤ k - 2 ∨
    (A_y.filter (fun b => ¬ G.Adj x b)).card ≤ k - 2 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hSx, hSy⟩
  let S_x := A_x.filter (fun a => ¬ G.Adj y a)
  let S_y := A_y.filter (fun b => ¬ G.Adj x b)
  have hSx' : k - 1 ≤ S_x.card := by dsimp [S_x]; omega
  have hSy' : k - 1 ≤ S_y.card := by dsimp [S_y]; omega
  have hdisj : Disjoint S_x S_y := by
    rw [Finset.disjoint_left]
    intro a haS haSy
    exact (Finset.mem_filter.mp haS).2 (G.mem_edgeSet.mp (hC.1 _ (hAy a (Finset.mem_filter.mp haSy).1)))
  have hadj : ∀ a ∈ S_x, ∀ b ∈ S_y, G.Adj a b := by
    intro a haS b hbS
    have ha_Ax := (Finset.mem_filter.mp haS).1
    have ha_nadj := (Finset.mem_filter.mp haS).2
    have hb_Ay := (Finset.mem_filter.mp hbS).1
    have hb_nadj := (Finset.mem_filter.mp hbS).2
    have hab_ne : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj haS (heq ▸ hbS)
    obtain ⟨u, v, hu, hv, huv⟩ := hC.2 s(x, a) (hAx a ha_Ax) s(y, b) (hAy b hb_Ay)
    rcases Sym2.mem_iff.mp hu with hux | hua <;>
    rcases Sym2.mem_iff.mp hv with hvy | hvb
    · rw [hux, hvy] at huv; rcases huv with h | h; exact absurd h hxy_ne; exact absurd h hxy_nadj
    · rw [hux, hvb] at huv; rcases huv with h | h; exact absurd (h ▸ hb_Ay) hx_not_Ay; exact absurd h hb_nadj
    · rw [hua, hvy] at huv; rcases huv with h | h; exact absurd (h ▸ ha_Ax) hy_not_Ax; exact absurd h.symm ha_nadj
    · rw [hua, hvb] at huv; rcases huv with h | h; exact absurd h hab_ne; exact h
  have hxS : ∀ a ∈ S_x, G.Adj x a := fun a ha => G.mem_edgeSet.mp (hC.1 _ (hAx a (Finset.mem_filter.mp ha).1))
  have hyS : ∀ b ∈ S_y, G.Adj y b := fun b hb => G.mem_edgeSet.mp (hC.1 _ (hAy b (Finset.mem_filter.mp hb).1))
  obtain ⟨u, p, hp, hlen⟩ := complete_bipartite_bridge_isCycle_two_mul hk hxy_ne
    (fun h => hx_not_Ax (Finset.mem_filter.mp h).1)
    (fun h => hy_not_Ax (Finset.mem_filter.mp h).1)
    (fun h => hx_not_Ay (Finset.mem_filter.mp h).1)
    (fun h => hy_not_Ay (Finset.mem_filter.mp h).1)
    hdisj hSx' hSy' hxS hyS hadj
  exact hC2k ⟨u, p, hp, hlen⟩

/-- Sharp common-neighbor bound for non-adjacent vertices `x, y ∈ U` in a `C_{2k}`-free graph:
`|S_x^{ext} ∩ S_y^{ext}| ≥ min(|N_x^{ext}|, |N_y^{ext}|) - (k - 2)`. -/
theorem common_neighbors_ge_of_nonadj_sharp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hC2k : KGen.IsC2kFree G k)
    (hC : CCKP43.IsStrongCliqueSet G C)
    {U A_x A_y : Finset V}
    {x y : V} (hxU : x ∈ U) (hyU : y ∈ U) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hAxU : Disjoint A_x U) (hAyU : Disjoint A_y U)
    (hAx : ∀ a ∈ A_x, s(x, a) ∈ C) (hAy : ∀ b ∈ A_y, s(y, b) ∈ C) :
    min A_x.card A_y.card ≤ ((G.neighborFinset x ∩ G.neighborFinset y) \ U).card + (k - 2) := by
  have hxAx : x ∉ A_x := Finset.disjoint_right.mp hAxU hxU
  have hyAy : y ∉ A_y := Finset.disjoint_right.mp hAyU hyU
  have hxAy : x ∉ A_y := Finset.disjoint_right.mp hAyU hxU
  have hyAx : y ∉ A_x := Finset.disjoint_right.mp hAxU hyU
  rcases strongClique_bipartite_cut_le_sharp hk hC2k hC hxy_ne hxy_nadj hxAx hyAy hxAy hyAx hAx hAy
    with hcut | hcut
  · have hsub : A_x.filter (G.Adj y) ⊆ (G.neighborFinset x ∩ G.neighborFinset y) \ U := fun a ha => by
      obtain ⟨ha_Ax, ha_ya⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (G.mem_edgeSet.mp (hC.1 _ (hAx a ha_Ax))),
         (G.mem_neighborFinset _ _).mpr ha_ya⟩, Finset.disjoint_left.mp hAxU ha_Ax⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := A_x) (p := G.Adj y)
    have hcard := Finset.card_le_card hsub
    exact (min_le_left _ _).trans (by omega)
  · have hsub : A_y.filter (G.Adj x) ⊆ (G.neighborFinset x ∩ G.neighborFinset y) \ U := fun b hb => by
      obtain ⟨hb_Ay, hb_xb⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hb_xb,
         (G.mem_neighborFinset _ _).mpr (G.mem_edgeSet.mp (hC.1 _ (hAy b hb_Ay)))⟩,
        Finset.disjoint_left.mp hAyU hb_Ay⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := A_y) (p := G.Adj x)
    have hcard := Finset.card_le_card hsub
    exact (min_le_right _ _).trans (by omega)

end

end KGLow
