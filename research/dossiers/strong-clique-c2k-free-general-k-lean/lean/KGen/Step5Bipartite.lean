module

public import KGen.Defs
public import KGen.CCKP43M.Defs_B

/-!
  #20 `KGen.Step5Bipartite`: Step 5 of Theorem A1.

  1. `complete_bipartite_isCycle_two_mul`: a complete `K_{k, k}` bipartite subgraph (`k ≥ 3`)
     produces a `C_{2k}` walk cycle via `CCKP43M.list_to_isCycle`.
  2. `strongClique_bipartite_cut_le`: in a `C_{2k}`-free graph, for any strong clique `C` and any
     non-adjacent pair `(x, y)` with edge-neighborhoods `A_x, A_y` avoiding `{y, x}`, one of the
     cut-filtered sets has size `≤ k - 1`.
  3. `common_neighbors_ge_of_nonadj`: if `|A_x|, |A_y| ≥ 2 * k - 1` (`A_x, A_y` disjoint from
     `U ∋ x, y`) and `¬ G.Adj x y`, then `x` and `y` share at least `k` common `G`-neighbors in
     `V \ U`.
-/

namespace KGen

open SimpleGraph

@[expose] public section

private def altZip {V : Type*} (a b : ℕ → V) : ℕ → List V
  | 0 => []
  | m + 1 => a m :: b m :: altZip a b m

private lemma altZip_length {V : Type*} (a b : ℕ → V) :
    ∀ m : ℕ, (altZip a b m).length = 2 * m
  | 0 => rfl
  | m + 1 => by simp [altZip, altZip_length a b m]; omega

private lemma mem_altZip {V : Type*} (a b : ℕ → V) :
    ∀ {m : ℕ} {x : V}, x ∈ altZip a b m → ∃ j < m, x = a j ∨ x = b j
  | 0, _, hx => by simp [altZip] at hx
  | m + 1, x, hx => by
    simp only [altZip, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
    · exact ⟨m, Nat.lt_succ_self m, Or.inr rfl⟩
    · obtain ⟨j, hj, h⟩ := mem_altZip a b hx'
      exact ⟨j, Nat.lt_succ_of_lt hj, h⟩

private lemma altZip_head {V : Type*} (a b : ℕ → V) (m : ℕ)
    (h : altZip a b (m + 1) ≠ []) :
    (altZip a b (m + 1)).head h = a m := rfl

private lemma altZip_getLast {V : Type*} (a b : ℕ → V) :
    ∀ (m : ℕ) (h : altZip a b (m + 1) ≠ []),
      (altZip a b (m + 1)).getLast h = b 0
  | 0, _ => rfl
  | m + 1, _ => by
    have hne : altZip a b (m + 1) ≠ [] := by simp [altZip]
    have h1 : (a (m + 1) :: b (m + 1) :: altZip a b (m + 1)).getLast
        (List.cons_ne_nil _ _) =
        (b (m + 1) :: altZip a b (m + 1)).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil _ _)
    have h2 : (b (m + 1) :: altZip a b (m + 1)).getLast (List.cons_ne_nil _ _) =
        (altZip a b (m + 1)).getLast hne :=
      List.getLast_cons hne
    change (a (m + 1) :: b (m + 1) :: altZip a b (m + 1)).getLast _ = b 0
    rw [h1, h2]
    exact altZip_getLast a b m hne

private lemma altZip_nodup {V : Type*} (a b : ℕ → V) (k : ℕ)
    (ha_inj : ∀ i < k, ∀ j < k, a i = a j → i = j)
    (hb_inj : ∀ i < k, ∀ j < k, b i = b j → i = j)
    (hab_ne : ∀ i < k, ∀ j < k, a i ≠ b j) :
    ∀ m ≤ k, (altZip a b m).Nodup
  | 0, _ => .nil
  | m + 1, hm => by
    have ih := altZip_nodup a b k ha_inj hb_inj hab_ne m (Nat.le_of_succ_le hm)
    have hm_lt : m < k := hm
    have ha_not : a m ∉ altZip a b m := by
      intro hmem
      obtain ⟨j, hj, h | h⟩ := mem_altZip a b hmem
      · exact Nat.ne_of_lt hj (ha_inj j (Nat.lt_trans hj hm_lt) m hm_lt h.symm)
      · exact hab_ne m hm_lt j (Nat.lt_trans hj hm_lt) h
    have hb_not : b m ∉ altZip a b m := by
      intro hmem
      obtain ⟨j, hj, h | h⟩ := mem_altZip a b hmem
      · exact (hab_ne j (Nat.lt_trans hj hm_lt) m hm_lt) h.symm
      · exact Nat.ne_of_lt hj (hb_inj j (Nat.lt_trans hj hm_lt) m hm_lt h.symm)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hb_not, ih⟩⟩
    simp only [List.mem_cons, not_or]
    exact ⟨hab_ne m hm_lt m hm_lt, ha_not⟩

private lemma altZip_isChain {V : Type*} (G : SimpleGraph V) (a b : ℕ → V) (k : ℕ)
    (hadj : ∀ i < k, ∀ j < k, G.Adj (a i) (b j)) :
    ∀ m ≤ k, (altZip a b m).IsChain G.Adj
  | 0, _ => .nil
  | 1, hm => by
    have h0 : 0 < k := hm
    exact List.isChain_cons_cons.mpr ⟨hadj 0 h0 0 h0, .singleton _⟩
  | m + 2, hm => by
    have hm1 : m + 1 < k := hm
    have hm0 : m < k := Nat.lt_of_succ_lt hm1
    have ih := altZip_isChain G a b k hadj (m + 1) (Nat.le_of_succ_le hm)
    refine List.isChain_cons_cons.mpr ⟨hadj (m + 1) hm1 (m + 1) hm1, ?_⟩
    refine List.isChain_cons.mpr ⟨?_, ih⟩
    intro c hc
    rw [List.head?_eq_some_head (show altZip a b (m + 1) ≠ [] by simp [altZip])] at hc
    simp only [Option.mem_some_iff] at hc
    rw [← hc, altZip_head]
    exact (hadj m hm0 (m + 1) hm1).symm

/-- A complete bipartite subgraph `K_{k, k}` (`k ≥ 3`) yields a cycle of length `2 * k`. -/
theorem complete_bipartite_isCycle_two_mul {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {k : ℕ} (hk : 3 ≤ k)
    (hdisj : Disjoint A B) (hA : k ≤ A.card) (hB : k ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  classical
  obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq hB
  refine Trunc.induction_on (Fintype.truncEquivFin A') fun eA => ?_
  refine Trunc.induction_on (Fintype.truncEquivFin B') fun eB => ?_
  have hk_pos : 0 < k := by omega
  let a : ℕ → V := fun i =>
    if hi : i < k then (eA.symm ⟨i, by rw [Fintype.card_coe, hA'_card]; exact hi⟩).1
    else (eA.symm ⟨0, by rw [Fintype.card_coe, hA'_card]; exact hk_pos⟩).1
  let b : ℕ → V := fun i =>
    if hi : i < k then (eB.symm ⟨i, by rw [Fintype.card_coe, hB'_card]; exact hi⟩).1
    else (eB.symm ⟨0, by rw [Fintype.card_coe, hB'_card]; exact hk_pos⟩).1
  have ha_mem : ∀ i < k, a i ∈ A := fun i hi => by
    dsimp [a]; rw [dif_pos hi]
    exact hA'_sub (eA.symm _).2
  have hb_mem : ∀ i < k, b i ∈ B := fun i hi => by
    dsimp [b]; rw [dif_pos hi]
    exact hB'_sub (eB.symm _).2
  have ha_inj : ∀ i < k, ∀ j < k, a i = a j → i = j := fun i hi j hj heq => by
    dsimp [a] at heq
    rw [dif_pos hi, dif_pos hj] at heq
    have hinj := eA.symm.injective (Subtype.ext heq)
    simpa [Fin.ext_iff] using hinj
  have hb_inj : ∀ i < k, ∀ j < k, b i = b j → i = j := fun i hi j hj heq => by
    dsimp [b] at heq
    rw [dif_pos hi, dif_pos hj] at heq
    have hinj := eB.symm.injective (Subtype.ext heq)
    simpa [Fin.ext_iff] using hinj
  have hab_ne : ∀ i < k, ∀ j < k, a i ≠ b j := fun i hi j hj heq =>
    Finset.disjoint_left.mp hdisj (ha_mem i hi) (heq ▸ hb_mem j hj)
  have hadj_idx : ∀ i < k, ∀ j < k, G.Adj (a i) (b j) := fun i hi j hj =>
    hadj (a i) (ha_mem i hi) (b j) (hb_mem j hj)
  let L := altZip a b k
  have hlen : L.length = 2 * k := altZip_length a b k
  have h3 : 3 ≤ L.length := by rw [hlen]; omega
  have hnd : L.Nodup := altZip_nodup a b k ha_inj hb_inj hab_ne k le_rfl
  have hch : L.IsChain G.Adj := altZip_isChain G a b k hadj_idx k le_rfl
  have hk_sub : k - 1 + 1 = k := by omega
  have hne : L ≠ [] := by intro h; simp [h] at h3
  have hclose : G.Adj (L.getLast hne) (L.head hne) := by
    have hL : L = altZip a b (k - 1 + 1) := by dsimp [L]; rw [hk_sub]
    have hlast : L.getLast hne = b 0 := by
      have := altZip_getLast a b (k - 1) (by rw [← hL]; exact hne)
      simpa [hL] using this
    have hhead : L.head hne = a (k - 1) := by
      have := altZip_head a b (k - 1) (by rw [← hL]; exact hne)
      simpa [hL] using this
    rw [hlast, hhead]
    exact (hadj_idx (k - 1) (by omega) 0 hk_pos).symm
  obtain ⟨u, p, hp, hplen⟩ := KGen.CCKP43M.list_to_isCycle L h3 hnd hch hclose
  exact ⟨u, p, hp, hplen.trans hlen⟩

/-- Step 5 bipartite cut lemma: in a `C_{2k}`-free graph (`k ≥ 3`), for a strong clique `C` and
    two non-adjacent vertices `x ≠ y` with edge-neighborhoods `A_x, A_y` avoiding `y, x`, at least
    one of the cut-filtered sets has size `≤ k - 1`. -/
theorem strongClique_bipartite_cut_le {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hC2k : IsC2kFree G k)
    (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    {x y : V} (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    {A_x A_y : Finset V}
    (hx_not_Ay : x ∉ A_y) (hy_not_Ax : y ∉ A_x)
    (hAx : ∀ a ∈ A_x, s(x, a) ∈ C)
    (hAy : ∀ b ∈ A_y, s(y, b) ∈ C) :
    (A_x.filter (fun a => ¬ G.Adj y a)).card ≤ k - 1 ∨
    (A_y.filter (fun b => ¬ G.Adj x b)).card ≤ k - 1 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hSx, hSy⟩
  let S_x := A_x.filter (fun a => ¬ G.Adj y a)
  let S_y := A_y.filter (fun b => ¬ G.Adj x b)
  have hSx' : k ≤ S_x.card := by dsimp [S_x]; omega
  have hSy' : k ≤ S_y.card := by dsimp [S_y]; omega
  have hdisj : Disjoint S_x S_y := by
    rw [Finset.disjoint_left]
    intro a haS haSy
    have ha_nadj : ¬ G.Adj y a := (Finset.mem_filter.mp haS).2
    have ha_Ay : a ∈ A_y := (Finset.mem_filter.mp haSy).1
    have hadj_ya : G.Adj y a := G.mem_edgeSet.mp (hC.1 _ (hAy a ha_Ay))
    exact ha_nadj hadj_ya
  have hadj : ∀ a ∈ S_x, ∀ b ∈ S_y, G.Adj a b := by
    intro a haS b hbS
    have ha_Ax : a ∈ A_x := (Finset.mem_filter.mp haS).1
    have ha_nadj : ¬ G.Adj y a := (Finset.mem_filter.mp haS).2
    have hb_Ay : b ∈ A_y := (Finset.mem_filter.mp hbS).1
    have hb_nadj : ¬ G.Adj x b := (Finset.mem_filter.mp hbS).2
    have hab_ne : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj haS (heq ▸ hbS)
    obtain ⟨u, v, hu, hv, huv⟩ := hC.2 s(x, a) (hAx a ha_Ax) s(y, b) (hAy b hb_Ay)
    rcases Sym2.mem_iff.mp hu with hux | hua <;>
    rcases Sym2.mem_iff.mp hv with hvy | hvb
    · rw [hux, hvy] at huv
      rcases huv with h | h
      · exact absurd h hxy_ne
      · exact absurd h hxy_nadj
    · rw [hux, hvb] at huv
      rcases huv with h | h
      · exact absurd (h ▸ hb_Ay) hx_not_Ay
      · exact absurd h hb_nadj
    · rw [hua, hvy] at huv
      rcases huv with h | h
      · exact absurd (h ▸ ha_Ax) hy_not_Ax
      · exact absurd h.symm ha_nadj
    · rw [hua, hvb] at huv
      rcases huv with h | h
      · exact absurd h hab_ne
      · exact h
  obtain ⟨u, p, hp, hlen⟩ := complete_bipartite_isCycle_two_mul hk hdisj hSx' hSy' hadj
  exact hC2k ⟨u, p, hp, hlen⟩

/-- General common-neighbor bound for non-adjacent vertices `x, y ∈ U` in a `C_{2k}`-free
    graph with strong clique `C`. -/
theorem common_neighbors_ge_of_nonadj_min {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hC2k : IsC2kFree G k)
    (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    {U A_x A_y : Finset V}
    {x y : V} (hxU : x ∈ U) (hyU : y ∈ U) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hAxU : Disjoint A_x U) (hAyU : Disjoint A_y U)
    (hAx : ∀ a ∈ A_x, s(x, a) ∈ C) (hAy : ∀ b ∈ A_y, s(y, b) ∈ C) :
    min A_x.card A_y.card ≤ ((G.neighborFinset x ∩ G.neighborFinset y) \ U).card + (k - 1) := by
  have hx_not_Ay : x ∉ A_y := Finset.disjoint_right.mp hAyU hxU
  have hy_not_Ax : y ∉ A_x := Finset.disjoint_right.mp hAxU hyU
  rcases strongClique_bipartite_cut_le hk hC2k hC hxy_ne hxy_nadj hx_not_Ay hy_not_Ax hAx hAy
    with hcut | hcut
  · have hsub : A_x.filter (G.Adj y) ⊆ (G.neighborFinset x ∩ G.neighborFinset y) \ U := by
      intro a ha
      obtain ⟨ha_Ax, ha_ya⟩ := Finset.mem_filter.mp ha
      have ha_xa : G.Adj x a := G.mem_edgeSet.mp (hC.1 _ (hAx a ha_Ax))
      have ha_U : a ∉ U := Finset.disjoint_left.mp hAxU ha_Ax
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x a).mpr ha_xa,
          (G.mem_neighborFinset y a).mpr ha_ya⟩, ha_U⟩
    have hsplit : (A_x.filter (G.Adj y)).card + (A_x.filter (fun a => ¬ G.Adj y a)).card =
        A_x.card :=
      Finset.card_filter_add_card_filter_not (s := A_x) (p := G.Adj y)
    have hle := Finset.card_le_card hsub
    omega
  · have hsub : A_y.filter (G.Adj x) ⊆ (G.neighborFinset x ∩ G.neighborFinset y) \ U := by
      intro b hb
      obtain ⟨hb_Ay, hb_xb⟩ := Finset.mem_filter.mp hb
      have hb_yb : G.Adj y b := G.mem_edgeSet.mp (hC.1 _ (hAy b hb_Ay))
      have hb_U : b ∉ U := Finset.disjoint_left.mp hAyU hb_Ay
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x b).mpr hb_xb,
          (G.mem_neighborFinset y b).mpr hb_yb⟩, hb_U⟩
    have hsplit : (A_y.filter (G.Adj x)).card + (A_y.filter (fun b => ¬ G.Adj x b)).card =
        A_y.card :=
      Finset.card_filter_add_card_filter_not (s := A_y) (p := G.Adj x)
    have hle := Finset.card_le_card hsub
    omega

/-- Specialization of `common_neighbors_ge_of_nonadj_min`: if both `|A_x|, |A_y| ≥ 2 * k - 1`,
    then `x` and `y` have at least `k` common `G`-neighbors in `V \ U`. -/
theorem common_neighbors_ge_of_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hC2k : IsC2kFree G k)
    (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    {U A_x A_y : Finset V}
    {x y : V} (hxU : x ∈ U) (hyU : y ∈ U) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hAxU : Disjoint A_x U) (hAyU : Disjoint A_y U)
    (hAx : ∀ a ∈ A_x, s(x, a) ∈ C) (hAy : ∀ b ∈ A_y, s(y, b) ∈ C)
    (hcard_x : 2 * k - 1 ≤ A_x.card) (hcard_y : 2 * k - 1 ≤ A_y.card) :
    k ≤ ((G.neighborFinset x ∩ G.neighborFinset y) \ U).card := by
  have hmin := common_neighbors_ge_of_nonadj_min hk hC2k hC hxU hyU hxy_ne hxy_nadj
    hAxU hAyU hAx hAy
  omega

end

end KGen
