module

public import KGen.CCKP43M.Claim44

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

/-! ### 4. Claim 4.5: 4-Edge Fan with a Mate-`P_3` & Universal Corollary 4.5 (Step 11) -/

/-- Sub-step 11.1: oriented auxiliary lemma for `4 ≤ k` (`G.Adj y (mate M w)`). -/
lemma claim45_aux {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk4 : 4 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz' : G.Adj (mate M y) (mate M z)) (hzw' : G.Adj (mate M z) (mate M w))
    (hyw' : G.Adj y (mate M w)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  let M1 := M.erase s(x, mate M x)
  let M2 := M1.erase s(y, mate M y)
  let M' := M2.erase s(z, mate M z)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hS' : IsStrongCliqueSet G M' := hS.subset hsub
  have hy_in1 : s(y, mate M y) ∈ M1 := Finset.mem_erase.mpr ⟨hxy_e.symm, mate_spec hy⟩
  have hz_in2 : s(z, mate M z) ∈ M2 :=
    Finset.mem_erase.mpr ⟨hyz_e.symm, Finset.mem_erase.mpr ⟨hxz_e.symm, mate_spec hz⟩⟩
  have hw_in3 : s(w, mate M w) ∈ M' :=
    Finset.mem_erase.mpr ⟨hzw_e.symm, Finset.mem_erase.mpr ⟨hyw_e.symm,
      Finset.mem_erase.mpr ⟨hxw_e.symm, mate_spec hw⟩⟩⟩
  have hcard' : M'.card = 2 * k - 3 := by
    have h1 : M1.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hx)
    have h2 : M2.card = M1.card - 1 := Finset.card_erase_of_mem hy_in1
    have h3 : M'.card = M2.card - 1 := Finset.card_erase_of_mem hz_in2
    omega
  have hw_er : w ∈ MVerts M' := mem_MVerts_of_sym2_mem hw_in3
  have hmw_er : mate M w ∈ MVerts M' := by
    rw [← mate_of_subset hM hsub hw_er]
    exact mate_mem_MVerts hw_er
  have hmmw : mate M' (mate M w) = w := by
    rw [mate_of_subset hM hsub hmw_er, mate_mate hM hw]
  by_cases hex : ∃ r P, IsXMPath G M' (mate M w) r (2 * k - 5) P
  · obtain ⟨r, P, hP⟩ := hex
    have hr' : r ∈ MVerts M' := hP.verts_sub r hP.last_mem
    have hmr_eq : mate M' r = mate M r := mate_of_subset hM hsub hr'
    have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr'
    have hr'_not : mate M r ∉ P := hmr_eq ▸ hP.end_mate_not_mem hM'
    have hP_edge_M' : ∀ v ∈ P, s(v, mate M v) ∈ M' := fun v hv => by
      have hv' := hP.verts_sub v hv
      rw [← mate_of_subset hM hsub hv']
      exact mate_spec hv'
    have hr_mem_M' : s(r, mate M r) ∈ M' := hP_edge_M' r hP.last_mem
    have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr_mem_M'))).1 h.symm
    have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr_mem_M')).1 h.symm
    have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp hr_mem_M').1 h.symm
    have hwr_e : s(w, mate M w) ≠ s(r, mate M r) := by
      have hne := hP.end_edge_ne_start_edge hM'
      rw [hmr_eq, hmmw, @Sym2.eq_swap _ (mate M w) w] at hne
      exact hne.symm
    let base := vec5 x y z w r
    have hbase : ∀ i < 5, base i ∈ MVerts M := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        dsimp [base, vec5] <;> assumption
    have hedge := edge5_base_inj hxy_e hxz_e hxw_e hxr_e hyz_e hyw_e hyr_e hzw_e hzr_e hwr_e
    have hout : ∀ p ∈ [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true), (4, true)],
        p.1 < 5 ∧ ((∀ v ∈ P, s(v, mate M v) ≠ s(base p.1, mate M (base p.1))) ∨
          (base p.1 = r ∧ p.2 = true)) := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      · exact ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
    have hP_len : P.length = 2 * k - 4 := by have := hP.length_eq; omega
    rcases strongAdj_matching_edges hM hS hr_mv hx hxr_e.symm with hrx | hrx' | hr'x | hr'x'
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(0, false), (1, false), (1, true), (2, true)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hxy,
          List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hy,
          List.isChain_cons_cons.mpr ⟨by exact hyz', .singleton _⟩⟩⟩)
        (by exact hrx) (by exact hzw')
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(0, true), (0, false), (2, false), (2, true)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hx).symm,
          List.isChain_cons_cons.mpr ⟨by exact hxz,
          List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hz, .singleton _⟩⟩⟩)
        (by exact hrx') (by exact hzw')
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(4, true), (0, false), (2, false), (2, true)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'x,
          List.isChain_cons_cons.mpr ⟨by exact hxz,
          List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hz, .singleton _⟩⟩⟩)
        (by exact mate_adj hM hr_mv) (by exact hzw')
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(4, true), (0, true), (0, false), (1, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'x',
          List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hx).symm,
          List.isChain_cons_cons.mpr ⟨by exact hxy, .singleton _⟩⟩⟩)
        (by exact mate_adj hM hr_mv) (by exact hyw')
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
  · have hdich := xmPath_failure_cases hM' hS' (by omega) hmw_er (by omega) (by omega) hex
    rcases hdich with ⟨hL1, _⟩ | ⟨hL2, _⟩ | ⟨hL3, hsp⟩
    · omega
    · omega
    · have hk4' : k = 4 := by omega
      subst hk4'
      rw [hmmw] at hsp
      obtain ⟨a, b, c, ha_er, hb_er, hc_er, hab_e, hac_e, hbc_e, hab, hac, hbc⟩ :=
        special_card5_has_triangle hM' (by omega) hsp
      have ha_mv : a ∈ MVerts M := mem_MVerts_of_mem_subset hsub ha_er
      have hb_mv : b ∈ MVerts M := mem_MVerts_of_mem_subset hsub hb_er
      have hc_mv : c ∈ MVerts M := mem_MVerts_of_mem_subset hsub hc_er
      rw [mate_of_subset hM hsub ha_er, mate_of_subset hM hsub hb_er] at hab_e
      rw [mate_of_subset hM hsub ha_er, mate_of_subset hM hsub hc_er] at hac_e
      rw [mate_of_subset hM hsub hb_er, mate_of_subset hM hsub hc_er] at hbc_e
      exact claim44_triangle (by omega) hM hS hcard ha_mv hb_mv hc_mv hab_e hac_e hbc_e hab hac hbc

/-- Lemma 11.2 (Claim 4.5): a 4-edge fan `(x; y, z, w)` with `y'z', z'w' ∈ E(G)` yields `C_{2k}`. -/
theorem claim45_P3_primes {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz' : G.Adj (mate M y) (mate M z)) (hzw' : G.Adj (mate M z) (mate M w)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  rcases (by omega : k = 3 ∨ 4 ≤ k) with rfl | hk4
  · let base := vec4 x y z w
    have hbase : ∀ i < 4, base i ∈ MVerts M := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp [base, vec4] <;> assumption
    have hedge := edge4_inj hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
    refine cycle6_tagged hM hbase hedge [(0, false), (1, false), (1, true), (2, true), (3, true), (3, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ (by exact hxw.symm)
    refine List.isChain_cons_cons.mpr ⟨by exact hxy,
      List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hy,
      List.isChain_cons_cons.mpr ⟨by exact hyz',
      List.isChain_cons_cons.mpr ⟨by exact hzw',
      List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hw).symm,
        .singleton _⟩⟩⟩⟩⟩
  · by_contra hC2k
    have hyw_n : ¬ G.Adj y w := fun hyw =>
      hC2k (claim44_triangle hk hM hS hcard hx hy hw hxy_e hxw_e hyw_e hxy hxw hyw)
    have hyw'_n : ¬ G.Adj (mate M y) (mate M w) := by
      intro hyw'
      have hy'z'_e : s(mate M y, mate M (mate M y)) ≠ s(mate M z, mate M (mate M z)) := by
        rwa [mate_mate hM hy, mate_mate hM hz, Sym2.eq_swap, @Sym2.eq_swap _ (mate M z) z]
      have hy'w'_e : s(mate M y, mate M (mate M y)) ≠ s(mate M w, mate M (mate M w)) := by
        rwa [mate_mate hM hy, mate_mate hM hw, Sym2.eq_swap, @Sym2.eq_swap _ (mate M w) w]
      have hz'w'_e : s(mate M z, mate M (mate M z)) ≠ s(mate M w, mate M (mate M w)) := by
        rwa [mate_mate hM hz, mate_mate hM hw, Sym2.eq_swap, @Sym2.eq_swap _ (mate M w) w]
      exact hC2k (claim44_triangle hk hM hS hcard (mate_mem_MVerts hy) (mate_mem_MVerts hz)
        (mate_mem_MVerts hw) hy'z'_e hy'w'_e hz'w'_e hyz' hyw' hzw')
    rcases strongAdj_matching_edges hM hS hy hw hyw_e with hyw | hyw' | hwy' | hy'w'
    · exact hyw_n hyw
    · exact hC2k (claim45_aux hk4 hM hS hcard hx hy hz hw hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
        hxy hxz hyz' hzw' hyw')
    · exact hC2k (claim45_aux hk4 hM hS hcard hx hw hz hy hxw_e hxz_e hxy_e hzw_e.symm hyw_e.symm hyz_e.symm
        hxw hxz hzw'.symm hyz'.symm hwy'.symm)
    · exact hyw'_n hy'w'

/-- Corollary 11.3 (Universal Claim 4.5, Defect L2 fixed): for every `x` and every valid
    `x`-transversal `W`, if `G[W']` contains a `P_3`, `G` contains a `C_{2k}`. -/
theorem claim45_transversal_no_P3 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x : V} (hx : x ∈ MVerts M) {W : Finset V} (hW : IsTransversal G M x W)
    (hP3 : ∃ y ∈ W, ∃ z ∈ W, ∃ w ∈ W, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      G.Adj (mate M y) (mate M z) ∧ G.Adj (mate M z) (mate M w)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  obtain ⟨y, hy, z, hz, w, hw, hyz_ne, hyw_ne, hzw_ne, hyz', hzw'⟩ := hP3
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 y hy).1).1
  have hz_mv : z ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 z hz).1).1
  have hw_mv : w ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 w hw).1).1
  have hxy_e : s(x, mate M x) ≠ s(y, mate M y) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 y hy).1
  have hxz_e : s(x, mate M x) ≠ s(z, mate M z) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 z hz).1
  have hxw_e : s(x, mate M x) ≠ s(w, mate M w) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 w hw).1
  have hyz_e : s(y, mate M y) ≠ s(z, mate M z) := fun h => hyz_ne (hW.2 y hy z hz h)
  have hyw_e : s(y, mate M y) ≠ s(w, mate M w) := fun h => hyw_ne (hW.2 y hy w hw h)
  have hzw_e : s(z, mate M z) ≠ s(w, mate M w) := fun h => hzw_ne (hW.2 z hz w hw h)
  exact claim45_P3_primes hk hM hS hcard hx hy_mv hz_mv hw_mv hxy_e hxz_e hxw_e
    hyz_e hyw_e hzw_e (hW.1 y hy).2 (hW.1 z hz).2 (hW.1 w hw).2 hyz' hzw'

#print axioms IsTransversal
#print axioms claim44_P3
#print axioms claim44_triangle
#print axioms claim44_transversal_indep
#print axioms claim45_aux
#print axioms claim45_P3_primes
#print axioms claim45_transversal_no_P3


end

end KGen.CCKP43M
