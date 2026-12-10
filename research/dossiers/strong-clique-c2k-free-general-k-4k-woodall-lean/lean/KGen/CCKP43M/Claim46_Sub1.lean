module

public import KGen.CCKP43M.Claim45

/-
  `CCKP43/Claim46_Main.lean`: Claim 4.6 (`claim46_subcase1`, `claim46_subcase2`,
  `claim46_edge_primes`, `claim46_transversal_indep`), transversal existence
  (`exists_large_transversal`, Repair L4d), and the main corrected CCKP Lemma 4.3
  theorems (`cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`,
  `cckp_lemma43_fin`, `cckp_lemma43_subgraph`).
-/

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

/-! ### 1. Claim 4.6 Subcases 1 and 2 (Step 12, Defect L3 & L4a/c/d Repaired) -/

/-- Lemma 12.1 (Claim 4.6 Subcase 1): `G.Adj w (mate M z)`. -/
lemma claim46_subcase1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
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
    (hyz' : G.Adj (mate M y) (mate M z))
    (hyw' : G.Adj y (mate M w))
    (hwz' : G.Adj w (mate M z)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  rcases (by omega : k = 3 ∨ 4 ≤ k) with rfl | hk4
  · let base := vec4 x y z w
    have hbase : ∀ i < 4, base i ∈ MVerts M := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp [base, vec4] <;> assumption
    have hedge := edge4_inj hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
    refine cycle6_tagged hM hbase hedge [(0, false), (1, false), (3, true), (3, false), (2, true), (2, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ (by exact hxz.symm)
    refine List.isChain_cons_cons.mpr ⟨by exact hxy,
      List.isChain_cons_cons.mpr ⟨by exact hyw',
      List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hw).symm,
      List.isChain_cons_cons.mpr ⟨by exact hwz',
      List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hz).symm,
        .singleton _⟩⟩⟩⟩⟩
  · let M1 := M.erase s(y, mate M y)
    let M2 := M1.erase s(z, mate M z)
    let M' := M2.erase s(w, mate M w)
    have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hM' : IsMatchingSet G M' := hM.subset hsub
    have hS' : IsStrongCliqueSet G M' := hS.subset hsub
    have hz_in1 : s(z, mate M z) ∈ M1 := Finset.mem_erase.mpr ⟨hyz_e.symm, mate_spec hz⟩
    have hw_in2 : s(w, mate M w) ∈ M2 :=
      Finset.mem_erase.mpr ⟨hzw_e.symm, Finset.mem_erase.mpr ⟨hyw_e.symm, mate_spec hw⟩⟩
    have hx_in3 : s(x, mate M x) ∈ M' :=
      Finset.mem_erase.mpr ⟨hxw_e, Finset.mem_erase.mpr ⟨hxz_e,
        Finset.mem_erase.mpr ⟨hxy_e, mate_spec hx⟩⟩⟩
    have hcard' : M'.card = 2 * k - 3 := by
      have h1 : M1.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hy)
      have h2 : M2.card = M1.card - 1 := Finset.card_erase_of_mem hz_in1
      have h3 : M'.card = M2.card - 1 := Finset.card_erase_of_mem hw_in2
      omega
    have hx_er : x ∈ MVerts M' := mem_MVerts_of_sym2_mem hx_in3
    by_cases hex : ∃ r P, IsXMPath G M' x r (2 * k - 5) P
    · obtain ⟨r, P, hP⟩ := hex
      have hr' : r ∈ MVerts M' := hP.verts_sub r hP.last_mem
      have hmr_eq : mate M' r = mate M r := mate_of_subset hM hsub hr'
      have hmx_eq : mate M' x = mate M x := mate_of_subset hM hsub hx_er
      have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr'
      have hr'_not : mate M r ∉ P := hmr_eq ▸ hP.end_mate_not_mem hM'
      have hP_edge_M' : ∀ v ∈ P, s(v, mate M v) ∈ M' := fun v hv => by
        have hv' := hP.verts_sub v hv
        rw [← mate_of_subset hM hsub hv']
        exact mate_spec hv'
      have hr_mem_M' : s(r, mate M r) ∈ M' := hP_edge_M' r hP.last_mem
      have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := fun h =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr_mem_M'))).1 h.symm
      have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := fun h =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr_mem_M')).1 h.symm
      have hwr_e : s(w, mate M w) ≠ s(r, mate M r) := fun h =>
        (Finset.mem_erase.mp hr_mem_M').1 h.symm
      have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := by
        rw [← hmx_eq, ← hmr_eq]
        exact (hP.end_edge_ne_start_edge hM').symm
      let base := vec5 x y z w r
      have hbase : ∀ i < 5, base i ∈ MVerts M := by
        intro i hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
          dsimp [base, vec5] <;> assumption
      have hedge := edge5_base_inj hxy_e hxz_e hxw_e hxr_e hyz_e hyw_e hyr_e hzw_e hzr_e hwr_e
      have hout : ∀ p ∈ [(1, false), (1, true), (2, false), (2, true), (3, false), (3, true), (4, true)],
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
      rcases strongAdj_matching_edges hM hS hr_mv hz hzr_e.symm with hrz | hrz' | hr'z | hr'z'
      · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
          hbase hedge [(2, false), (2, true), (1, true), (1, false)] (List.cons_ne_nil _ _)
          (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
          (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
          (List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hz,
            List.isChain_cons_cons.mpr ⟨by exact hyz'.symm,
            List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hy).symm, .singleton _⟩⟩⟩)
          (by exact hrz) (by exact hxy.symm)
        exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
      · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
          hbase hedge [(2, true), (3, false), (3, true), (1, false)] (List.cons_ne_nil _ _)
          (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
          (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
          (List.isChain_cons_cons.mpr ⟨by exact hwz'.symm,
            List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hw,
            List.isChain_cons_cons.mpr ⟨by exact hyw'.symm, .singleton _⟩⟩⟩)
          (by exact hrz') (by exact hxy.symm)
        exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
      · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
          hbase hedge [(4, true), (2, false), (2, true), (3, false)] (List.cons_ne_nil _ _)
          (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
          (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
          (List.isChain_cons_cons.mpr ⟨by exact hr'z,
            List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hz,
            List.isChain_cons_cons.mpr ⟨by exact hwz'.symm, .singleton _⟩⟩⟩)
          (by exact mate_adj hM hr_mv) (by exact hxw.symm)
        exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
      · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
          hbase hedge [(4, true), (2, true), (1, true), (1, false)] (List.cons_ne_nil _ _)
          (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
          (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
          (List.isChain_cons_cons.mpr ⟨by exact hr'z',
            List.isChain_cons_cons.mpr ⟨by exact hyz'.symm,
            List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hy).symm, .singleton _⟩⟩⟩)
          (by exact mate_adj hM hr_mv) (by exact hxy.symm)
        exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · have hdich := xmPath_failure_cases hM' hS' (by omega) hx_er (by omega) (by omega) hex
      rcases hdich with ⟨hL1, _⟩ | ⟨hL2, _⟩ | ⟨hL3, hsp⟩
      · omega
      · omega
      · have hk4' : k = 4 := by omega
        subst hk4'
        obtain ⟨a, b, c, ha_er, hb_er, hc_er, hab_e, hac_e, hbc_e, hab, hac, hbc⟩ :=
          special_card5_has_triangle hM' (by omega) hsp
        have ha_mv : a ∈ MVerts M := mem_MVerts_of_mem_subset hsub ha_er
        have hb_mv : b ∈ MVerts M := mem_MVerts_of_mem_subset hsub hb_er
        have hc_mv : c ∈ MVerts M := mem_MVerts_of_mem_subset hsub hc_er
        rw [mate_of_subset hM hsub ha_er, mate_of_subset hM hsub hb_er] at hab_e
        rw [mate_of_subset hM hsub ha_er, mate_of_subset hM hsub hc_er] at hac_e
        rw [mate_of_subset hM hsub hb_er, mate_of_subset hM hsub hc_er] at hbc_e
        exact claim44_triangle (by omega) hM hS hcard ha_mv hb_mv hc_mv hab_e hac_e hbc_e hab hac hbc


end

end KGen.CCKP43M
