/-
  `CCKP43/Claim46_Main.lean`: Claim 4.6 (`claim46_subcase1`, `claim46_subcase2`,
  `claim46_edge_primes`, `claim46_transversal_indep`), transversal existence
  (`exists_large_transversal`, Repair L4d), and the main corrected CCKP Lemma 4.3
  theorems (`cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`,
  `cckp_lemma43_fin`, `cckp_lemma43_subgraph`).
-/

import CCKP43.Claims44_45
import CCKP43.BipartitePath

namespace CCKP43

open scoped Classical
open SimpleGraph

/-! ### 1. Claim 4.6 Subcases 1 and 2 (Step 12, Defect L3 & L4a/c/d Repaired) -/

/-- Lemma 12.1 (Claim 4.6 Subcase 1): `G.Adj w (mate M z)`. -/
private lemma claim46_subcase1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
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

private lemma claim46_subcase2_c6_of_nonadj {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    {x y z w c : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M) (hc : c ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y)) (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w)) (hxc_e : s(x, mate M x) ≠ s(c, mate M c))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z)) (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hyc_e : s(y, mate M y) ≠ s(c, mate M c)) (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hzc_e : s(z, mate M z) ≠ s(c, mate M c)) (hwc_e : s(w, mate M w) ≠ s(c, mate M c))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz' : G.Adj (mate M y) (mate M z)) (hyw' : G.Adj y (mate M w))
    (hx'c' : G.Adj (mate M x) (mate M c)) (hnyc : ¬ G.Adj y c) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6 := by
  let base := vec5 x y z w c
  have hbase : ∀ i < 5, base i ∈ MVerts M := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      dsimp [base, vec5] <;> assumption
  have hedge := edge5_base_inj hxy_e hxz_e hxw_e hxc_e hyz_e hyw_e hyc_e hzw_e hzc_e hwc_e
  rcases strongAdj_matching_edges hM hS hc hy hyc_e.symm with hcy | hcy' | hc'y | hc'y'
  · exact absurd hcy.symm hnyc
  · refine cycle6_tagged hM hbase hedge [(0, false), (0, true), (4, true), (4, false), (1, true), (1, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ (by exact hxy.symm)
    refine List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hx,
      List.isChain_cons_cons.mpr ⟨by exact hx'c',
      List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hc).symm,
      List.isChain_cons_cons.mpr ⟨by exact hcy',
      List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hy).symm, .singleton _⟩⟩⟩⟩⟩
  · refine cycle6_tagged hM hbase hedge [(0, false), (0, true), (4, true), (1, false), (3, true), (3, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ (by exact hxw.symm)
    refine List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hx,
      List.isChain_cons_cons.mpr ⟨by exact hx'c',
      List.isChain_cons_cons.mpr ⟨by exact hc'y,
      List.isChain_cons_cons.mpr ⟨by exact hyw',
      List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hw).symm, .singleton _⟩⟩⟩⟩⟩
  · refine cycle6_tagged hM hbase hedge [(0, false), (0, true), (4, true), (1, true), (2, true), (2, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ (by exact hxz.symm)
    refine List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hx,
      List.isChain_cons_cons.mpr ⟨by exact hx'c',
      List.isChain_cons_cons.mpr ⟨by exact hc'y',
      List.isChain_cons_cons.mpr ⟨by exact hyz',
      List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hz).symm, .singleton _⟩⟩⟩⟩⟩

private lemma claim46_subcase2_casei {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y)) (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w)) (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w)) (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz' : G.Adj (mate M y) (mate M z)) (hyw' : G.Adj y (mate M w))
    (hcard' : (((M.erase s(y, mate M y)).erase s(z, mate M z)).erase s(w, mate M w)).card = 3)
    (hno : ∀ u ∈ MVerts ((((M.erase s(y, mate M y)).erase s(z, mate M z)).erase s(w, mate M w)).erase
      s(x, mate (((M.erase s(y, mate M y)).erase s(z, mate M z)).erase s(w, mate M w)) x)), ¬ G.Adj x u) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6 := by
  let M' := ((M.erase s(y, mate M y)).erase s(z, mate M z)).erase s(w, mate M w)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hS' : IsStrongCliqueSet G M' := hS.subset hsub
  have hx_in : s(x, mate M x) ∈ M' := Finset.mem_erase.mpr ⟨hxw_e,
    Finset.mem_erase.mpr ⟨hxz_e, Finset.mem_erase.mpr ⟨hxy_e, mate_spec hx⟩⟩⟩
  have hx_er : x ∈ MVerts M' := mem_MVerts_of_sym2_mem hx_in
  have hmx_eq : mate M' x = mate M x := mate_of_subset hM hsub hx_er
  have hcard_er : 1 < (M'.erase s(x, mate M' x)).card := by
    rw [Finset.card_erase_of_mem (mate_spec hx_er), hcard']; omega
  obtain ⟨e_a, he_a, e_b, he_b, hab_e⟩ := Finset.one_lt_card.mp hcard_er
  obtain ⟨a', ha'_mem, hx'a'⟩ := mate_has_nbr_of_isolated_edge hM' hS' hx_er hno he_a
  obtain ⟨b', hb'_mem, hx'b'⟩ := mate_has_nbr_of_isolated_edge hM' hS' hx_er hno he_b
  rw [hmx_eq] at hx'a' hx'b'
  have ha'_er := mem_MVerts_iff.mpr ⟨e_a, Finset.mem_of_mem_erase he_a, ha'_mem⟩
  have hb'_er := mem_MVerts_iff.mpr ⟨e_b, Finset.mem_of_mem_erase he_b, hb'_mem⟩
  have ha'_mv : a' ∈ MVerts M := mem_MVerts_of_mem_subset hsub ha'_er
  have hb'_mv : b' ∈ MVerts M := mem_MVerts_of_mem_subset hsub hb'_er
  let a := mate M a'; let b := mate M b'
  have ha_mv : a ∈ MVerts M := mate_mem_MVerts ha'_mv
  have hb_mv : b ∈ MVerts M := mate_mem_MVerts hb'_mv
  have hma : mate M a = a' := mate_mate hM ha'_mv
  have hmb : mate M b = b' := mate_mate hM hb'_mv
  have hea_eq : s(a, mate M a) = e_a := by
    obtain ⟨w₀, hw₀⟩ := Sym2.mem_iff_exists.mp ha'_mem
    have ha'_e : mate M a' = w₀ := ((mate_eq_iff hM).mp (hsub (Finset.mem_of_mem_erase he_a) |> fun hm => hw₀ ▸ hm)).2
    dsimp [a]
    rw [hma, ha'_e, Sym2.eq_swap, ← hw₀]
  have heb_eq : s(b, mate M b) = e_b := by
    obtain ⟨w₀, hw₀⟩ := Sym2.mem_iff_exists.mp hb'_mem
    have hb'_e : mate M b' = w₀ := ((mate_eq_iff hM).mp (hsub (Finset.mem_of_mem_erase he_b) |> fun hm => hw₀ ▸ hm)).2
    dsimp [b]
    rw [hmb, hb'_e, Sym2.eq_swap, ← hw₀]
  have h_not4 : ∀ {c : V}, s(c, mate M c) ∈ M'.erase s(x, mate M' x) →
      s(x, mate M x) ≠ s(c, mate M c) ∧ s(y, mate M y) ≠ s(c, mate M c) ∧
      s(z, mate M z) ≠ s(c, mate M c) ∧ s(w, mate M w) ≠ s(c, mate M c) := by
    intro c hc
    have h1 := (Finset.mem_erase.mp hc).1
    have h2 := Finset.mem_of_mem_erase hc
    simp only [M', Finset.mem_erase] at h2
    rw [hmx_eq] at h1
    exact ⟨h1.symm, h2.2.2.1.symm, h2.2.1.symm, h2.1.symm⟩
  obtain ⟨hxa_e, hya_e, hza_e, hwa_e⟩ := h_not4 (hea_eq ▸ he_a)
  obtain ⟨hxb_e, hyb_e, hzb_e, hwb_e⟩ := h_not4 (heb_eq ▸ he_b)
  have hab_edge : s(a, mate M a) ≠ s(b, mate M b) := by rw [hea_eq, heb_eq]; exact hab_e
  by_cases hya : G.Adj y a
  · by_cases hyb : G.Adj y b
    · let base := vec6 x y z w a b
      have hbase : ∀ i < 6, base i ∈ MVerts M := by
        intro i hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [base, vec6] <;> assumption
      have hedge := edge6_inj hxy_e hxz_e hxw_e hxa_e hxb_e hyz_e hyw_e hya_e hyb_e
        hzw_e hza_e hzb_e hwa_e hwb_e hab_edge
      refine cycle6_tagged hM hbase hedge [(1, false), (4, false), (4, true), (0, true), (5, true), (5, false)]
        (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ (by exact hyb.symm)
      refine List.isChain_cons_cons.mpr ⟨by exact hya,
        List.isChain_cons_cons.mpr ⟨by exact mate_adj hM ha_mv,
        List.isChain_cons_cons.mpr ⟨by dsimp [vertOf, base, vec6]; exact hma ▸ hx'a'.symm,
        List.isChain_cons_cons.mpr ⟨by dsimp [vertOf, base, vec6]; exact hmb ▸ hx'b',
        List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hb_mv).symm,
          .singleton _⟩⟩⟩⟩⟩
    · exact claim46_subcase2_c6_of_nonadj hM hS hx hy hz hw hb_mv hxy_e hxz_e hxw_e hxb_e
        hyz_e hyw_e hyb_e hzw_e hzb_e hwb_e hxy hxz hxw hyz' hyw' (hmb ▸ hx'b') hyb
  · exact claim46_subcase2_c6_of_nonadj hM hS hx hy hz hw ha_mv hxy_e hxz_e hxw_e hxa_e
      hyz_e hyw_e hya_e hzw_e hza_e hwa_e hxy hxz hxw hyz' hyw' (hma ▸ hx'a') hya

/-- Lemma 12.2 (Claim 4.6 Subcase 2): `G.Adj (mate M w) z`, uniform for all `k ≥ 3`. -/
private lemma claim46_subcase2 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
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
    (hw'z : G.Adj (mate M w) z) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  let M1 := M.erase s(y, mate M y)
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
        hbase hedge [(2, true), (2, false), (3, true), (3, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hz).symm,
          List.isChain_cons_cons.mpr ⟨by exact hw'z.symm,
          List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hw).symm, .singleton _⟩⟩⟩)
        (by exact hrz') (by exact hxw.symm)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(4, true), (2, false), (3, true), (3, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'z,
          List.isChain_cons_cons.mpr ⟨by exact hw'z.symm,
          List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hw).symm, .singleton _⟩⟩⟩)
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
    rcases hdich with ⟨hL1, hno⟩ | ⟨hL2, _⟩ | ⟨hL3, hsp⟩
    · have hk3 : k = 3 := by omega
      subst hk3
      have hcard3 : M'.card = 3 := by omega
      simpa using claim46_subcase2_casei hM hS hx hy hz hw hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
        hxy hxz hxw hyz' hyw' hcard3 hno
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

/-! ### 2. Claim 4.6 & Universal Corollary 4.6 (Step 13, Defect L2 Fixed) -/

/-- Lemma 13.1 (Claim 4.6): a 4-edge fan `(x; y, z, w)` with `y'z' ∈ E(G)` yields `C_{2k}`. -/
theorem claim46_edge_primes {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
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
    (hyz' : G.Adj (mate M y) (mate M z)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  by_contra hC2k
  have hyw_n : ¬ G.Adj y w := fun h =>
    hC2k (claim44_triangle hk hM hS hcard hx hy hw hxy_e hxw_e hyw_e hxy hxw h)
  have hzw_n : ¬ G.Adj z w := fun h =>
    hC2k (claim44_triangle hk hM hS hcard hx hz hw hxz_e hxw_e hzw_e hxz hxw h)
  have hw'y'_n : ¬ G.Adj (mate M w) (mate M y) := fun h =>
    hC2k (claim45_P3_primes hk hM hS hcard hx hw hy hz hxw_e hxy_e hxz_e hyw_e.symm hzw_e.symm hyz_e
      hxw hxy hxz h hyz')
  have hw'z'_n : ¬ G.Adj (mate M w) (mate M z) := fun h =>
    hC2k (claim45_P3_primes hk hM hS hcard hx hy hz hw hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
      hxy hxz hxw hyz' h.symm)
  have hnot_both : ¬ (G.Adj w (mate M y) ∧ G.Adj w (mate M z)) := by
    rintro ⟨hwy', hwz'⟩
    have hz'y'_e : s(mate M z, mate M (mate M z)) ≠ s(mate M y, mate M (mate M y)) := by
      rwa [mate_mate hM hz, mate_mate hM hy, Sym2.eq_swap, @Sym2.eq_swap _ (mate M y) y, ne_comm]
    have hz'w_e : s(mate M z, mate M (mate M z)) ≠ s(w, mate M w) := by
      rwa [mate_mate hM hz, Sym2.eq_swap]
    have hy'w_e : s(mate M y, mate M (mate M y)) ≠ s(w, mate M w) := by
      rwa [mate_mate hM hy, Sym2.eq_swap]
    exact hC2k (claim44_triangle hk hM hS hcard (mate_mem_MVerts hz) (mate_mem_MVerts hy) hw
      hz'y'_e hz'w_e hy'w_e hyz'.symm hwz'.symm hwy'.symm)
  have step_oriented : ∀ {y₀ z₀ : V},
      y₀ ∈ MVerts M → z₀ ∈ MVerts M →
      s(x, mate M x) ≠ s(y₀, mate M y₀) → s(x, mate M x) ≠ s(z₀, mate M z₀) →
      s(y₀, mate M y₀) ≠ s(z₀, mate M z₀) → s(y₀, mate M y₀) ≠ s(w, mate M w) →
      s(z₀, mate M z₀) ≠ s(w, mate M w) →
      G.Adj x y₀ → G.Adj x z₀ → G.Adj (mate M y₀) (mate M z₀) →
      ¬ G.Adj y₀ w → ¬ G.Adj z₀ w →
      ¬ G.Adj (mate M w) (mate M y₀) → ¬ G.Adj (mate M w) (mate M z₀) →
      ¬ G.Adj w (mate M y₀) → False := by
    intro y₀ z₀ hy₀ hz₀ hxy₀ hxz₀ hyz₀ hyw₀ hzw₀ axy₀ axz₀ ayz₀' ny₀w nz₀w nw'y₀' nw'z₀' nwy₀'
    have hy₀w' : G.Adj y₀ (mate M w) := by
      rcases strongAdj_matching_edges hM hS hy₀ hw hyw₀ with h | h | h | h
      · exact absurd h ny₀w
      · exact h
      · exact absurd h.symm nwy₀'
      · exact absurd h.symm nw'y₀'
    by_cases hwz₀' : G.Adj w (mate M z₀)
    · exact hC2k (claim46_subcase1 hk hM hS hcard hx hy₀ hz₀ hw hxy₀ hxz₀ hxw_e hyz₀ hyw₀ hzw₀
        axy₀ axz₀ hxw ayz₀' hy₀w' hwz₀')
    · have hw'z₀ : G.Adj (mate M w) z₀ := by
        rcases strongAdj_matching_edges hM hS hz₀ hw hzw₀ with h | h | h | h
        · exact absurd h nz₀w
        · exact h.symm
        · exact absurd h.symm hwz₀'
        · exact absurd h.symm nw'z₀'
      exact hC2k (claim46_subcase2 hk hM hS hcard hx hy₀ hz₀ hw hxy₀ hxz₀ hxw_e hyz₀ hyw₀ hzw₀
        axy₀ axz₀ hxw ayz₀' hy₀w' hw'z₀)
  by_cases hwy' : G.Adj w (mate M y)
  · have hwz'_n : ¬ G.Adj w (mate M z) := fun hwz' => hnot_both ⟨hwy', hwz'⟩
    exact step_oriented hz hy hxz_e hxy_e hyz_e.symm hzw_e hyw_e hxz hxy hyz'.symm
      hzw_n hyw_n hw'z'_n hw'y'_n hwz'_n
  · exact step_oriented hy hz hxy_e hxz_e hyz_e hyw_e hzw_e hxy hxz hyz'
      hyw_n hzw_n hw'y'_n hw'z'_n hwy'

/-- Corollary 13.2 (Universal Claim 4.6, Defect L2 & Note D5 fixed): requires `3 ≤ W.card`. -/
theorem claim46_transversal_indep {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x : V} (hx : x ∈ MVerts M) {W : Finset V} (hW : IsTransversal G M x W)
    (hW3 : 3 ≤ W.card)
    (hdep' : ∃ y ∈ W, ∃ z ∈ W, G.Adj (mate M y) (mate M z)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  obtain ⟨y, hy, z, hz, hyz'⟩ := hdep'
  have hyz_ne : y ≠ z := fun h => G.ne_of_adj hyz' (by rw [h])
  have hrem_pos : 0 < ((W.erase y).erase z).card := by
    have h1 : (W.erase y).card = W.card - 1 := Finset.card_erase_of_mem hy
    have hz' : z ∈ W.erase y := Finset.mem_erase.mpr ⟨hyz_ne.symm, hz⟩
    have h2 : ((W.erase y).erase z).card = (W.erase y).card - 1 := Finset.card_erase_of_mem hz'
    omega
  obtain ⟨w, hw_er⟩ := Finset.card_pos.mp hrem_pos
  have hwz_ne : w ≠ z := (Finset.mem_erase.mp hw_er).1
  have hwy_ne : w ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw_er)).1
  have hw : w ∈ W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_er)
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 y hy).1).1
  have hz_mv : z ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 z hz).1).1
  have hw_mv : w ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 w hw).1).1
  have hxy_e : s(x, mate M x) ≠ s(y, mate M y) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 y hy).1
  have hxz_e : s(x, mate M x) ≠ s(z, mate M z) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 z hz).1
  have hxw_e : s(x, mate M x) ≠ s(w, mate M w) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 w hw).1
  have hyz_e : s(y, mate M y) ≠ s(z, mate M z) := fun h => hyz_ne (hW.2 y hy z hz h)
  have hyw_e : s(y, mate M y) ≠ s(w, mate M w) := fun h => hwy_ne.symm (hW.2 y hy w hw h)
  have hzw_e : s(z, mate M z) ≠ s(w, mate M w) := fun h => hwz_ne.symm (hW.2 z hz w hw h)
  exact claim46_edge_primes hk hM hS hcard hx hy_mv hz_mv hw_mv hxy_e hxz_e hxw_e
    hyz_e hyw_e hzw_e (hW.1 y hy).2 (hW.1 z hz).2 (hW.1 w hw).2 hyz'

/-! ### 3. Transversal Existence (Step 14, Repair L4d) & Main Theorems (Step 15) -/

/-- Lemma 14.1 (Repair L4d): existence of a valid transversal of exact size `k`. -/
lemma exists_large_transversal {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k) :
    ∃ x ∈ MVerts M, ∃ W : Finset V, IsTransversal G M x W ∧ W.card = k := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  let x₀ := e₀.out.1
  have hx₀_e : x₀ ∈ e₀ := Sym2.out_fst_mem e₀
  have hx₀_mv : x₀ ∈ MVerts M := mem_MVerts_iff.mpr ⟨e₀, he₀, hx₀_e⟩
  have he₀_eq : e₀ = s(x₀, mate M x₀) := by
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hx₀_e
    rw [hw, ((mate_eq_iff hM).mp (hw ▸ he₀)).2]
  let M_rest := M.erase e₀
  have hrest_card : M_rest.card = 2 * k - 1 := by rw [Finset.card_erase_of_mem he₀, hcard]
  let S0 := M_rest.filter fun e => ∃ u ∈ e, G.Adj x₀ u
  let S1 := M_rest.filter fun e => ∃ u ∈ e, G.Adj (mate M x₀) u
  have hcov : M_rest ⊆ S0 ∪ S1 := by
    intro e he
    have he_m : e ∈ M := Finset.mem_of_mem_erase he
    have he_ne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    let v := e.out.1
    have hv_e : v ∈ e := Sym2.out_fst_mem e
    have hv_mv : v ∈ MVerts M := mem_MVerts_iff.mpr ⟨e, he_m, hv_e⟩
    have he_eq : e = s(v, mate M v) := by
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv_e
      rw [hw, ((mate_eq_iff hM).mp (hw ▸ he_m)).2]
    have hv'_e : mate M v ∈ e := by rw [he_eq]; exact Sym2.mem_mk_right _ _
    have hne : s(x₀, mate M x₀) ≠ s(v, mate M v) := by rw [← he₀_eq, ← he_eq]; exact he_ne.symm
    rw [Finset.mem_union]
    rcases strongAdj_matching_edges hM hS hx₀_mv hv_mv hne with h | h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, v, hv_e, h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, mate M v, hv'_e, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he, v, hv_e, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he, mate M v, hv'_e, h⟩)
  have hsum : 2 * k - 1 ≤ S0.card + S1.card := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le S0 S1
    omega
  have mk_from : ∀ {x : V}, x ∈ MVerts M →
      k ≤ (M.erase s(x, mate M x) |>.filter fun e => ∃ u ∈ e, G.Adj x u).card →
      ∃ W : Finset V, IsTransversal G M x W ∧ W.card = k := by
    intro x hx hkS
    let Sx := (M.erase s(x, mate M x)).filter fun e => ∃ u ∈ e, G.Adj x u
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hkS
    let f : Sym2 V → V := fun e => if h : ∃ u ∈ e, G.Adj x u then Classical.choose h else x
    have hf_spec : ∀ e ∈ T, f e ∈ e ∧ G.Adj x (f e) := by
      intro e he
      have heS := (Finset.mem_filter.mp (hTS he)).2
      dsimp [f]
      rw [dif_pos heS]
      exact Classical.choose_spec heS
    have hf_inj : Set.InjOn f (T : Set (Sym2 V)) := by
      intro e₁ he₁ e₂ he₂ heq
      have he₁_m : e₁ ∈ M := Finset.mem_of_mem_erase (Finset.mem_filter.mp (hTS he₁)).1
      have he₂_m : e₂ ∈ M := Finset.mem_of_mem_erase (Finset.mem_filter.mp (hTS he₂)).1
      exact hM.2 e₁ he₁_m e₂ he₂_m (f e₁) (hf_spec e₁ he₁).1 (heq ▸ (hf_spec e₂ he₂).1)
    refine ⟨T.image f, ⟨?_, ?_⟩, ?_⟩
    · intro u hu
      obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp hu
      have he_er := (Finset.mem_filter.mp (hTS heT)).1
      exact ⟨mem_MVerts_iff.mpr ⟨e, he_er, (hf_spec e heT).1⟩, (hf_spec e heT).2⟩
    · intro u hu v hv heq
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hv
      have he₁_m : e₁ ∈ M := Finset.mem_of_mem_erase (Finset.mem_filter.mp (hTS he₁)).1
      have he₂_m : e₂ ∈ M := Finset.mem_of_mem_erase (Finset.mem_filter.mp (hTS he₂)).1
      have h1 : s(f e₁, mate M (f e₁)) = e₁ :=
        hM.2 _ (mate_spec (mem_MVerts_iff.mpr ⟨e₁, he₁_m, (hf_spec e₁ he₁).1⟩)) _ he₁_m
          (f e₁) (Sym2.mem_mk_left _ _) (hf_spec e₁ he₁).1
      have h2 : s(f e₂, mate M (f e₂)) = e₂ :=
        hM.2 _ (mate_spec (mem_MVerts_iff.mpr ⟨e₂, he₂_m, (hf_spec e₂ he₂).1⟩)) _ he₂_m
          (f e₂) (Sym2.mem_mk_left _ _) (hf_spec e₂ he₂).1
      rw [h1, h2] at heq
      rw [heq]
    · rw [Finset.card_image_of_injOn hf_inj, hTcard]
  rcases (by omega : k ≤ S0.card ∨ k ≤ S1.card) with h0 | h1
  · obtain ⟨W, hW, hWc⟩ := mk_from hx₀_mv (by simpa [S0, M_rest, he₀_eq] using h0)
    exact ⟨x₀, hx₀_mv, W, hW, hWc⟩
  · have he₀_eq' : e₀ = s(mate M x₀, mate M (mate M x₀)) := by
      rw [mate_mate hM hx₀_mv, Sym2.eq_swap]; exact he₀_eq
    obtain ⟨W, hW, hWc⟩ := mk_from (mate_mem_MVerts hx₀_mv) (by simpa [S1, M_rest, he₀_eq'] using h1)
    exact ⟨mate M x₀, mate_mem_MVerts hx₀_mv, W, hW, hWc⟩

/-- **Corrected CCKP Lemma 4.3 (positive form, `StrongAdj`):**
    If `M` is a matching and strong clique of `G` with `M.card = 2 * k` and `3 ≤ k`,
    then `G` contains a simple cycle (`Walk.IsCycle`) of length `2 * k`. -/
theorem cckp_lemma43 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k)
    (hM : IsMatchingSet G M)
    (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  by_contra hC2k
  obtain ⟨x, hx, W, hW, hWcard⟩ := exists_large_transversal hk hM hS hcard
  have hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := fun u hu v hv huv =>
    hC2k (claim44_transversal_indep hk hM hS hcard hx hW ⟨u, hu, v, hv, huv⟩)
  have hW'_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj (mate M u) (mate M v) := fun u hu v hv huv =>
    hC2k (claim46_transversal_indep hk hM hS hcard hx hW (by omega) ⟨u, hu, v, hv, huv⟩)
  exact hC2k (bipartite_matching_cycle hk hM hS hx hW.1 hW.2 hWcard hW_indep hW'_indep)

/-- **Corrected CCKP Lemma 4.3 (contrapositive, `StrongAdj` form, `M ⊆ C`):**
    In any `C_{2k}`-free graph (`k ≥ 3`), every matching `M ⊆ C` inside a strong clique `C`
    has cardinality at most `2 * k - 1`. -/
theorem cckp_lemma43_card_le {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 V))
    (hC : IsStrongCliqueSet G C)
    (hMC : M ⊆ C)
    (hM : IsMatchingSet G M) :
    M.card ≤ 2 * k - 1 := by
  by_contra hlt
  have hge : 2 * k ≤ M.card := by omega
  obtain ⟨M₀, hM₀_sub, hM₀_card⟩ := Finset.exists_subset_card_eq hge
  exact hC2k (cckp_lemma43 hk (hM.subset hM₀_sub) (hC.subset (hM₀_sub.trans hMC)) hM₀_card)

/-- **Headline Pure-Mathlib Statement (general vertex type `V`, `lineGraph.edist ≤ 2`):**
    No custom definitions appear in the statement except `M` being pairwise vertex-disjoint
    edges inside `C` (written directly inline so zero definition-audit indirection exists!). -/
theorem cckp_lemma43_mathlib {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hMC : M ⊆ C)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ 2 * k - 1 := by
  have hC_sc : IsStrongCliqueSet G C := by
    refine ⟨hC_edges, fun e₁ he₁ e₂ he₂ => ?_⟩
    exact (strongAdj_iff_lineGraph_edist_le_two G
      ⟨e₁, hC_edges e₁ he₁⟩ ⟨e₂, hC_edges e₂ he₂⟩).mpr
      (hC_strong e₁ he₁ e₂ he₂ (hC_edges e₁ he₁) (hC_edges e₂ he₂))
  have hM_set : IsMatchingSet G M := ⟨fun e he => hC_edges e (hMC he), hM_disj⟩
  exact cckp_lemma43_card_le G hk hC2k C M hC_sc hMC hM_set

/-- **Exact `SoundnessC6_D5`-Style `SimpleGraph (Fin N)` Specialization:**
    Directly matches the signature style of `d5_batch/SoundnessC6_D5.lean`. -/
theorem cckp_lemma43_fin {N k : ℕ} (G : SimpleGraph (Fin N)) (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hMC : M ⊆ C)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : Fin N, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ 2 * k - 1 :=
  cckp_lemma43_mathlib G hk hC2k C M hC_edges hC_strong hMC hM_disj

/-- **Mathlib `SimpleGraph.Subgraph.IsMatching` Form (ready for Direction D Step 2 Tutte–Berge):**
    Any matching subgraph `S` whose edge set is contained in a strong clique `C` of a `C_{2k}`-free
    graph (`k ≥ 3`) has at most `2 * k - 1` edges. -/
theorem cckp_lemma43_subgraph {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (S : G.Subgraph) (hS : S.IsMatching)
    (hSC : S.edgeSet ⊆ (C : Set (Sym2 V))) :
    (C.filter fun e => e ∈ S.edgeSet).card ≤ 2 * k - 1 := by
  let _ := hSC
  let M := C.filter fun e => e ∈ S.edgeSet
  have hMC : M ⊆ C := Finset.filter_subset _ C
  have hM_set : IsMatchingSet G M :=
    isMatchingSet_of_subgraph_isMatching hS (fun e he => (Finset.mem_filter.mp he).2)
  have hC_sc : IsStrongCliqueSet G C := by
    refine ⟨hC_edges, fun e₁ he₁ e₂ he₂ => ?_⟩
    exact (strongAdj_iff_lineGraph_edist_le_two G
      ⟨e₁, hC_edges e₁ he₁⟩ ⟨e₂, hC_edges e₂ he₂⟩).mpr
      (hC_strong e₁ he₁ e₂ he₂ (hC_edges e₁ he₁) (hC_edges e₂ he₂))
  exact cckp_lemma43_card_le G hk hC2k C M hC_sc hMC hM_set

#print axioms claim46_edge_primes
#print axioms claim46_transversal_indep
#print axioms exists_large_transversal
#print axioms cckp_lemma43
#print axioms cckp_lemma43_card_le
#print axioms cckp_lemma43_mathlib
#print axioms cckp_lemma43_fin
#print axioms cckp_lemma43_subgraph

end CCKP43
