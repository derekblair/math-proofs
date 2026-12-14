/-
  `LD7/CaseU4_Classify.lean`: Complete classification (`FourVertClass`) of 4-vertex graphs `G[U]`
  with `|E(G[U])| ≤ 4`, plus quad permutation and degree-in-`U` helpers.
-/

import LD8.CaseU4_Cases_D8

namespace LD7

open scoped Classical
open SimpleGraph LD8

lemma quad_perm2_d7 {V : Type*} {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d}) :
    U = {b, a, c, d} := by
  rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma quad_perm3_d7 {V : Type*} {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d}) :
    U = {c, a, b, d} := by
  rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma quad_perm4_d7 {V : Type*} {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d}) :
    U = {d, a, b, c} := by
  rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma degIn_quad_a_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V} {a b c d : V}
    (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (G.neighborFinset a ∩ U).card =
      (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) := by
  rw [hU]; exact card_nbr_quad_ld8 G hab hac had hbc hbd hcd

lemma degIn_quad_b_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V} {a b c d : V}
    (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (G.neighborFinset b ∩ U).card =
      (if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) := by
  rw [quad_perm2_d7 hU, card_nbr_quad_ld8 G hab.symm hbc hbd hac had hcd, G.adj_comm a b]

lemma degIn_quad_c_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V} {a b c d : V}
    (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (G.neighborFinset c ∩ U).card =
      (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj c d then 1 else 0) := by
  rw [quad_perm3_d7 hU, card_nbr_quad_ld8 G hac.symm hbc.symm hcd hab had hbd, G.adj_comm a c, G.adj_comm b c]

lemma degIn_quad_d_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V} {a b c d : V}
    (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (G.neighborFinset d ∩ U).card =
      (if G.Adj a d then 1 else 0) + (if G.Adj b d then 1 else 0) + (if G.Adj c d then 1 else 0) := by
  rw [quad_perm4_d7 hU, card_nbr_quad_ld8 G had.symm hbd.symm hcd.symm hab hac hbc,
    G.adj_comm a d, G.adj_comm b d, G.adj_comm c d]

/-- Complete structural classification of 4-vertex induced graphs `G[U]` with at most `4` edges. -/
inductive FourVertClass {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop
  | c_4K1 (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (hn_ab : ¬G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
      (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
  | c_K2_2K1 (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he_ab : G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
      (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
  | c_2K2 (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he_ab : G.Adj a b) (he_cd : G.Adj c d)
      (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d) (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d)
  | c_P3_K1 (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he_ab : G.Adj a b) (he_bc : G.Adj b c)
      (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
  | c_P4 (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he_ab : G.Adj a b) (he_bc : G.Adj b c) (he_cd : G.Adj c d)
      (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d) (hn_bd : ¬G.Adj b d)
  | c_K3_K1 (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he_ab : G.Adj a b) (he_ac : G.Adj a c) (he_bc : G.Adj b c)
      (hn_ad : ¬G.Adj a d) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
  | c_K13 (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he_ab : G.Adj a b) (he_ac : G.Adj a c) (he_ad : G.Adj a d)
      (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
  | c_C4 (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he_ab : G.Adj a b) (he_bc : G.Adj b c) (he_cd : G.Adj c d) (he_ad : G.Adj a d)
      (hn_ac : ¬G.Adj a c) (hn_bd : ¬G.Adj b d)
  | c_paw (a b c d : V) (hU : U = {a, b, c, d})
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he_ab : G.Adj a b) (he_ac : G.Adj a c) (he_bc : G.Adj b c) (he_ad : G.Adj a d)
      (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)

private lemma pair_from_erase1 {V : Type*} {U : Finset V} (hU4 : U.card = 4)
    {a : V} (ha : a ∈ U) :
    ∃ b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ U = {a, b, c, d} := by
  have hcard3 : (U.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hU4]
  obtain ⟨b, c, d, hbc, hbd, hcd, hs⟩ := Finset.card_eq_three.mp hcard3
  have hmem : ∀ x ∈ ({b, c, d} : Finset V), a ≠ x := fun x hx heq =>
    (Finset.mem_erase.mp (hs ▸ hx)).1 heq.symm
  have hUs : U = insert a (U.erase a) := (Finset.insert_erase ha).symm
  exact ⟨b, c, d, hmem b (by simp), hmem c (by simp), hmem d (by simp),
    hbc, hbd, hcd, hUs ▸ hs ▸ rfl⟩

private lemma unpack_four_finset {V : Type*} {U : Finset V} (hU4 : U.card = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ U = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨b, c, d, rest⟩ := pair_from_erase1 hU4 ha
  exact ⟨a, b, c, d, rest⟩

private lemma pair_from_erase2 {V : Type*} {U : Finset V} (hU4 : U.card = 4)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) :
    ∃ w z, u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z ∧ U = {u, v, w, z} := by
  have hv1 : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hcard2 : ((U.erase u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hu, hU4]
  obtain ⟨w, z, hwz, heq⟩ := Finset.card_eq_two.mp hcard2
  have hwU : w ∈ (U.erase u).erase v := heq ▸ Finset.mem_insert_self w _
  have hzU : z ∈ (U.erase u).erase v := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  have huw : u ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hwU).2).1.symm
  have hvw : v ≠ w := (Finset.mem_erase.mp hwU).1.symm
  have huz : u ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hzU).2).1.symm
  have hvz : v ≠ z := (Finset.mem_erase.mp hzU).1.symm
  refine ⟨w, z, huw, huz, hvw, hvz, hwz, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · have hx2 : x ∈ ({w, z} : Finset V) :=
          heq ▸ Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
        rcases Finset.mem_insert.mp hx2 with hxw | hxz
        · exact Or.inr (Or.inr (Or.inl hxw))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hxz)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact hu
    · exact hv
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hwU).2).2
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzU).2).2

private lemma exists_adj_of_pos_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    (hpos : 0 < (G.induce (U : Set V)).edgeFinset.card) :
    ∃ u v, u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ G.Adj u v := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x.1 y.1 := (G.induce (U : Set V)).mem_edgeFinset.mp he
    exact ⟨x.1, y.1, x.2, y.2, hadj.ne, hadj⟩

private lemma classify_e2 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V}
    (hU4 : U.card = 4) (he2 : (G.induce (U : Set V)).edgeFinset.card = 2) :
    FourVertClass G U := by
  have hpos : 0 < (G.induce (U : Set V)).edgeFinset.card := by rw [he2]; decide
  obtain ⟨u, v, hu, hv, huv, huv_adj⟩ := exists_adj_of_pos_edgeFinset hpos
  obtain ⟨w, z, huw, huz, hvw, hvz, hwz, hU⟩ := pair_from_erase2 hU4 hu hv huv
  have hf := quad_edge_formula_ld8 G hU huv huw huz hvw hvz hwz
  rw [he2, if_pos huv_adj] at hf
  by_cases hwz_adj : G.Adj w z
  · exact FourVertClass.c_2K2 u v w z hU huv huw huz hvw hvz hwz huv_adj hwz_adj
      (fun h => by simp only [if_pos h, if_pos hwz_adj] at hf; omega)
      (fun h => by simp only [if_pos h, if_pos hwz_adj] at hf; omega)
      (fun h => by simp only [if_pos h, if_pos hwz_adj] at hf; omega)
      (fun h => by simp only [if_pos h, if_pos hwz_adj] at hf; omega)
  · rw [if_neg hwz_adj] at hf
    by_cases huw_adj : G.Adj u w
    · exact FourVertClass.c_P3_K1 w u v z (quad_perm3_d7 hU) huw.symm hvw.symm hwz
        huv huz hvz huw_adj.symm huv_adj
        (fun h => by simp only [if_pos huw_adj, if_pos h.symm] at hf; omega)
        hwz_adj
        (fun h => by simp only [if_pos huw_adj, if_pos h] at hf; omega)
        (fun h => by simp only [if_pos huw_adj, if_pos h] at hf; omega)
    · rw [if_neg huw_adj] at hf
      by_cases huz_adj : G.Adj u z
      · exact FourVertClass.c_P3_K1 z u v w (quad_perm4_d7 hU) huz.symm hvz.symm hwz.symm
          huv huw hvw huz_adj.symm huv_adj
          (fun h => by simp only [if_pos huz_adj, if_pos h.symm] at hf; omega)
          (fun h => hwz_adj h.symm)
          huw_adj
          (fun h => by simp only [if_pos huz_adj, if_pos h] at hf; omega)
      · rw [if_neg huz_adj] at hf
        by_cases hvw_adj : G.Adj v w
        · exact FourVertClass.c_P3_K1 u v w z hU huv huw huz hvw hvz hwz huv_adj hvw_adj
            huw_adj huz_adj (fun h => by simp only [if_pos hvw_adj, if_pos h] at hf; omega) hwz_adj
        · rw [if_neg hvw_adj] at hf
          have hvz_adj : G.Adj v z := by by_contra h; rw [if_neg h] at hf; omega
          exact FourVertClass.c_P3_K1 u v z w (by rw [hU]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
            huv huz huw hvz hvw hwz.symm huv_adj hvz_adj huz_adj huw_adj hvw_adj (fun h => hwz_adj h.symm)

private lemma classify_e3_deg2 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V}
    (hU4 : U.card = 4) (he3 : (G.induce (U : Set V)).edgeFinset.card = 3)
    (h_le2 : ∀ x ∈ U, (G.neighborFinset x ∩ U).card ≤ 2)
    (h_ge1 : ∀ x ∈ U, 1 ≤ (G.neighborFinset x ∩ U).card) : FourVertClass G U := by
  obtain ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, hU⟩ := unpack_four_finset hU4
  have hsum := sum_deg_inter_eq_twice_card_induce_ld8 G U
  rw [sum_quad_eq_ld8 (fun u => (G.neighborFinset u ∩ U).card) hU h12 h13 h14 h23 h24 h34, he3] at hsum
  have hb_ex : ∃ b ∈ U, (G.neighborFinset b ∩ U).card = 2 := by
    by_contra hnone; push Not at hnone
    have hk : ∀ x ∈ U, (G.neighborFinset x ∩ U).card ≤ 1 := fun x hx =>
      Nat.lt_succ_iff.mp (lt_of_le_of_ne (h_le2 x hx) (hnone x hx))
    have k1 := hk x₁ (hU ▸ by simp); have k2 := hk x₂ (hU ▸ by simp)
    have k3 := hk x₃ (hU ▸ by simp); have k4 := hk x₄ (hU ▸ by simp)
    omega
  obtain ⟨b, hbU, hdb⟩ := hb_ex
  obtain ⟨a, haU, hab, hba⟩ : ∃ u ∈ U, u ≠ b ∧ G.Adj b u := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset b ∩ U).card)
    have hu' := Finset.mem_inter.mp hu
    have hu_adj := (G.mem_neighborFinset b u).mp hu'.1
    exact ⟨u, hu'.2, hu_adj.ne.symm, hu_adj⟩
  obtain ⟨c, d, hbc, hbd, hac, had, hcd, hU'⟩ := pair_from_erase2 hU4 hbU haU hab.symm
  have hdb_q := degIn_quad_a_d7 G hU' hab.symm hbc hbd hac had hcd
  rw [hdb, if_pos hba] at hdb_q
  have finish_p4 : ∀ {a₁ b₁ c₁ d₁ : V} (hU1 : U = {a₁, b₁, c₁, d₁})
      (hab1 : a₁ ≠ b₁) (hac1 : a₁ ≠ c₁) (had1 : a₁ ≠ d₁) (hbc1 : b₁ ≠ c₁) (hbd1 : b₁ ≠ d₁) (hcd1 : c₁ ≠ d₁),
      G.Adj a₁ b₁ → G.Adj b₁ c₁ → ¬G.Adj b₁ d₁ → G.Adj c₁ d₁ ∨ G.Adj a₁ d₁ → FourVertClass G U :=
    fun {a₁ b₁ c₁ d₁} hU1 hab1 hac1 had1 hbc1 hbd1 hcd1 eab ebc nbd h_cd_ad => by
      have hform := quad_edge_formula_ld8 G hU1 hab1 hac1 had1 hbc1 hbd1 hcd1
      rw [he3, if_pos eab, if_pos ebc, if_neg nbd] at hform
      rcases h_cd_ad with ecd | ead
      · exact FourVertClass.c_P4 a₁ b₁ c₁ d₁ hU1 hab1 hac1 had1 hbc1 hbd1 hcd1 eab ebc ecd
          (fun h => by simp only [if_pos ecd, if_pos h] at hform; omega)
          (fun h => by simp only [if_pos ecd, if_pos h] at hform; omega) nbd
      · have hU2 : U = {d₁, a₁, b₁, c₁} := quad_perm4_d7 hU1
        exact FourVertClass.c_P4 d₁ a₁ b₁ c₁ hU2 had1.symm hbd1.symm hcd1.symm hab1 hac1 hbc1
          ead.symm eab ebc
          (fun h => nbd h.symm)
          (fun h => by simp only [if_pos ead, if_pos h.symm] at hform; omega)
          (fun h => by simp only [if_pos ead, if_pos h] at hform; omega)
  by_cases hbc_adj : G.Adj b c
  · have hbd_n : ¬G.Adj b d := fun h => by rw [if_pos hbc_adj, if_pos h] at hdb_q; omega
    have hU1 : U = {a, b, c, d} := quad_perm2_d7 hU'
    have hdd := degIn_quad_d_d7 G hU1 hab hac had hbc hbd hcd
    rw [if_neg hbd_n] at hdd
    have hd_ge := h_ge1 d (hU1 ▸ by simp)
    have hcd_ad : G.Adj c d ∨ G.Adj a d := by
      by_cases h1 : G.Adj c d; exact Or.inl h1
      by_cases h2 : G.Adj a d; exact Or.inr h2
      rw [if_neg h1, if_neg h2] at hdd; omega
    exact finish_p4 hU1 hab hac had hbc hbd hcd hba.symm hbc_adj hbd_n hcd_ad
  · have hbd_adj : G.Adj b d := by by_contra h; rw [if_neg hbc_adj, if_neg h] at hdb_q; omega
    have hU1 : U = {a, b, d, c} := by rw [hU']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hdc := degIn_quad_d_d7 G hU1 hab had hac hbd hbc hcd.symm
    rw [if_neg hbc_adj] at hdc
    have hc_ge := h_ge1 c (hU1 ▸ by simp)
    have hdc_ac : G.Adj d c ∨ G.Adj a c := by
      by_cases h1 : G.Adj d c; exact Or.inl h1
      by_cases h2 : G.Adj a c; exact Or.inr h2
      rw [if_neg h1, if_neg h2] at hdc; omega
    exact finish_p4 hU1 hab had hac hbd hbc hcd.symm hba.symm hbd_adj hbc_adj hdc_ac

private lemma classify_e3 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V}
    (hU4 : U.card = 4) (he3 : (G.induce (U : Set V)).edgeFinset.card = 3) :
    FourVertClass G U := by
  by_cases hex3 : ∃ a ∈ U, (G.neighborFinset a ∩ U).card = 3
  · obtain ⟨a, haU, hda⟩ := hex3
    obtain ⟨b, c, d, hab, hac, had, hbc, hbd, hcd, hU⟩ := pair_from_erase1 hU4 haU
    have hdq := degIn_quad_a_d7 G hU hab hac had hbc hbd hcd; rw [hda] at hdq
    have eab : G.Adj a b := by by_contra h; rw [if_neg h] at hdq; split_ifs at hdq <;> omega
    have eac : G.Adj a c := by by_contra h; rw [if_neg h] at hdq; split_ifs at hdq <;> omega
    have ead : G.Adj a d := by by_contra h; rw [if_neg h] at hdq; split_ifs at hdq; omega
    have hform := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [he3, if_pos eab, if_pos eac, if_pos ead] at hform
    exact FourVertClass.c_K13 a b c d hU hab hac had hbc hbd hcd eab eac ead
      (fun h => by simp only [if_pos h] at hform; omega)
      (fun h => by simp only [if_pos h] at hform; omega)
      (fun h => by simp only [if_pos h] at hform; omega)
  · push Not at hex3
    have hle2 : ∀ x ∈ U, (G.neighborFinset x ∩ U).card ≤ 2 := fun x hx => by
      have h1 : (G.neighborFinset x ∩ U).card ≤ 3 := by
        have : G.neighborFinset x ∩ U ⊆ U.erase x := fun w hw => by
          have hw' := Finset.mem_inter.mp hw
          exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp hw'.1).ne.symm, hw'.2⟩
        have := Finset.card_le_card this; rw [Finset.card_erase_of_mem hx, hU4] at this; exact this
      have := hex3 x hx; omega
    by_cases hex0 : ∃ d ∈ U, (G.neighborFinset d ∩ U).card = 0
    · obtain ⟨d, hdU, hdd⟩ := hex0
      obtain ⟨a, b, c, hda, hdb, hdc, hab, hac, hbc, hU_raw⟩ := pair_from_erase1 hU4 hdU
      have hUw : U = {a, b, c, d} := by rw [hU_raw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hdq := degIn_quad_d_d7 G hUw hab hac hda.symm hbc hdb.symm hdc.symm; rw [hdd] at hdq
      have nad : ¬G.Adj a d := fun h => by simp only [if_pos h] at hdq; omega
      have nbd : ¬G.Adj b d := fun h => by simp only [if_pos h] at hdq; omega
      have ncd : ¬G.Adj c d := fun h => by simp only [if_pos h] at hdq; omega
      have hform := quad_edge_formula_ld8 G hUw hab hac hda.symm hbc hdb.symm hdc.symm
      rw [he3, if_neg nad, if_neg nbd, if_neg ncd] at hform
      have eab : G.Adj a b := by by_contra h; rw [if_neg h] at hform; split_ifs at hform <;> omega
      have eac : G.Adj a c := by by_contra h; rw [if_neg h] at hform; split_ifs at hform <;> omega
      have ebc : G.Adj b c := by by_contra h; rw [if_neg h] at hform; split_ifs at hform; omega
      exact FourVertClass.c_K3_K1 a b c d hUw hab hac hda.symm hbc hdb.symm hdc.symm eab eac ebc nad nbd ncd
    · push Not at hex0
      exact classify_e3_deg2 G hU4 he3 hle2 (fun x hx => Nat.pos_of_ne_zero (hex0 x hx))

private lemma classify_e4 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V}
    (hU4 : U.card = 4) (he4 : (G.induce (U : Set V)).edgeFinset.card = 4) :
    FourVertClass G U := by
  by_cases hex1 : ∃ w ∈ U, (G.neighborFinset w ∩ U).card ≤ 1
  · obtain ⟨w, hwU, hdw⟩ := hex1
    obtain ⟨x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, hU_raw⟩ := pair_from_erase1 hU4 hwU
    have hUw : U = {x, y, z, w} := by rw [hU_raw]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hdq := degIn_quad_d_d7 G hUw hxy hxz hwx.symm hyz hwy.symm hwz.symm
    have hform := quad_edge_formula_ld8 G hUw hxy hxz hwx.symm hyz hwy.symm hwz.symm
    rw [he4] at hform
    have h_tri : ∀ {a₁ b₁ c₁ : V} (hUa : U = {a₁, b₁, c₁, w}),
        a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ w → b₁ ≠ c₁ → b₁ ≠ w → c₁ ≠ w →
        G.Adj a₁ w → ¬G.Adj b₁ w → ¬G.Adj c₁ w → FourVertClass G U :=
      fun {a₁ b₁ c₁} hUa h12 h13 h1w h23 h2w h3w e1w n2w n3w => by
        have hf := quad_edge_formula_ld8 G hUa h12 h13 h1w h23 h2w h3w
        rw [he4, if_pos e1w, if_neg n2w, if_neg n3w] at hf
        have e12 : G.Adj a₁ b₁ := by by_contra h; rw [if_neg h] at hf; split_ifs at hf <;> omega
        have e13 : G.Adj a₁ c₁ := by by_contra h; rw [if_neg h] at hf; split_ifs at hf <;> omega
        have e23 : G.Adj b₁ c₁ := by by_contra h; rw [if_neg h] at hf; split_ifs at hf; omega
        exact FourVertClass.c_paw a₁ b₁ c₁ w hUa h12 h13 h1w h23 h2w h3w e12 e13 e23 e1w n2w n3w
    by_cases exw : G.Adj x w
    · exact h_tri hUw hxy hxz hwx.symm hyz hwy.symm hwz.symm exw
        (fun h => by simp only [if_pos exw, if_pos h] at hdq; omega)
        (fun h => by simp only [if_pos exw, if_pos h] at hdq; omega)
    · by_cases eyw : G.Adj y w
      · exact h_tri (quad_perm2_d7 hUw) hxy.symm hyz hwy.symm hxz hwx.symm hwz.symm eyw
          (fun h => by simp only [if_pos eyw, if_pos h] at hdq; omega)
          (fun h => by simp only [if_pos eyw, if_pos h] at hdq; omega)
      · have ezw : G.Adj z w := by by_contra h; rw [if_neg exw, if_neg eyw, if_neg h] at hdq hform; split_ifs at hform <;> omega
        exact h_tri (quad_perm3_d7 hUw) hxz.symm hyz.symm hwz.symm hxy hwx.symm hwy.symm ezw exw eyw
  · push Not at hex1
    obtain ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, hU'⟩ := unpack_four_finset hU4
    have hsum := sum_deg_inter_eq_twice_card_induce_ld8 G U
    rw [sum_quad_eq_ld8 (fun u => (G.neighborFinset u ∩ U).card) hU' h12 h13 h14 h23 h24 h34, he4] at hsum
    have h2_1 := hex1 x₁ (hU' ▸ by simp); have h2_2 := hex1 x₂ (hU' ▸ by simp)
    have h2_3 := hex1 x₃ (hU' ▸ by simp); have h2_4 := hex1 x₄ (hU' ▸ by simp)
    have hd1 : (G.neighborFinset x₁ ∩ U).card = 2 := by omega
    have hd2 : (G.neighborFinset x₂ ∩ U).card = 2 := by omega
    have hd3 : (G.neighborFinset x₃ ∩ U).card = 2 := by omega
    have hd4 : (G.neighborFinset x₄ ∩ U).card = 2 := by omega
    have c4_of : ∀ {a b c d : V} (hUc : U = {a, b, c, d}),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        G.Adj a b → G.Adj a d → ¬G.Adj a c → (G.neighborFinset c ∩ U).card = 2 →
        (G.neighborFinset b ∩ U).card = 2 → FourVertClass G U :=
      fun {a b c d} hUc hab hac had hbc hbd hcd eab ead nac hdc hdb => by
        have hqc := degIn_quad_c_d7 G hUc hab hac had hbc hbd hcd; rw [hdc, if_neg nac] at hqc
        have ebc : G.Adj b c := by by_contra h; rw [if_neg h] at hqc; split_ifs at hqc <;> omega
        have ecd : G.Adj c d := by by_contra h; rw [if_neg h] at hqc; split_ifs at hqc; omega
        have hqb := degIn_quad_b_d7 G hUc hab hac had hbc hbd hcd; rw [hdb, if_pos eab, if_pos ebc] at hqb
        have nbd : ¬G.Adj b d := fun h => by rw [if_pos h] at hqb; omega
        exact FourVertClass.c_C4 a b c d hUc hab hac had hbc hbd hcd eab ebc ecd ead nac nbd
    have hq1 := degIn_quad_a_d7 G hU' h12 h13 h14 h23 h24 h34; rw [hd1] at hq1
    by_cases h13n : G.Adj x₁ x₃
    · by_cases h14n : G.Adj x₁ x₄
      · have n12 : ¬G.Adj x₁ x₂ := fun h => by rw [if_pos h, if_pos h13n, if_pos h14n] at hq1; omega
        exact c4_of (by rw [hU']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          h13 h12 h14 h23.symm h34 h24 h13n h14n n12 hd2 hd3
      · have e12 : G.Adj x₁ x₂ := by by_contra h; rw [if_neg h, if_pos h13n, if_neg h14n] at hq1; omega
        exact c4_of (by rw [hU']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          h12 h14 h13 h24 h23 h34.symm e12 h13n h14n hd4 hd2
    · have e12 : G.Adj x₁ x₂ := by by_contra h; rw [if_neg h, if_neg h13n] at hq1; split_ifs at hq1 <;> omega
      have e14 : G.Adj x₁ x₄ := by by_contra h; rw [if_neg h13n, if_neg h] at hq1; split_ifs at hq1; omega
      exact c4_of hU' h12 h13 h14 h23 h24 h34 e12 e14 h13n hd3 hd2

/-- Any 4-vertex `G[U]` with `|E(G[U])| ≤ 4` belongs to one of the 9 exact graph classes. -/
theorem classify_four_vert_le4 {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V}
    (hU4 : U.card = 4) (he4 : (G.induce (U : Set V)).edgeFinset.card ≤ 4) :
    FourVertClass G U := by
  have he_cases : (G.induce (U : Set V)).edgeFinset.card = 0 ∨
      (G.induce (U : Set V)).edgeFinset.card = 1 ∨
      (G.induce (U : Set V)).edgeFinset.card = 2 ∨
      (G.induce (U : Set V)).edgeFinset.card = 3 ∨
      (G.induce (U : Set V)).edgeFinset.card = 4 := by omega
  rcases he_cases with h0 | h1 | h2 | h3 | h4
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hU⟩ := unpack_four_finset hU4
    have hf := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd; rw [h0] at hf
    exact FourVertClass.c_4K1 a b c d hU hab hac had hbc hbd hcd
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
  · have hpos : 0 < (G.induce (U : Set V)).edgeFinset.card := by rw [h1]; decide
    obtain ⟨a, b, ha, hb, hab, he_ab⟩ := exists_adj_of_pos_edgeFinset hpos
    obtain ⟨c, d, hac, had, hbc, hbd, hcd, hU⟩ := pair_from_erase2 hU4 ha hb hab
    have hf := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd; rw [h1, if_pos he_ab] at hf
    exact FourVertClass.c_K2_2K1 a b c d hU hab hac had hbc hbd hcd he_ab
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
      (fun h => by simp only [if_pos h] at hf; omega)
  · exact classify_e2 G hU4 h2
  · exact classify_e3 G hU4 h3
  · exact classify_e4 G hU4 h4

end LD7
