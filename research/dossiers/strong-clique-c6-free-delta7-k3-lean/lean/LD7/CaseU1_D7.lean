/-
  `LD7/CaseU1_D7.lean`: Barrier 2 (`|U| ∈ {0, 1}`, `Δ = 7`) `h₇ = (0, 3, 7, 14, 18, 25)` definitions
  and Lemma D8 up to `t = 4` (`n ≤ 9`, `|E(F)| ≤ 18`) (`PROOF_1D_D7.md` §3.3).
-/

import LD7.ExtR3_Tools
import LD8.CaseU_Le2_Tools
import LD8.CaseU_Le2_D8
import Mathlib.Data.Finset.Max

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

def h7 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 7
  | 3 => 14
  | 4 => 18
  | _ => 25

lemma h7_superadditive {a b : ℕ} (hab : a + b ≤ 5) : h7 a + h7 b ≤ h7 (a + b) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | omega | decide

lemma h7_mono {a b : ℕ} (h : a ≤ b) : h7 a ≤ h7 b := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a) with
    rfl | rfl | rfl | rfl | rfl | ha5 <;>
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b) with
    rfl | rfl | rfl | rfl | rfl | hb5
  all_goals try omega
  all_goals try decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h7]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h7]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h7]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h7]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h7]
  · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le' ha5
    obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le' hb5
    simp [h7]

/-- Helper reused across `CaseU1_D7`, `CaseU0_D7`, `CaseU2_K4K4`: if `|E(F[S])| = (|S|).choose 2`,
    then `S` is a clique in `F`. -/
lemma complete_of_induce_edges_eq_choose2 {W : Type*} [Fintype W] (F : SimpleGraph W)
    {S : Finset W} (heq : (F.induce (S : Set W)).edgeFinset.card = S.card.choose 2) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → F.Adj x y := by
  intro x hx y hy hxy
  by_contra hn
  let G' : SimpleGraph (S : Set W) :=
    { Adj := fun a b => F.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)
      symm := ⟨fun a b h => by
        rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨hb, ha⟩)
        · exact Or.inr (Or.inl ⟨hb, ha⟩)⟩
      loopless := ⟨fun a h => by
        rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact F.loopless.irrefl a.1 h
        · exact hxy (ha.symm.trans hb)
        · exact hxy (hb.symm.trans ha)⟩ }
  have hsub : insert s(⟨x, hx⟩, ⟨y, hy⟩) (F.induce (S : Set W)).edgeFinset ⊆ G'.edgeFinset := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he_old
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · induction e using Sym2.ind with
      | _ a b =>
        have hadj : F.Adj a.1 b.1 := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he_old; exact he_old
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact Or.inl hadj
  have hnot : s(⟨x, hx⟩, ⟨y, hy⟩) ∉ (F.induce (S : Set W)).edgeFinset := fun h => by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h; exact hn h
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, heq] at hle
  have hk2 := G'.card_edgeFinset_le_card_choose_two
  have hcoe : Fintype.card (S : Set W) = S.card := Fintype.card_coe S
  rw [hcoe] at hk2
  omega

/-- Helper: for `u ∈ R`, `|(F.neighborFinset u ∩ N)| + |(F.neighborFinset u ∩ R)| ≤ F.degree u`. -/
lemma deg_split_NR_le {W : Type*} [Fintype W] (F : SimpleGraph W) {N R : Finset W}
    (hdisj : Disjoint N R) (u : W) :
    (F.neighborFinset u ∩ N).card + (F.neighborFinset u ∩ R).card ≤ F.degree u := by
  have hsub : (F.neighborFinset u ∩ N) ∪ (F.neighborFinset u ∩ R) ⊆ F.neighborFinset u :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hd : Disjoint (F.neighborFinset u ∩ N) (F.neighborFinset u ∩ R) :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, SimpleGraph.card_neighborFinset_eq_degree] at hle
  exact hle

/-- **Lemma D8 (`t = 4`, `PROOF_1D_D7.md` §3.3):** Any `{C₆, ExtR3}`-free graph `F` on `n ≤ 9`
    vertices with `Δ(F) ≤ 7` has `|E(F)| ≤ 18 = h₇(4)`. -/
theorem c6free_extR3_le9_edges_le_18 {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F)
    (hdeg7 : ∀ w : W, F.degree w ≤ 7) (hcard : Fintype.card W ≤ 9) :
    F.edgeFinset.card ≤ 18 := by
  by_cases hne : (Finset.univ : Finset W).Nonempty
  swap
  · have h0 : Fintype.card W = 0 := by
      rw [← Finset.card_univ, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    have hk2 := F.card_edgeFinset_le_card_choose_two
    rw [h0] at hk2
    have hc : Nat.choose 0 2 = 0 := by decide
    omega
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun w => F.degree w) hne
  have hdeg_le : ∀ w : W, F.degree w ≤ F.degree v := fun w => hv_max w (Finset.mem_univ w)
  have hdv7 : F.degree v ≤ 7 := hdeg7 v
  have hhand : 2 * F.edgeFinset.card ≤ Fintype.card W * F.degree v := by
    calc 2 * F.edgeFinset.card = ∑ w : W, F.degree w := (SimpleGraph.sum_degrees_eq_twice_card_edges F).symm
      _ ≤ ∑ _w : W, F.degree v := Finset.sum_le_sum fun w _ => hdeg_le w
      _ = Fintype.card W * F.degree v := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
  set N := F.neighborFinset v
  set R := (Finset.univ.erase v) \ N
  have hN_def : F.neighborFinset v = N := rfl
  have hdisj_NR : Disjoint N R := disjoint_sdiff_self_right
  have hN_card : N.card = F.degree v := F.card_neighborFinset_eq_degree v
  have hNR_card : N.card + R.card + 1 = Fintype.card W := by
    have hN_sub : N ⊆ Finset.univ.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨(F.ne_of_adj ((F.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ _⟩
    have h1 := Finset.card_sdiff_add_card_eq_card hN_sub
    have h2 := Finset.card_erase_of_mem (Finset.mem_univ v)
    rw [Finset.card_univ] at h2
    have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
    change R.card + N.card = (Finset.univ.erase v).card at h1
    omega
  have hdecomp := card_edgeFinset_decomp_at_vertex F v
  change F.edgeFinset.card = F.degree v + (F.induce (N : Set W)).edgeFinset.card +
    (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + (F.induce (R : Set W)).edgeFinset.card at hdecomp
  have hRR : (F.induce (R : Set W)).edgeFinset.card ≤ R.card.choose 2 := by
    have h := (F.induce (R : Set W)).card_edgeFinset_le_card_choose_two
    have hcoe : Fintype.card (R : Set W) = R.card := Fintype.card_coe R
    rwa [hcoe] at h
  have hNR_b := c6free_bipartite_NR_bound F hC6 v
  change (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 2 * R.card ∨
    (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + 4 ≤ N.card + 2 * R.card ∨
    (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + 1 ≤ N.card + R.card at hNR_b
  have hR_disj : ∀ r ∈ R, r ∉ insert v N := fun r hr h => by
    have hr' := Finset.mem_sdiff.mp hr
    rcases Finset.mem_insert.mp h with rfl | hN
    · exact Finset.notMem_erase r Finset.univ hr'.1
    · exact hr'.2 hN
  rcases (by omega : F.degree v ≤ 4 ∨ F.degree v = 5 ∨ F.degree v = 6 ∨ F.degree v = 7) with
    hd4 | hd5 | hd6 | hd7
  · have : Fintype.card W * F.degree v ≤ 9 * 4 := Nat.mul_le_mul hcard hd4
    omega
  · have hNN4 : (F.induce (N : Set W)).edgeFinset.card ≤ 4 := by
      have h := extR3_nbhd_edges_le_of_not_dvd3 hC6 hExt v (by change N.card % 3 ≠ 0; omega)
      change (F.induce (N : Set W)).edgeFinset.card + 1 ≤ N.card at h
      omega
    have hNR7 : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 7 := by omega
    by_cases hRR2 : (F.induce (R : Set W)).edgeFinset.card ≤ 2
    · omega
    · have hR3 : R.card = 3 := by
        by_contra hne3
        have hR2 : R.card ≤ 2 := by omega
        have hch' : R.card.choose 2 ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 hR2
        have hv : Nat.choose 2 2 = 1 := by decide
        omega
      have hc32 : Nat.choose 3 2 = 3 := by decide
      rw [hR3, hc32] at hRR
      have hRR3 : (F.induce (R : Set W)).edgeFinset.card = 3 := by omega
      have hRK3 := complete_of_induce_edges_eq_choose2 F (hR3.symm ▸ hc32 ▸ hRR3)
      have hPQ : IsP3Clique F R R := by
        refine ⟨Finset.Subset.rfl, Finset.card_pos.mp (by omega), fun r₁ hr₁ r₂ hr₂ hr12 => ?_⟩
        obtain ⟨r₃, hr₃⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, hr₂⟩),
            Finset.card_erase_of_mem hr₁, hR3]; omega : 0 < ((R.erase r₁).erase r₂).card)
        have hr32 := (Finset.mem_erase.mp hr₃).1
        have hr31 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₃).2).1
        have hr3R := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₃).2).2
        exact ⟨r₃, hr3R, hr31, hr32, hRK3 r₁ hr₁ r₃ hr3R hr31.symm, hRK3 r₃ hr3R r₂ hr₂ hr32⟩
      have hM3 : ∀ u ∈ R, (F.neighborFinset u ∩ N).card ≤ 3 := fun u hu => by
        have hdeg_u := hdeg_le u
        have hsp := deg_split_NR_le F hdisj_NR u
        have h2 : 2 ≤ (F.neighborFinset u ∩ R).card := by
          have hsub : R.erase u ⊆ F.neighborFinset u ∩ R := fun z hz =>
            Finset.mem_inter.mpr ⟨(F.mem_neighborFinset u z).mpr
              (hRK3 u hu z (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1.symm),
              Finset.mem_of_mem_erase hz⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hu, hR3] at hc; exact hc
        omega
      have hNR3 := c6free_p3_clique_nr_bound hC6 v hR_disj hPQ hM3
      change ∑ r ∈ R, (F.neighborFinset r ∩ N).card ≤ max R.card 3 at hNR3
      have hmax : max R.card 3 = 3 := by omega
      omega
  · have hRR1 : (F.induce (R : Set W)).edgeFinset.card ≤ 1 := by
      have hch : R.card.choose 2 ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 (by omega)
      have hv : Nat.choose 2 2 = 1 := by decide
      omega
    have h6_nbhd := extR3_nbhd_edges_le_six hC6 hExt v (by change N.card = 6; omega)
    change (F.induce (N : Set W)).edgeFinset.card ≤ 5 ∨
      ((F.induce (N : Set W)).edgeFinset.card = 6 ∧
        ∃ T₁ T₂ : Finset W, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = N ∧
          T₁.card = 3 ∧ T₂.card = 3 ∧
          (∀ x ∈ T₁, ∀ y ∈ T₁, x ≠ y → F.Adj x y) ∧
          (∀ x ∈ T₂, ∀ y ∈ T₂, x ≠ y → F.Adj x y)) at h6_nbhd
    rcases h6_nbhd with hNN5 | ⟨hNN6, T₁, T₂, _, hU, hT1, hT2, hK1, hK2⟩
    · by_cases hNN0 : (F.induce (N : Set W)).edgeFinset.card = 0
      · have hNR7 : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 7 := by omega
        omega
      · have hNR6 : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 6 := by
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (F.induce (N : Set W)).edgeFinset.card)
          have hadj0 : ∃ x ∈ N, ∃ y ∈ N, F.Adj x y := by
            induction e₀ using Sym2.ind with
            | _ x y => exact ⟨x.1, x.2, y.1, y.2, by
                rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₀; exact he₀⟩
          obtain ⟨x₀, hx₀N, y₀, hy₀N, hxy₀⟩ := hadj0
          have hle5 : ∀ r ∈ R, (F.neighborFinset r ∩ N).card ≤ 5 := fun r hr => by
            by_contra hge6
            have heq6 : F.neighborFinset r ∩ N = N :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            have hge3 : 3 ≤ (F.neighborFinset r ∩ F.neighborFinset v).card := by
              change 3 ≤ (F.neighborFinset r ∩ N).card; omega
            have hind := extR3_nr_indep hExt v r (hR_disj r hr) hge3
            exact hind x₀ (heq6 ▸ hx₀N) y₀ (heq6 ▸ hy₀N) hxy₀
          rcases (by omega : R.card = 0 ∨ R.card = 1 ∨ R.card = 2) with hR0 | hR1 | hR2
          · rw [Finset.card_eq_zero.mp hR0, Finset.sum_empty]; omega
          · obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp hR1
            have hr₁R : r₁ ∈ R := hr₁ ▸ Finset.mem_singleton_self r₁
            rw [hr₁, Finset.sum_singleton]; exact (hle5 r₁ hr₁R).trans (by omega)
          · obtain ⟨r₁, r₂, hr12, hReq⟩ := Finset.card_eq_two.mp hR2
            have hr₁R : r₁ ∈ R := hReq ▸ Finset.mem_insert_self r₁ {r₂}
            have hr₂R : r₂ ∈ R := hReq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
            rw [hReq, Finset.sum_pair hr12]
            by_cases h1 : 3 ≤ (F.neighborFinset r₁ ∩ N).card
            · by_cases h2 : 2 ≤ (F.neighborFinset r₂ ∩ N).card
              · have hdisj := c6free_nr_disjoint_of_ge3_ge2 hC6 v (hR_disj r₁ hr₁R) (hR_disj r₂ hr₂R)
                  hr12 h1 h2
                change Disjoint (F.neighborFinset r₁ ∩ N) (F.neighborFinset r₂ ∩ N) at hdisj
                have hle := Finset.card_le_card (Finset.union_subset
                  (Finset.inter_subset_right : F.neighborFinset r₁ ∩ N ⊆ N)
                  (Finset.inter_subset_right : F.neighborFinset r₂ ∩ N ⊆ N))
                rw [Finset.card_union_of_disjoint hdisj] at hle; omega
              · have := hle5 r₁ hr₁R; omega
            · by_cases h2 : 3 ≤ (F.neighborFinset r₂ ∩ N).card
              · by_cases h1_ge2 : 2 ≤ (F.neighborFinset r₁ ∩ N).card
                · have hdisj := c6free_nr_disjoint_of_ge3_ge2 hC6 v (hR_disj r₂ hr₂R) (hR_disj r₁ hr₁R)
                    hr12.symm h2 h1_ge2
                  change Disjoint (F.neighborFinset r₂ ∩ N) (F.neighborFinset r₁ ∩ N) at hdisj
                  have hle := Finset.card_le_card (Finset.union_subset
                    (Finset.inter_subset_right : F.neighborFinset r₂ ∩ N ⊆ N)
                    (Finset.inter_subset_right : F.neighborFinset r₁ ∩ N ⊆ N))
                  rw [Finset.card_union_of_disjoint hdisj] at hle; omega
                · have := hle5 r₂ hr₂R; omega
              · omega
        omega
    · have hT1_sub : T₁ ⊆ N := hU ▸ Finset.subset_union_left
      have hT2_sub : T₂ ⊆ N := hU ▸ Finset.subset_union_right
      have hNR4 : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 2 * R.card := by
        calc ∑ u ∈ R, (F.neighborFinset u ∩ N).card
            ≤ ∑ _u ∈ R, 2 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have h1 := extR3_k3_cap hExt v u (hR_disj u hu) hT1_sub hT1 hK1
              have h2 := extR3_k3_cap hExt v u (hR_disj u hu) hT2_sub hT2 hK2
              have hsub : F.neighborFinset u ∩ N ⊆
                  (F.neighborFinset u ∩ T₁) ∪ (F.neighborFinset u ∩ T₂) := by
                intro z hz
                have hz' := Finset.mem_inter.mp hz
                rcases Finset.mem_union.mp (hU.symm ▸ hz'.2) with h | h
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz'.1, h⟩)
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz'.1, h⟩)
              have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              omega
          _ = 2 * R.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
      omega
  · have hNN6 : (F.induce (N : Set W)).edgeFinset.card ≤ 6 := by
      have h := extR3_nbhd_edges_le_of_not_dvd3 hC6 hExt v (by change N.card % 3 ≠ 0; omega)
      change (F.induce (N : Set W)).edgeFinset.card + 1 ≤ N.card at h
      omega
    have hR1 : R.card ≤ 1 := by omega
    have hRR0 : (F.induce (R : Set W)).edgeFinset.card = 0 := by
      have hch : R.card.choose 2 ≤ Nat.choose 1 2 := Nat.choose_le_choose 2 hR1
      have hv : Nat.choose 1 2 = 0 := by decide
      omega
    rcases (by omega : R.card = 0 ∨ R.card = 1) with hR0 | hR1'
    · have hsum0 : ∑ u ∈ R, (F.neighborFinset u ∩ N).card = 0 := by
        rw [Finset.card_eq_zero.mp hR0, Finset.sum_empty]
      omega
    · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hR1'
      have hr₀R : r₀ ∈ R := hr₀ ▸ Finset.mem_singleton_self r₀
      have hr_sum : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) = (F.neighborFinset r₀ ∩ N).card := by
        rw [hr₀, Finset.sum_singleton]
      by_cases hle5 : (F.neighborFinset r₀ ∩ N).card ≤ 5
      · omega
      · have hp3 := c6free_R_card_one_p3free F hC6 v r₀ (hR_disj r₀ hr₀R)
          (by change 5 ≤ N.card; omega) (by change N.card ≤ (F.neighborFinset r₀ ∩ N).card + 1; omega)
        change 2 * (F.induce (N : Set W)).edgeFinset.card ≤ N.card at hp3
        have hle7 : (F.neighborFinset r₀ ∩ N).card ≤ 7 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
        omega

/-- **Lemma D8 (`t ≤ 4`, `PROOF_1D_D7.md` §3.3):** `{C₆, ExtR3}`-free edge bound `h₇` for `t ≤ 4`. -/
theorem c6free_extR3_card_edges_le_h7_le4 {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (hdeg7 : ∀ w : W, F.degree w ≤ 7)
    {t : ℕ} (ht : t ≤ 4) (hcard : Fintype.card W ≤ 2 * t + 1) :
    F.edgeFinset.card ≤ h7 t := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with
    rfl | rfl | rfl | rfl | rfl
  · have hk2 := F.card_edgeFinset_le_card_choose_two
    have hch : (Fintype.card W).choose 2 ≤ Nat.choose 1 2 := Nat.choose_le_choose 2 (by omega)
    have hv : Nat.choose 1 2 = 0 := by decide
    simp only [h7]; exact hk2.trans (hch.trans (le_of_eq hv))
  · have hk2 := F.card_edgeFinset_le_card_choose_two
    have hch : (Fintype.card W).choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (by omega)
    have hv : Nat.choose 3 2 = 3 := by decide
    simp only [h7]; exact hk2.trans (hch.trans (le_of_eq hv))
  · by_cases h5 : Fintype.card W = 5
    · have h7e := (hExt Finset.univ (by rw [Finset.card_univ, h5])).1
      have hle : F.edgeFinset.card ≤ (F.induce ((Finset.univ : Finset W) : Set W)).edgeFinset.card := by
        refine Finset.card_le_card_of_injOn
          (Sym2.map fun x : W => (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset W))) ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hadj : F.Adj x y := F.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
            rw [Sym2.map_mk, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact hadj
        · intro e₁ _ e₂ _ heq
          exact Sym2.map.injective (fun x y h => congrArg (fun z : (Finset.univ : Finset W) => z.1) h) heq
      simp only [h7]; omega
    · have hk2 := F.card_edgeFinset_le_card_choose_two
      have hch : (Fintype.card W).choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 (by omega)
      have hv : Nat.choose 4 2 = 6 := by decide
      simp only [h7]; omega
  · have h8b := c6free_card_edges_le_h8 F hC6 (by omega : (3 : ℕ) ≤ 5) hcard
    have hv : h8 3 = 14 := rfl
    simp only [h7]; omega
  · simp only [h7]; exact c6free_extR3_le9_edges_le_18 F hC6 hExt hdeg7 hcard

end LD7
