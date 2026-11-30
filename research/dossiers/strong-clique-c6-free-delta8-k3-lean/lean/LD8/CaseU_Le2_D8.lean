/-
  `LD8/CaseU_Le2_D8.lean`: Barrier 1 (`P8-A`) final bound and `|U| ≤ 2` resolution (`PROOF_1C_D8.md` §2.4):
  - `h8`, `c6free_card_edges_le_h8` (Lemma C5)
  - `h8_superadditive`, `h8_mono`, `delGraph_edges_le_h8`
  - `case_U_le_2_d8` (Theorem C6, `8 ≤ Δ`)
-/

import LD8.P5Free
import LD8.CaseU_Le2_Tools
import Mathlib.Data.Finset.Max

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3

def h8 : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 10
  | 3 => 14
  | 4 => 22
  | _ => 30

/-- **Lemma C5 (`PROOF_1C_D8.md` §2.4):** Sharp `C₆`-free edge bound `h'' = (0, 3, 10, 14, 22, 30)`
    for all `n ≤ 2 * t + 1` (`t ≤ 5`). -/
theorem c6free_card_edges_le_h8 {W : Type*} [Fintype W] (F : SimpleGraph W) (hC6 : IsC6Free F)
    {t : ℕ} (ht : t ≤ 5) (hcard : Fintype.card W ≤ 2 * t + 1) :
    F.edgeFinset.card ≤ h8 t := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with
    rfl | rfl | rfl | ht3
  · have hk2 : F.edgeFinset.card ≤ (Fintype.card W).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    have hch : (Fintype.card W).choose 2 ≤ Nat.choose 1 2 := Nat.choose_le_choose 2 (by omega)
    have hv : Nat.choose 1 2 = 0 := by decide
    simp only [h8]; exact hk2.trans (hch.trans (le_of_eq hv))
  · have hk2 : F.edgeFinset.card ≤ (Fintype.card W).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    have hch : (Fintype.card W).choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (by omega)
    have hv : Nat.choose 3 2 = 3 := by decide
    simp only [h8]; exact hk2.trans (hch.trans (le_of_eq hv))
  · have hk2 : F.edgeFinset.card ≤ (Fintype.card W).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    have hch : (Fintype.card W).choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 (by omega)
    have hv : Nat.choose 5 2 = 10 := by decide
    simp only [h8]; exact hk2.trans (hch.trans (le_of_eq hv))
  · by_cases hne : (Finset.univ : Finset W).Nonempty
    swap
    · have h0 : Fintype.card W = 0 := by
        rw [← Finset.card_univ, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      have hk2 : F.edgeFinset.card ≤ (Fintype.card W).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
      rw [h0] at hk2
      have hch : Nat.choose 0 2 = 0 := by decide
      have h8_0 : 0 ≤ h8 t := Nat.zero_le _
      omega
    obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun w => F.degree w) hne
    have hdeg_le : ∀ w : W, F.degree w ≤ F.degree v := fun w => hv_max w (Finset.mem_univ w)
    have hhand : 2 * F.edgeFinset.card ≤ Fintype.card W * F.degree v := by
      have h := SimpleGraph.sum_degrees_eq_twice_card_edges F
      calc
        2 * F.edgeFinset.card = ∑ w : W, F.degree w := h.symm
        _ ≤ ∑ _w : W, F.degree v := Finset.sum_le_sum fun w _ => hdeg_le w
        _ = Fintype.card W * F.degree v := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
    have hd_lt : F.degree v < Fintype.card W := F.degree_lt_card_verts v
    set N := F.neighborFinset v
    set R := (Finset.univ.erase v) \ N
    have hN_card : N.card = F.degree v := SimpleGraph.card_neighborFinset_eq_degree F v
    have hNR_card : N.card + R.card + 1 = Fintype.card W := by
      have hN_sub : N ⊆ Finset.univ.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨(F.ne_of_adj ((F.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ _⟩
      have h1 := Finset.card_sdiff_add_card_eq_card hN_sub
      have h2 := Finset.card_erase_of_mem (Finset.mem_univ v)
      rw [Finset.card_univ] at h2
      change R.card + N.card = (Finset.univ.erase v).card at h1
      omega
    have hdecomp := card_edgeFinset_decomp_at_vertex F v
    change F.edgeFinset.card = F.degree v + (F.induce (N : Set W)).edgeFinset.card +
      (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + (F.induce (R : Set W)).edgeFinset.card at hdecomp
    have hNN : (F.induce (N : Set W)).edgeFinset.card ≤ exP5 (F.degree v) :=
      c6free_neighbor_edges_le F hC6 v
    have hRR : (F.induce (R : Set W)).edgeFinset.card ≤ R.card.choose 2 := by
      have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := F.induce (R : Set W))
      have hcoe : Fintype.card (R : Set W) = R.card := Fintype.card_coe R
      rwa [hcoe] at h
    have hNR_triv : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ R.card * N.card := by
      calc
        ∑ u ∈ R, (F.neighborFinset u ∩ N).card ≤ ∑ _u ∈ R, N.card :=
          Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
        _ = R.card * N.card := Finset.sum_const_nat (fun _ _ => rfl)
    have hNR_b := c6free_bipartite_NR_bound F hC6 v
    change (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 2 * R.card ∨
      (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + 4 ≤ N.card + 2 * R.card ∨
      (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + 1 ≤ N.card + R.card at hNR_b
    rcases (by omega : t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl
    · simp only [h8]
      rcases (by omega : F.degree v ≤ 4 ∨ F.degree v = 5 ∨ F.degree v = 6) with
        hd4 | hd5 | hd6
      · have : Fintype.card W * F.degree v ≤ 7 * 4 := Nat.mul_le_mul (by omega) hd4
        omega
      · rw [hd5] at hNN hN_card
        have hex5 : exP5 5 = 6 := by decide
        rcases (by omega : R.card = 0 ∨ R.card = 1) with hR0 | hR1
        · have h02 : Nat.choose 0 2 = 0 := by decide
          rw [hR0, h02] at hRR
          rw [hR0, zero_mul] at hNR_triv; omega
        · have h12 : Nat.choose 1 2 = 0 := by decide
          rw [hR1, h12] at hRR
          obtain ⟨r, hrR⟩ := Finset.card_eq_one.mp hR1
          have hr_not : r ∉ insert v N := by
            intro h
            have hmem : r ∈ R := hrR ▸ Finset.mem_singleton_self r
            have := Finset.mem_sdiff.mp hmem
            simp only [Finset.mem_insert] at h
            rcases h with rfl | hN
            · exact Finset.notMem_erase r Finset.univ this.1
            · exact this.2 hN
          have hr_sum : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) = (F.neighborFinset r ∩ N).card := by
            rw [hrR, Finset.sum_singleton]
          by_cases hA : (F.neighborFinset r ∩ N).card ≤ 3
          · omega
          · have hp3 : 2 * (F.induce (N : Set W)).edgeFinset.card ≤ N.card :=
              c6free_R_card_one_p3free F hC6 v r hr_not
                (by change 5 ≤ N.card; omega)
                (by change N.card ≤ (F.neighborFinset r ∩ N).card + 1; omega)
            have hle_n : (F.neighborFinset r ∩ N).card ≤ 5 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
            omega
      · rw [hd6] at hNN hN_card
        have hex6 : exP5 6 = 7 := by decide
        have hR0 : R.card = 0 := by omega
        have h02 : Nat.choose 0 2 = 0 := by decide
        rw [hR0, h02] at hRR
        rw [hR0, zero_mul] at hNR_triv; omega
    · simp only [h8]
      rcases (by omega : F.degree v ≤ 5 ∨ F.degree v = 6 ∨ F.degree v = 7 ∨ F.degree v = 8) with
        hd5 | hd6 | hd7 | hd8
      · have : Fintype.card W * F.degree v ≤ 9 * 5 := Nat.mul_le_mul (by omega) hd5
        omega
      · rw [hd6] at hNN hN_card
        have hex6 : exP5 6 = 7 := by decide
        have hch2 : R.card.choose 2 ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 (by omega)
        have hv2 : Nat.choose 2 2 = 1 := by decide
        omega
      · rw [hd7] at hNN hN_card
        have hex7 : exP5 7 = 9 := by decide
        rcases (by omega : R.card = 0 ∨ R.card = 1) with hR0 | hR1
        · have h02 : Nat.choose 0 2 = 0 := by decide
          rw [hR0, h02] at hRR
          rw [hR0, zero_mul] at hNR_triv; omega
        · have h12 : Nat.choose 1 2 = 0 := by decide
          rw [hR1, h12] at hRR
          obtain ⟨r, hrR⟩ := Finset.card_eq_one.mp hR1
          have hr_not : r ∉ insert v N := by
            intro h
            have hmem : r ∈ R := hrR ▸ Finset.mem_singleton_self r
            have := Finset.mem_sdiff.mp hmem
            simp only [Finset.mem_insert] at h
            rcases h with rfl | hN
            · exact Finset.notMem_erase r Finset.univ this.1
            · exact this.2 hN
          have hr_sum : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) = (F.neighborFinset r ∩ N).card := by
            rw [hrR, Finset.sum_singleton]
          by_cases hA : (F.neighborFinset r ∩ N).card ≤ 5
          · omega
          · have hp3 : 2 * (F.induce (N : Set W)).edgeFinset.card ≤ N.card :=
              c6free_R_card_one_p3free F hC6 v r hr_not
                (by change 5 ≤ N.card; omega)
                (by change N.card ≤ (F.neighborFinset r ∩ N).card + 1; omega)
            have hle_n : (F.neighborFinset r ∩ N).card ≤ 7 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
            omega
      · rw [hd8] at hNN hN_card
        have hex8 : exP5 8 = 12 := by decide
        have hR0 : R.card = 0 := by omega
        have h02 : Nat.choose 0 2 = 0 := by decide
        rw [hR0, h02] at hRR
        rw [hR0, zero_mul] at hNR_triv; omega
    · simp only [h8]
      rcases (by omega : F.degree v ≤ 5 ∨ F.degree v = 6 ∨ F.degree v = 7 ∨
          F.degree v = 8 ∨ F.degree v = 9 ∨ F.degree v = 10) with
        hd5 | hd6 | hd7 | hd8 | hd9 | hd10
      · have : Fintype.card W * F.degree v ≤ 11 * 5 := Nat.mul_le_mul (by omega) hd5
        omega
      · rw [hd6] at hNN hN_card
        have hex6 : exP5 6 = 7 := by decide
        have hch4 : R.card.choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 (by omega)
        have hv4 : Nat.choose 4 2 = 6 := by decide
        omega
      · rw [hd7] at hNN hN_card
        have hex7 : exP5 7 = 9 := by decide
        have hch3 : R.card.choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (by omega)
        have hv3 : Nat.choose 3 2 = 3 := by decide
        omega
      · rw [hd8] at hNN hN_card
        have hex8 : exP5 8 = 12 := by decide
        have hch2 : R.card.choose 2 ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 (by omega)
        have hv2 : Nat.choose 2 2 = 1 := by decide
        omega
      · rw [hd9] at hNN hN_card
        have hex9 : exP5 9 = 12 := by decide
        have hR1 : R.card ≤ 1 := by omega
        have hch1 : R.card.choose 2 ≤ Nat.choose 1 2 := Nat.choose_le_choose 2 hR1
        have hv1 : Nat.choose 1 2 = 0 := by decide
        have hmul9 : R.card * 9 ≤ 1 * 9 := Nat.mul_le_mul_right 9 hR1
        omega
      · rw [hd10] at hNN hN_card
        have hex10 : exP5 10 = 13 := by decide
        have hR0 : R.card = 0 := by omega
        have h02 : Nat.choose 0 2 = 0 := by decide
        rw [hR0, h02] at hRR
        rw [hR0, zero_mul] at hNR_triv; omega

lemma h8_superadditive {a b : ℕ} (hab : a + b ≤ 5) : h8 a + h8 b ≤ h8 (a + b) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | omega | decide

lemma h8_mono {a b : ℕ} (h : a ≤ b) : h8 a ≤ h8 b := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a) with
    rfl | rfl | rfl | rfl | rfl | ha5 <;>
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b) with
    rfl | rfl | rfl | rfl | rfl | hb5
  all_goals try omega
  all_goals try decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h8]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h8]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h8]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h8]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b); simp [h8]
  · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le' ha5
    obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le' hb5
    simp [h8]

private lemma sum_h8_le_h8_sum {α : Type*} [DecidableEq α] (s : Finset α) (t : α → ℕ)
    (hs : ∑ x ∈ s, t x ≤ 5) :
    ∑ x ∈ s, h8 (t x) ≤ h8 (∑ x ∈ s, t x) := by
  induction s using Finset.induction with
  | empty => simp [h8]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    have ih' := ih (by omega)
    have hsup := h8_superadditive (a := t a) (b := ∑ x ∈ s, t x) hs
    have hsum_ins : ∑ x ∈ insert a s, t x = t a + ∑ x ∈ s, t x := Finset.sum_insert ha
    rw [hsum_ins]
    omega

/-- `|E(H - U)| ≤ h8 d` whenever `compHalfSum H U ≤ d ≤ 5`. -/
theorem delGraph_edges_le_h8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    (U : Finset V) {d : ℕ} (hd5 : d ≤ 5)
    (hsum : compHalfSum (edgeInducedGraph G S hS.1) U ≤ d) :
    (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card ≤ h8 d := by
  set H := edgeInducedGraph G S hS.1
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  rw [card_edgeFinset_delGraph_eq_sum_components H U]
  have hcomp_le : ∀ c : (delGraph H U).ConnectedComponent,
      ((delGraph H U).induce c.supp).edgeFinset.card ≤ h8 (c.supp.ncard / 2) := by
    intro c
    have hc_le : c.supp.ncard / 2 ≤ 5 := by
      have hs : c.supp.ncard / 2 ≤ compHalfSum H U :=
        Finset.single_le_sum (fun x _ => Nat.zero_le (x.supp.ncard / 2)) (Finset.mem_univ c)
      omega
    have hc_c6 : IsC6Free ((delGraph H U).induce c.supp) := by
      let f : ((delGraph H U).induce c.supp) →g G :=
        { toFun := fun x => x.1.1
          map_rel' := fun hadj => hH_le hadj.2.2 }
      have hinj : Function.Injective f := fun x y h => Subtype.ext (Subtype.ext h)
      rintro ⟨u, p, hp, hlen⟩
      exact hC6 ⟨f u, p.map f, hp.map hinj, by simpa using hlen⟩
    have hcard_eq : Fintype.card c.supp = c.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hcard_le : Fintype.card c.supp ≤ 2 * (c.supp.ncard / 2) + 1 := by omega
    convert c6free_card_edges_le_h8 ((delGraph H U).induce c.supp) hc_c6 hc_le hcard_le
  have hstep1 :
      (∑ c : (delGraph H U).ConnectedComponent, ((delGraph H U).induce c.supp).edgeFinset.card) ≤
        ∑ c : (delGraph H U).ConnectedComponent, h8 (c.supp.ncard / 2) :=
    Finset.sum_le_sum fun c _ => hcomp_le c
  have hstep2 :
      (∑ c : (delGraph H U).ConnectedComponent, h8 (c.supp.ncard / 2)) ≤
        h8 (compHalfSum H U) :=
    sum_h8_le_h8_sum Finset.univ (fun c : (delGraph H U).ConnectedComponent =>
      c.supp.ncard / 2) (by change compHalfSum H U ≤ 5; omega)
  exact hstep1.trans (hstep2.trans (h8_mono hsum))

/-- **Theorem C6 (`PROOF_1C_D8.md` §2.4):** Resolves all `|U| ∈ {0, 1, 2}` for `8 ≤ Δ`. -/
theorem case_U_le_2_d8 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 8 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card ≤ 2)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  set H := edgeInducedGraph G S hS.1
  have hS_eq : S.card = H.edgeFinset.card :=
    congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hsplit := card_edgeFinset_le_sum_deg_add_del H U
  have hsum_deg : ∑ x ∈ U, H.degree x ≤ U.card * Δ := by
    calc
      ∑ x ∈ U, H.degree x ≤ ∑ _x ∈ U, Δ := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact (edgeInducedGraph_degree_le G S hS.1 x).trans (hdeg x)
      _ = U.card * Δ := Finset.sum_const_nat (fun _ _ => rfl)
  have hdel := delGraph_edges_le_h8 hS hC6 U (d := 5 - U.card) (by omega) (by
    change compHalfSum H U ≤ 5 - U.card at *; omega)
  change (delGraph H U).edgeFinset.card ≤ h8 (5 - U.card) at hdel
  rcases (by omega : U.card = 0 ∨ U.card = 1 ∨ U.card = 2) with h0 | h1 | h2
  · rw [h0] at hsum_deg hdel
    have hh : h8 (5 - 0) = 30 := rfl
    simp only [zero_mul] at hsum_deg
    omega
  · rw [h1] at hsum_deg hdel
    have hh : h8 (5 - 1) = 22 := rfl
    simp only [one_mul] at hsum_deg
    omega
  · rw [h2] at hsum_deg hdel
    have hh : h8 (5 - 2) = 14 := rfl
    omega

end LD8
