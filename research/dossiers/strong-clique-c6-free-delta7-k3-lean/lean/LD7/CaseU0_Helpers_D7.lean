/-
  `LD7/CaseU0_Helpers_D7.lean`: Barrier 2 (`|U| ∈ {0, 1}`, `Δ = 7`) helper lemmas for
  `t = 5` (`n ≤ 11`, `|E(F)| ≤ 25`), split from `CaseU0_D7` so every module stays `≤ 420` LOC.
-/

import LD7.CaseU1_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

lemma induce_edges_erase_le {W : Type*} [Fintype W] (F : SimpleGraph W)
    {R : Finset W} {u : W} (hu : u ∈ R) :
    (F.induce (R : Set W)).edgeFinset.card ≤
      (F.induce ((R.erase u : Finset W) : Set W)).edgeFinset.card + (F.neighborFinset u ∩ R).card := by
  let R' : Finset W := R.erase u
  let NuR : Finset W := F.neighborFinset u ∩ R
  let f₁ : R' → R := fun z => ⟨z.1, Finset.mem_of_mem_erase z.2⟩
  let f₂ : NuR → Sym2 R := fun y => s(⟨u, hu⟩, ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
  have hsub : (F.induce (R : Set W)).edgeFinset ⊆
      ((F.induce (R' : Set W)).edgeFinset.image (Sym2.map f₁)) ∪ (NuR.attach.image f₂) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : F.Adj x.1 y.1 := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
        exact he
      by_cases hx : x.1 = u
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        refine ⟨⟨y.1, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset u y.1).mpr (hx ▸ hadj), y.2⟩⟩,
          Finset.mem_attach _ _, ?_⟩
        exact congrArg₂ (fun a b : R => s(a, b)) (Subtype.ext hx.symm) (Subtype.ext rfl)
      · by_cases hy : y.1 = u
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
          refine ⟨⟨x.1, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset u x.1).mpr
            (hy ▸ hadj.symm), x.2⟩⟩, Finset.mem_attach _ _, ?_⟩
          rw [Sym2.eq_swap]
          exact congrArg₂ (fun a b : R => s(a, b)) (Subtype.ext hy.symm) (Subtype.ext rfl)
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
          refine ⟨s(⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩,
            ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
            exact hadj
          · rw [Sym2.map_mk]; rfl
  have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  dsimp only [R', NuR] at hc1
  have hc2 : ((F.induce ((R.erase u : Finset W) : Set W)).edgeFinset.image (Sym2.map f₁)).card ≤
      (F.induce ((R.erase u : Finset W) : Set W)).edgeFinset.card := Finset.card_image_le
  have hc3 : ((F.neighborFinset u ∩ R).attach.image f₂).card ≤ (F.neighborFinset u ∩ R).card :=
    Finset.card_image_le.trans (le_of_eq Finset.card_attach)
  omega

lemma four_vert_ge5_p3clique {W : Type*} [Fintype W] (F : SimpleGraph W)
    {R : Finset W} (hR4 : R.card = 4) (hE5 : 5 ≤ (F.induce (R : Set W)).edgeFinset.card) :
    IsP3Clique F R R ∧ ∀ u ∈ R, 2 ≤ (F.neighborFinset u ∩ R).card := by
  have hdeg2 : ∀ u ∈ R, 2 ≤ (F.neighborFinset u ∩ R).card := fun u hu => by
    by_contra hlt1
    have hsplit := induce_edges_erase_le F hu
    have hcoe : Fintype.card ((R.erase u : Finset W) : Set W) = (R.erase u).card := Fintype.card_coe _
    have hk2 := (F.induce ((R.erase u : Finset W) : Set W)).card_edgeFinset_le_card_choose_two
    rw [hcoe, Finset.card_erase_of_mem hu, hR4] at hk2
    have hc32 : (4 - 1).choose 2 = 3 := by decide
    omega
  refine ⟨⟨Finset.Subset.rfl, Finset.card_pos.mp (by omega), fun r₁ hr₁ r₂ hr₂ hr12 => ?_⟩, hdeg2⟩
  let R₁ := R.erase r₁
  let R₂ := R₁.erase r₂
  have hr2_R1 : r₂ ∈ R₁ := Finset.mem_erase.mpr ⟨hr12.symm, hr₂⟩
  have hR1_card : R₁.card = 3 := by rw [Finset.card_erase_of_mem hr₁, hR4]
  have hR2_card : R₂.card = 2 := by rw [Finset.card_erase_of_mem hr2_R1, hR1_card]
  have hs1 := induce_edges_erase_le F hr₁
  have hs2 := induce_edges_erase_le F hr2_R1
  have hcoe2 : Fintype.card (R₂ : Set W) = R₂.card := Fintype.card_coe R₂
  have hk2 := (F.induce (R₂ : Set W)).card_edgeFinset_le_card_choose_two
  rw [hcoe2, hR2_card] at hk2
  have hc22 : Nat.choose 2 2 = 1 := by decide
  have h1_sub : F.neighborFinset r₁ ∩ R ⊆ insert r₂ (F.neighborFinset r₁ ∩ R₂) := fun w hw => by
    have hw' := Finset.mem_inter.mp hw
    by_cases hw2 : w = r₂
    · exact hw2 ▸ Finset.mem_insert_self _ _
    · have hw1 : w ≠ r₁ := (F.ne_of_adj ((F.mem_neighborFinset r₁ w).mp hw'.1)).symm
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
        ⟨hw'.1, Finset.mem_erase.mpr ⟨hw2, Finset.mem_erase.mpr ⟨hw1, hw'.2⟩⟩⟩)
  have h1_le : (F.neighborFinset r₁ ∩ R).card ≤ (F.neighborFinset r₁ ∩ R₂).card + 1 :=
    (Finset.card_le_card h1_sub).trans (Finset.card_insert_le _ _)
  have h2_eq : F.neighborFinset r₂ ∩ R₁ = F.neighborFinset r₂ ∩ R₂ := by
    ext w
    simp only [Finset.mem_inter, R₂, Finset.mem_erase]
    exact ⟨fun ⟨ha, h⟩ => ⟨ha, (F.ne_of_adj ((F.mem_neighborFinset r₂ w).mp ha)).symm, h⟩,
      fun ⟨ha, _, h⟩ => ⟨ha, h⟩⟩
  have h3_sum : 3 ≤ (F.neighborFinset r₁ ∩ R₂).card + (F.neighborFinset r₂ ∩ R₂).card := by
    change (F.induce (R : Set W)).edgeFinset.card ≤
      (F.induce (R₁ : Set W)).edgeFinset.card + (F.neighborFinset r₁ ∩ R).card at hs1
    change (F.induce (R₁ : Set W)).edgeFinset.card ≤
      (F.induce (R₂ : Set W)).edgeFinset.card + (F.neighborFinset r₂ ∩ R₁).card at hs2
    rw [h2_eq] at hs2
    omega
  have hint := Finset.card_inter_add_card_union (F.neighborFinset r₁ ∩ R₂) (F.neighborFinset r₂ ∩ R₂)
  have hun : (F.neighborFinset r₁ ∩ R₂ ∪ F.neighborFinset r₂ ∩ R₂).card ≤ R₂.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  obtain ⟨r₃, hr₃⟩ := Finset.card_pos.mp
    (by omega : 0 < ((F.neighborFinset r₁ ∩ R₂) ∩ (F.neighborFinset r₂ ∩ R₂)).card)
  have h31 := Finset.mem_inter.mp (Finset.mem_inter.mp hr₃).1
  have h32 := Finset.mem_inter.mp (Finset.mem_inter.mp hr₃).2
  have hr3_ne2 : r₃ ≠ r₂ := (Finset.mem_erase.mp h31.2).1
  have hr3_ne1 : r₃ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp h31.2).2).1
  have hr3_R : r₃ ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp h31.2).2).2
  exact ⟨r₃, hr3_R, hr3_ne1, hr3_ne2,
    (F.mem_neighborFinset r₁ r₃).mp h31.1, ((F.mem_neighborFinset r₂ r₃).mp h32.1).symm⟩

lemma d5_R5_6edges_nr_le_10 {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (v : W) {R : Finset W}
    (hdeg5 : ∀ w : W, F.degree w ≤ 5) (hN5 : (F.neighborFinset v).card = 5) (hR5 : R.card = 5)
    (hR_disj : ∀ r ∈ R, r ∉ insert v (F.neighborFinset v))
    (hRE6 : (F.induce (R : Set W)).edgeFinset.card = 6) :
    ∑ r ∈ R, (F.neighborFinset r ∩ F.neighborFinset v).card ≤ 10 := by
  let N := F.neighborFinset v
  let A : W → Finset W := fun r => F.neighborFinset r ∩ N
  have hN5' : N.card = 5 := hN5
  have hdisj_NR : Disjoint N R := Finset.disjoint_left.mpr fun w hwN hwR =>
    hR_disj w hwR (Finset.mem_insert_of_mem hwN)
  by_contra hgt10
  change ¬ ∑ r ∈ R, (A r).card ≤ 10 at hgt10
  have hex3 : ∃ r₁ ∈ R, 3 ≤ (A r₁).card := by
    by_contra hle2
    push Not at hle2
    have hsum : ∑ r ∈ R, (A r).card ≤ 2 * 5 := by
      calc ∑ r ∈ R, (A r).card ≤ ∑ _r ∈ R, 2 := Finset.sum_le_sum fun r hr => by have := hle2 r hr; omega
        _ = 2 * R.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
        _ = 2 * 5 := by rw [hR5]
    omega
  obtain ⟨r₁, hr1R, hr1_ge3⟩ := hex3
  have hr1_le5 : (A r₁).card ≤ 5 := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hN5')
  have hdisj_r1 : ∀ r ∈ R.erase r₁, 2 ≤ (A r).card → Disjoint (A r₁) (A r) := fun r hr h2 =>
    c6free_nr_disjoint_of_ge3_ge2 hC6 v (hR_disj r₁ hr1R) (hR_disj r (Finset.mem_of_mem_erase hr))
      (Finset.mem_erase.mp hr).1.symm hr1_ge3 h2
  have hsub_compl : ∀ r ∈ R.erase r₁, 2 ≤ (A r).card → A r ⊆ N \ A r₁ := fun r hr h2 w hw =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2,
      Finset.disjoint_right.mp (hdisj_r1 r hr h2) hw⟩
  have hle_rem : ∀ r ∈ R.erase r₁, (A r).card ≤ 5 - (A r₁).card ∨ (A r).card ≤ 1 := fun r hr => by
    by_cases h2 : 2 ≤ (A r).card
    · left
      have hc := Finset.card_le_card (hsub_compl r hr h2)
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hN5'] at hc
      exact hc
    · right; omega
  have ha1_eq3 : (A r₁).card = 3 := by
    by_contra hne3
    have h4 : 4 ≤ (A r₁).card := by omega
    have hle1 : ∀ r ∈ R.erase r₁, (A r).card ≤ 1 := fun r hr => by
      rcases hle_rem r hr with h | h <;> omega
    have hadd := (Finset.add_sum_erase R (fun r => (A r).card) hr1R).symm
    have hs : ∑ r ∈ R.erase r₁, (A r).card ≤ 4 := by
      calc ∑ r ∈ R.erase r₁, (A r).card ≤ ∑ _r ∈ R.erase r₁, 1 := Finset.sum_le_sum hle1
        _ = (R.erase r₁).card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
        _ = 4 := by rw [Finset.card_erase_of_mem hr1R, hR5]
    rw [hadd] at hgt10
    omega
  have hall2 : ∀ r ∈ R.erase r₁, (A r).card = 2 := by
    intro r₀ hr₀
    by_contra hne2
    have hr0_le1 : (A r₀).card ≤ 1 := by rcases hle_rem r₀ hr₀ with h | h <;> omega
    have hle2 : ∀ r ∈ R.erase r₁, (A r).card ≤ 2 := fun r hr => by
      rcases hle_rem r hr with h | h <;> omega
    have h1 := (Finset.add_sum_erase R (fun r => (A r).card) hr1R).symm
    have h2 := (Finset.add_sum_erase (R.erase r₁) (fun r => (A r).card) hr₀).symm
    have hs : ∑ r ∈ (R.erase r₁).erase r₀, (A r).card ≤ 6 := by
      calc ∑ r ∈ (R.erase r₁).erase r₀, (A r).card
          ≤ ∑ _r ∈ (R.erase r₁).erase r₀, 2 := Finset.sum_le_sum fun r hr =>
            hle2 r (Finset.mem_of_mem_erase hr)
        _ = 2 * ((R.erase r₁).erase r₀).card := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
        _ = 6 := by rw [Finset.card_erase_of_mem hr₀, Finset.card_erase_of_mem hr1R, hR5]
    rw [h2] at h1
    rw [h1] at hgt10
    omega
  let S₀ := N \ A r₁
  have hS₀_card : S₀.card = 2 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hN5', ha1_eq3]
  obtain ⟨y₁, y₂, hy12, hS₀_eq⟩ := Finset.card_eq_two.mp hS₀_card
  have hS₀_N : S₀ ⊆ N := Finset.sdiff_subset
  have hy1N : y₁ ∈ N := hS₀_N (hS₀_eq ▸ Finset.mem_insert_self _ _)
  have hy2N : y₂ ∈ N := hS₀_N (hS₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hy_adj : ∀ r ∈ R.erase r₁, F.Adj r y₁ ∧ F.Adj r y₂ := fun r hr => by
    have hA2 := hall2 r hr
    have hsub := hsub_compl r hr (by omega)
    have heq : A r = S₀ := Finset.eq_of_subset_of_card_le hsub (by omega)
    have h1 : y₁ ∈ A r := heq ▸ hS₀_eq ▸ Finset.mem_insert_self _ _
    have h2 : y₂ ∈ A r := heq ▸ hS₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨(F.mem_neighborFinset r y₁).mp (Finset.mem_inter.mp h1).1,
      (F.mem_neighborFinset r y₂).mp (Finset.mem_inter.mp h2).1⟩
  have hr1_dR : (F.neighborFinset r₁ ∩ R).card ≤ 2 := by
    have hsp := deg_split_NR_le F hdisj_NR r₁
    have hd := hdeg5 r₁
    change (A r₁).card + (F.neighborFinset r₁ ∩ R).card ≤ F.degree r₁ at hsp
    omega
  let R' := R.erase r₁
  have hR'_card : R'.card = 4 := by rw [Finset.card_erase_of_mem hr1R, hR5]
  have hR'_edges : 4 ≤ (F.induce (R' : Set W)).edgeFinset.card := by
    have hs := induce_edges_erase_le F hr1R
    dsimp only [R']
    omega
  have hex_b : ∃ b ∈ R', 2 ≤ (F.neighborFinset b ∩ R').card := by
    by_contra hle1
    push Not at hle1
    have hsum := sum_degIn_eq_twice_card_induce F R'
    have h4 : ∑ b ∈ R', (F.neighborFinset b ∩ R').card ≤ 4 := by
      calc ∑ b ∈ R', (F.neighborFinset b ∩ R').card ≤ ∑ _b ∈ R', 1 :=
            Finset.sum_le_sum fun b hb => by have := hle1 b hb; omega
        _ = R'.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
        _ = 4 := hR'_card
    omega
  obtain ⟨b, hbR', hb2⟩ := hex_b
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.neighborFinset b ∩ R').card)
  have haR' : a ∈ R' := (Finset.mem_inter.mp ha).2
  have hcR' : c ∈ R' := (Finset.mem_inter.mp hc).2
  have hba : F.Adj b a := (F.mem_neighborFinset b a).mp (Finset.mem_inter.mp ha).1
  have hbc : F.Adj b c := (F.mem_neighborFinset b c).mp (Finset.mem_inter.mp hc).1
  have hab : a ≠ b := F.ne_of_adj hba.symm
  have hcb : c ≠ b := F.ne_of_adj hbc.symm
  have hr4_pos : 0 < (((R'.erase b).erase a).erase c).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_erase.mpr ⟨hcb, hcR'⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, haR'⟩),
      Finset.card_erase_of_mem hbR', hR'_card]
    omega
  obtain ⟨r₄, hr₄⟩ := Finset.card_pos.mp hr4_pos
  have hr4c : r₄ ≠ c := (Finset.mem_erase.mp hr₄).1
  have hr4a : r₄ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₄).2).1
  have hr4b : r₄ ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr₄).2).2).1
  have hr4R' : r₄ ∈ R' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr₄).2).2).2
  have hNR_ne : ∀ w ∈ N, ∀ r ∈ R, w ≠ r := fun w hw r hr h =>
    Finset.disjoint_left.mp hdisj_NR hw (h ▸ hr)
  have haR : a ∈ R := Finset.mem_of_mem_erase haR'
  have hbR : b ∈ R := Finset.mem_of_mem_erase hbR'
  have hcR : c ∈ R := Finset.mem_of_mem_erase hcR'
  have hr4R : r₄ ∈ R := Finset.mem_of_mem_erase hr4R'
  exact false_of_six_cycle_ld8 hC6 y₁ a b c y₂ r₄
    (hNR_ne y₁ hy1N a haR) (hNR_ne y₁ hy1N b hbR) (hNR_ne y₁ hy1N c hcR) hy12 (hNR_ne y₁ hy1N r₄ hr4R)
    hab hac (hNR_ne y₂ hy2N a haR).symm hr4a.symm
    hcb.symm (hNR_ne y₂ hy2N b hbR).symm hr4b.symm
    (hNR_ne y₂ hy2N c hcR).symm hr4c.symm
    (hNR_ne y₂ hy2N r₄ hr4R)
    (hy_adj a haR').1.symm hba.symm hbc (hy_adj c hcR').2 (hy_adj r₄ hr4R').2.symm (hy_adj r₄ hr4R').1

lemma d5_R5_7edges_nr_le_8 {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (v : W) {R : Finset W}
    (hdeg5 : ∀ w : W, F.degree w ≤ 5) (hR5 : R.card = 5)
    (hR_disj : ∀ r ∈ R, r ∉ insert v (F.neighborFinset v))
    (hRE7 : (F.induce (R : Set W)).edgeFinset.card = 7) :
    ∑ r ∈ R, (F.neighborFinset r ∩ F.neighborFinset v).card ≤ 8 := by
  let N := F.neighborFinset v
  have hdisj_NR : Disjoint N R := Finset.disjoint_left.mpr fun w hwN hwR =>
    hR_disj w hwR (Finset.mem_insert_of_mem hwN)
  obtain ⟨_, hnF1, hnF2⟩ := hExt R hR5
  rcases classify_five_vert_ge7_edges F hR5 hRE7.symm.le with hk4 | hk2 | hf1 | hf2
  · obtain ⟨_, a, ha, b, hb, c, hc, d, hd, p, hp,
        hab, hac, had, hap, hbc, hbd, hbp, hcd, hcp, hdp,
        eab, eac, ead, ebc, ebd, ecd, edp⟩ := hk4
    let Q : Finset W := {a, b, c, d}
    have hQ4 : Q.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have hQR : Q ⊆ R := fun w hw => by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hadjQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → F.Adj x y := fun x hx y hy hxy => by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact eab
      · exact eac
      · exact ead
      · exact eab.symm
      · exact absurd rfl hxy
      · exact ebc
      · exact ebd
      · exact eac.symm
      · exact ebc.symm
      · exact absurd rfl hxy
      · exact ecd
      · exact ead.symm
      · exact ebd.symm
      · exact ecd.symm
      · exact absurd rfl hxy
    have hPQ : IsP3Clique F R Q := by
      refine ⟨hQR, Finset.card_pos.mp (by omega), fun r₁ hr₁ r₂ hr₂ hr12 => ?_⟩
      obtain ⟨r₃, hr₃⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, hr₂⟩),
          Finset.card_erase_of_mem hr₁, hQ4]; omega : 0 < ((Q.erase r₁).erase r₂).card)
      have hr32 := (Finset.mem_erase.mp hr₃).1
      have hr31 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₃).2).1
      have hr3Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₃).2).2
      exact ⟨r₃, hQR hr3Q, hr31, hr32, hadjQ r₁ hr₁ r₃ hr3Q hr31.symm, hadjQ r₃ hr3Q r₂ hr₂ hr32⟩
    have hM2 : ∀ u ∈ Q, (F.neighborFinset u ∩ N).card ≤ 2 := fun u hu => by
      have hsp := deg_split_NR_le F hdisj_NR u
      have h3 : 3 ≤ (F.neighborFinset u ∩ R).card := by
        have hsub : Q.erase u ⊆ F.neighborFinset u ∩ R := fun z hz => by
          have hzQ := Finset.mem_of_mem_erase hz
          exact Finset.mem_inter.mpr ⟨(F.mem_neighborFinset u z).mpr
            (hadjQ u hu z hzQ (Finset.mem_erase.mp hz).1.symm), hQR hzQ⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu, hQ4] at hc; exact hc
      have hd := hdeg5 u
      change (F.neighborFinset u ∩ N).card + (F.neighborFinset u ∩ R).card ≤ F.degree u at hsp
      omega
    have hQ_bound := c6free_p3_clique_nr_bound hC6 v hR_disj hPQ hM2
    have hmax : max Q.card 2 = 4 := by rw [hQ4]; rfl
    have hp_not_Q : p ∉ Q := by simp [Q, hap.symm, hbp.symm, hcp.symm, hdp.symm]
    have hR_eq : insert p Q = R := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hp, hQR⟩) (by rw [Finset.card_insert_of_notMem hp_not_Q, hQ4, hR5])
    have hp_nr : (F.neighborFinset p ∩ N).card ≤ 4 := by
      have hsp := deg_split_NR_le F hdisj_NR p
      have h1 : 1 ≤ (F.neighborFinset p ∩ R).card := Finset.card_pos.mpr
        ⟨d, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset p d).mpr edp.symm, hd⟩⟩
      have hd5 := hdeg5 p
      change (F.neighborFinset p ∩ N).card + (F.neighborFinset p ∩ R).card ≤ F.degree p at hsp
      omega
    rw [← hR_eq, Finset.sum_insert hp_not_Q]
    change (F.neighborFinset p ∩ F.neighborFinset v).card +
      ∑ r ∈ Q, (F.neighborFinset r ∩ F.neighborFinset v).card ≤ 8
    change (F.neighborFinset p ∩ F.neighborFinset v).card ≤ 4 at hp_nr
    omega
  · obtain ⟨_, v₁, hv1, v₂, hv2, x, hx, y, hy, z, hz,
        h12, h1x, h1y, h1z, h2x, h2y, h2z, hxy, hxz, hyz,
        e12, e1x, e1y, e1z, e2x, e2y, e2z⟩ := hk2
    have hR_eq : R = {v₁, v₂, x, y, z} := by
      refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [h12, h1x, h1y, h1z]),
          Finset.card_insert_of_notMem (by simp [h2x, h2y, h2z]),
          Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz, hR5]
    have hPQ : IsP3Clique F R R := by
      refine ⟨Finset.Subset.rfl, Finset.card_pos.mp (by omega), fun r₁ hr₁ r₂ hr₂ hr12 => ?_⟩
      have hxyz : ∀ w, w = x ∨ w = y ∨ w = z → w ≠ v₁ ∧ w ≠ v₂ ∧ F.Adj v₁ w ∧ F.Adj v₂ w := by
        rintro w (rfl | rfl | rfl)
        · exact ⟨h1x.symm, h2x.symm, e1x, e2x⟩
        · exact ⟨h1y.symm, h2y.symm, e1y, e2y⟩
        · exact ⟨h1z.symm, h2z.symm, e1z, e2z⟩
      rw [hR_eq] at hr₁ hr₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
      rcases hr₁ with rfl | rfl | h1_xyz
      · rcases hr₂ with rfl | rfl | h2_xyz
        · exact absurd rfl hr12
        · exact ⟨x, hx, h1x.symm, h2x.symm, e1x, e2x.symm⟩
        · obtain ⟨h1w, h2w, _, e2w⟩ := hxyz r₂ h2_xyz
          exact ⟨v₂, hv2, h12.symm, h2w.symm, e12, e2w⟩
      · rcases hr₂ with rfl | rfl | h2_xyz
        · exact ⟨x, hx, h2x.symm, h1x.symm, e2x, e1x.symm⟩
        · exact absurd rfl hr12
        · obtain ⟨h1w, h2w, e1w, _⟩ := hxyz r₂ h2_xyz
          exact ⟨v₁, hv1, h12, h1w.symm, e12.symm, e1w⟩
      · rcases hr₂ with rfl | rfl | h2_xyz
        · obtain ⟨h1w, h2w, _, e2w⟩ := hxyz r₁ h1_xyz
          exact ⟨v₂, hv2, h2w.symm, h12.symm, e2w.symm, e12.symm⟩
        · obtain ⟨h1w, h2w, e1w, _⟩ := hxyz r₁ h1_xyz
          exact ⟨v₁, hv1, h1w.symm, h12, e1w.symm, e12⟩
        · obtain ⟨h1a, _, e1a, _⟩ := hxyz r₁ h1_xyz
          obtain ⟨h1b, _, e1b, _⟩ := hxyz r₂ h2_xyz
          exact ⟨v₁, hv1, h1a.symm, h1b.symm, e1a.symm, e1b⟩
    have hM3 : ∀ u ∈ R, (F.neighborFinset u ∩ N).card ≤ 3 := fun u hu => by
      have hsp := deg_split_NR_le F hdisj_NR u
      have h2 : 2 ≤ (F.neighborFinset u ∩ R).card := by
        have hmem := hu
        rw [hR_eq] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact (Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e1x, hx⟩,
            y, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e1y, hy⟩, hxy⟩)
        · exact (Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e2x, hx⟩,
            y, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e2y, hy⟩, hxy⟩)
        · exact (Finset.one_lt_card.mpr ⟨v₁, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e1x.symm, hv1⟩,
            v₂, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e2x.symm, hv2⟩, h12⟩)
        · exact (Finset.one_lt_card.mpr ⟨v₁, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e1y.symm, hv1⟩,
            v₂, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e2y.symm, hv2⟩, h12⟩)
        · exact (Finset.one_lt_card.mpr ⟨v₁, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e1z.symm, hv1⟩,
            v₂, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e2z.symm, hv2⟩, h12⟩)
      have hd5 := hdeg5 u
      change (F.neighborFinset u ∩ N).card + (F.neighborFinset u ∩ R).card ≤ F.degree u at hsp
      omega
    have hR_b := c6free_p3_clique_nr_bound hC6 v hR_disj hPQ hM3
    rw [hR5] at hR_b
    have hmax : max 5 3 = 5 := rfl
    rw [hmax] at hR_b; omega
  · exact absurd hf1 hnF1
  · exact absurd hf2 hnF2

end LD7
