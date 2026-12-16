/-
  `LD7/CaseU2_Helpers_D7.lean`: Barrier 3 (`|U| = 2`, `Δ = 7`) neighborhood classification helpers
  (`extR3_compl_cap_one`, `extR3_indep_compl_edges_le`, `four_vert_edges3_classify`), split from
  `CaseU2_K4K4` so every module stays `≤ 420` LOC. Does NOT import `LD10.CaseU4_K3`.
-/

import LD7.CaseU0_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

lemma extR3_compl_cap_one {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hExt : IsExtR3Free F) (v r p : W)
    (hr : r ∉ insert v (F.neighborFinset v))
    (hpN : p ∈ F.neighborFinset v) (_hp_not_r : p ∉ F.neighborFinset r) :
    (F.neighborFinset p ∩ (F.neighborFinset r ∩ F.neighborFinset v)).card ≤ 1 := by
  by_contra hge2
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (F.neighborFinset p ∩ (F.neighborFinset r ∩ F.neighborFinset v)).card)
  have hap : F.Adj p a := (F.mem_neighborFinset p a).mp (Finset.mem_inter.mp ha).1
  have hbp : F.Adj p b := (F.mem_neighborFinset p b).mp (Finset.mem_inter.mp hb).1
  have har : F.Adj r a := (F.mem_neighborFinset r a).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1
  have hbr : F.Adj r b := (F.mem_neighborFinset r b).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).1
  have haN : a ∈ F.neighborFinset v := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).2
  have hbN : b ∈ F.neighborFinset v := (Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).2
  have hav : F.Adj v a := (F.mem_neighborFinset v a).mp haN
  have hbv : F.Adj v b := (F.mem_neighborFinset v b).mp hbN
  have hpv : F.Adj v p := (F.mem_neighborFinset v p).mp hpN
  have hvN : v ∉ F.neighborFinset v := fun h => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp h)
  have hva : v ≠ a := fun h => hvN (h ▸ haN)
  have hvb : v ≠ b := fun h => hvN (h ▸ hbN)
  have hvp : v ≠ p := fun h => hvN (h ▸ hpN)
  have hvr : v ≠ r := fun h => hr (h ▸ Finset.mem_insert_self _ _)
  have hpa : p ≠ a := F.ne_of_adj hap
  have hpb : p ≠ b := F.ne_of_adj hbp
  have hra : r ≠ a := F.ne_of_adj har
  have hrb : r ≠ b := F.ne_of_adj hbr
  have hpr : p ≠ r := fun h => hr (h ▸ Finset.mem_insert_of_mem hpN)
  let C₅ : Finset W := {a, b, v, p, r}
  have hC₅ : C₅.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hva.symm, hpa.symm, hra.symm]),
      Finset.card_insert_of_notMem (by simp [hvb.symm, hpb.symm, hrb.symm]),
      Finset.card_insert_of_notMem (by simp [hvp, hvr]),
      Finset.card_pair hpr]
  exact (hExt C₅ hC₅).2.2 ⟨a, by simp [C₅], b, by simp [C₅], v, by simp [C₅],
    p, by simp [C₅], r, by simp [C₅],
    hab, hva.symm, hpa.symm, hra.symm, hvb.symm, hpb.symm, hrb.symm, hvp, hvr, hpr,
    hav.symm, hap.symm, har.symm, hbv.symm, hbp.symm, hbr.symm, hpv⟩

lemma extR3_indep_compl_edges_le {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hExt : IsExtR3Free F) (v r : W) (hr : r ∉ insert v (F.neighborFinset v))
    (h3 : 3 ≤ (F.neighborFinset r ∩ F.neighborFinset v).card) :
    (F.induce (F.neighborFinset v : Set W)).edgeFinset.card ≤
      ((F.neighborFinset v \ (F.neighborFinset r ∩ F.neighborFinset v)).card).choose 2 +
      (F.neighborFinset v \ (F.neighborFinset r ∩ F.neighborFinset v)).card := by
  let N := F.neighborFinset v
  let A := F.neighborFinset r ∩ N
  let B := N \ A
  have hind := extR3_nr_indep hExt v r hr h3
  let fB : B → N := fun x => ⟨x.1, Finset.sdiff_subset x.2⟩
  let gBA : (Σ p : B, (F.neighborFinset p.1 ∩ A : Finset W)) → Sym2 N :=
    fun ⟨p, a⟩ => s(⟨p.1, Finset.sdiff_subset p.2⟩,
      ⟨a.1, (Finset.mem_inter.mp (Finset.mem_inter.mp a.2).2).2⟩)
  have hsub : (F.induce (N : Set W)).edgeFinset ⊆
      ((F.induce (B : Set W)).edgeFinset.image (Sym2.map fB)) ∪
        ((Finset.univ : Finset (Σ p : B, (F.neighborFinset p.1 ∩ A : Finset W))).image gBA) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
      have hadj : F.Adj x.1 y.1 := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he; exact he
      by_cases hxA : x.1 ∈ A
      · have hyB : y.1 ∈ B := Finset.mem_sdiff.mpr ⟨y.2, fun hyA => hind x.1 hxA y.1 hyA hadj⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        refine ⟨⟨⟨y.1, hyB⟩, ⟨x.1, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset y.1 x.1).mpr hadj.symm, hxA⟩⟩⟩,
          Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap]; exact congrArg₂ (fun a b : N => s(a, b)) (Subtype.ext rfl) (Subtype.ext rfl)
      · by_cases hyA : y.1 ∈ A
        · have hxB : x.1 ∈ B := Finset.mem_sdiff.mpr ⟨x.2, hxA⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
          refine ⟨⟨⟨x.1, hxB⟩, ⟨y.1, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset x.1 y.1).mpr hadj, hyA⟩⟩⟩,
            Finset.mem_univ _, ?_⟩
          exact congrArg₂ (fun a b : N => s(a, b)) (Subtype.ext rfl) (Subtype.ext rfl)
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
          refine ⟨s(⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxA⟩⟩, ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyA⟩⟩), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]; exact hadj
          · rw [Sym2.map_mk]; rfl
  have hc_sub := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcB : ((F.induce (B : Set W)).edgeFinset.image (Sym2.map fB)).card ≤ B.card.choose 2 := by
    refine Finset.card_image_le.trans ?_
    have hk := (F.induce (B : Set W)).card_edgeFinset_le_card_choose_two
    have hcoe : Fintype.card (B : Set W) = B.card := Fintype.card_coe B
    rwa [hcoe] at hk
  have hcBA : ((Finset.univ : Finset (Σ p : B, (F.neighborFinset p.1 ∩ A : Finset W))).image gBA).card ≤ B.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_sigma]
    have hcap : ∀ p : B, Fintype.card (F.neighborFinset p.1 ∩ A : Finset W) ≤ 1 := fun p => by
      have hcoe : Fintype.card (F.neighborFinset p.1 ∩ A : Finset W) = (F.neighborFinset p.1 ∩ A).card :=
        Fintype.card_coe _
      have hpN : p.1 ∈ N := Finset.sdiff_subset p.2
      have hp_not_r : p.1 ∉ F.neighborFinset r := fun h =>
        (Finset.mem_sdiff.mp p.2).2 (Finset.mem_inter.mpr ⟨h, hpN⟩)
      exact hcoe ▸ extR3_compl_cap_one hExt v r p.1 hr hpN hp_not_r
    calc ∑ p : B, Fintype.card (F.neighborFinset p.1 ∩ A : Finset W)
        ≤ ∑ _p : B, 1 := Finset.sum_le_sum fun p _ => hcap p
      _ = Fintype.card B := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, mul_one]
      _ = B.card := Fintype.card_coe B
  dsimp only [N, A, B] at hc_sub hcB hcBA
  omega

lemma four_vert_edges3_classify {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (v : W)
    {N : Finset W} (hN_sub : N = F.neighborFinset v) (hN4 : N.card = 4)
    (hE3 : (F.induce (N : Set W)).edgeFinset.card = 3)
    (hmax4 : ∀ w : W, F.degree w ≤ 4)
    {r₁ r₂ : W} (hr1N : r₁ ∉ insert v N) (hr2N : r₂ ∉ insert v N) (hr12 : r₁ ≠ r₂)
    (hA1 : (F.neighborFinset r₁ ∩ N).card = 2)
    (hA2 : (F.neighborFinset r₂ ∩ N).card = 2)
    (hAdj12 : F.Adj r₁ r₂) : False := by
  have hvN : v ∉ N := fun h => by rw [hN_sub] at h; exact F.loopless.irrefl v ((F.mem_neighborFinset v v).mp h)
  have hv_adj : ∀ w ∈ N, F.Adj v w := fun w hw => by
    rw [hN_sub] at hw; exact (F.mem_neighborFinset v w).mp hw
  have hsum6 := sum_degIn_eq_twice_card_induce F N
  rw [hE3] at hsum6
  by_cases hex3 : ∃ o ∈ N, (F.neighborFinset o ∩ N).card = 3
  · obtain ⟨o, hoN, ho3⟩ := hex3
    have hr_no_o : ∀ r ∈ ({r₁, r₂} : Finset W), ¬ F.Adj r o := fun r hr hadj => by
      have ho_sub : insert v (F.neighborFinset o ∩ N) ⊆ F.neighborFinset o := fun z hz => by
        rcases Finset.mem_insert.mp hz with hz_eq | hzN
        · rw [hz_eq]; exact (F.mem_neighborFinset o v).mpr (hv_adj o hoN).symm
        · exact (Finset.mem_inter.mp hzN).1
      have hr_not_in : r ∉ insert v (F.neighborFinset o ∩ N) := fun h => by
        have hr_eq : r = r₁ ∨ r = r₂ := by simpa using hr
        rcases Finset.mem_insert.mp h with hrv | hN'
        · rcases hr_eq with rfl | rfl <;>
            [exact hr1N (hrv ▸ Finset.mem_insert_self _ _); exact hr2N (hrv ▸ Finset.mem_insert_self _ _)]
        · have hmem := (Finset.mem_inter.mp hN').2
          rcases hr_eq with rfl | rfl <;> [exact hr1N (Finset.mem_insert_of_mem hmem); exact hr2N (Finset.mem_insert_of_mem hmem)]
      have hsub2 : insert r (insert v (F.neighborFinset o ∩ N)) ⊆ F.neighborFinset o :=
        Finset.insert_subset_iff.mpr ⟨(F.mem_neighborFinset o r).mpr hadj.symm, ho_sub⟩
      have h5 : 5 ≤ F.degree o := by
        rw [← F.card_neighborFinset_eq_degree]
        calc 5 = (F.neighborFinset o ∩ N).card + 1 + 1 := by omega
          _ = (insert r (insert v (F.neighborFinset o ∩ N))).card := by
            rw [Finset.card_insert_of_notMem hr_not_in, Finset.card_insert_of_notMem
              (fun h => hvN (Finset.mem_inter.mp h).2)]
          _ ≤ (F.neighborFinset o).card := Finset.card_le_card hsub2
      have := hmax4 o; omega
    have hr1_sub : F.neighborFinset r₁ ∩ N ⊆ N.erase o := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => by
        subst h
        exact hr_no_o r₁ (Finset.mem_insert_self _ _) ((F.mem_neighborFinset r₁ z).mp (Finset.mem_inter.mp hz).1),
        (Finset.mem_inter.mp hz).2⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.neighborFinset r₁ ∩ N).card)
    have haN : a ∈ N := (Finset.mem_inter.mp ha).2
    have hbN : b ∈ N := (Finset.mem_inter.mp hb).2
    have ha3 : F.neighborFinset o ∩ N = N.erase o := Finset.eq_of_subset_of_card_le
      (fun z hz => Finset.mem_erase.mpr ⟨(F.ne_of_adj ((F.mem_neighborFinset o z).mp
        (Finset.mem_inter.mp hz).1)).symm, (Finset.mem_inter.mp hz).2⟩)
      (by rw [Finset.card_erase_of_mem hoN, hN4, ho3])
    have hoa : F.Adj o a := by
      have hm := ha3.symm ▸ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hr1_sub ha)).1, haN⟩)
      exact (F.mem_neighborFinset o a).mp (Finset.mem_inter.mp hm).1
    have hob : F.Adj o b := by
      have hm := ha3.symm ▸ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hr1_sub hb)).1, hbN⟩)
      exact (F.mem_neighborFinset o b).mp (Finset.mem_inter.mp hm).1
    have hao : a ≠ o := (Finset.mem_erase.mp (hr1_sub ha)).1
    have hbo : b ≠ o := (Finset.mem_erase.mp (hr1_sub hb)).1
    have hva : v ≠ a := fun h => hvN (h ▸ haN); have hvb : v ≠ b := fun h => hvN (h ▸ hbN)
    have hvo : v ≠ o := fun h => hvN (h ▸ hoN)
    have hr1a : r₁ ≠ a := fun h => hr1N (Finset.mem_insert_of_mem (h ▸ haN))
    have hr1b : r₁ ≠ b := fun h => hr1N (Finset.mem_insert_of_mem (h ▸ hbN))
    have hr1o : r₁ ≠ o := fun h => hr1N (Finset.mem_insert_of_mem (h ▸ hoN))
    have hr1v : r₁ ≠ v := fun h => hr1N (h ▸ Finset.mem_insert_self _ _)
    let C₅ : Finset W := {a, b, v, o, r₁}
    have hC₅_card : C₅.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hva.symm, hao, hr1a.symm]),
        Finset.card_insert_of_notMem (by simp [hvb.symm, hbo, hr1b.symm]),
        Finset.card_insert_of_notMem (by simp [hvo, hr1v.symm]),
        Finset.card_pair hr1o.symm]
    exact (hExt C₅ hC₅_card).2.2 ⟨a, by simp [C₅], b, by simp [C₅], v, by simp [C₅],
      o, by simp [C₅], r₁, by simp [C₅],
      hab, hva.symm, hao, hr1a.symm, hvb.symm, hbo, hr1b.symm, hvo, hr1v.symm, hr1o.symm,
      (hv_adj a haN).symm, hoa.symm, (F.mem_neighborFinset r₁ a).mp (Finset.mem_inter.mp ha).1 |>.symm,
      (hv_adj b hbN).symm, hob.symm, (F.mem_neighborFinset r₁ b).mp (Finset.mem_inter.mp hb).1 |>.symm,
      hv_adj o hoN⟩
  · push Not at hex3
    have hle2 : ∀ w ∈ N, (F.neighborFinset w ∩ N).card ≤ 2 := fun w hw => by
      have hne3 := hex3 w hw
      have hw_not : w ∉ F.neighborFinset w ∩ N := fun h =>
        F.loopless.irrefl w ((F.mem_neighborFinset w w).mp (Finset.mem_inter.mp h).1)
      have hsub : F.neighborFinset w ∩ N ⊆ N.erase w := fun z hz =>
        Finset.mem_erase.mpr ⟨fun h => hw_not (h ▸ hz), (Finset.mem_inter.mp hz).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw, hN4] at hc; omega
    by_cases hex0 : ∃ d ∈ N, (F.neighborFinset d ∩ N).card = 0
    · obtain ⟨d, hdN, hd0⟩ := hex0
      let T := N.erase d
      have hT3 : T.card = 3 := by rw [Finset.card_erase_of_mem hdN, hN4]
      have hTE3 : (F.induce (T : Set W)).edgeFinset.card = 3 := by
        have h1 := induce_edges_erase_le F hdN
        have hk2 := (F.induce (T : Set W)).card_edgeFinset_le_card_choose_two
        have hcoe : Fintype.card (T : Set W) = T.card := Fintype.card_coe T
        rw [hcoe, hT3] at hk2; have hc32 : Nat.choose 3 2 = 3 := by decide
        change (F.induce (N : Set W)).edgeFinset.card ≤
          (F.induce (T : Set W)).edgeFinset.card + (F.neighborFinset d ∩ N).card at h1
        omega
      have hc32 : Nat.choose 3 2 = 3 := by decide
      have hTK3 := complete_of_induce_edges_eq_choose2 F (hT3.symm ▸ hc32 ▸ hTE3)
      have hTN : T ⊆ F.neighborFinset v := hN_sub ▸ Finset.erase_subset d N
      have h1T : (F.neighborFinset r₁ ∩ T).card ≤ 1 := extR3_k3_cap hExt v r₁ (hN_sub ▸ hr1N) hTN hT3 hTK3
      have h2T : (F.neighborFinset r₂ ∩ T).card ≤ 1 := extR3_k3_cap hExt v r₂ (hN_sub ▸ hr2N) hTN hT3 hTK3
      have h1d : d ∈ F.neighborFinset r₁ ∩ N := by
        by_contra hn
        have hsub : F.neighborFinset r₁ ∩ N ⊆ F.neighborFinset r₁ ∩ T := fun z hz =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hz), (Finset.mem_inter.mp hz).2⟩⟩
        have := Finset.card_le_card hsub; omega
      have h2d : d ∈ F.neighborFinset r₂ ∩ N := by
        by_contra hn
        have hsub : F.neighborFinset r₂ ∩ N ⊆ F.neighborFinset r₂ ∩ T := fun z hz =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hz), (Finset.mem_inter.mp hz).2⟩⟩
        have := Finset.card_le_card hsub; omega
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem h1d, hA1]; omega : 0 < ((F.neighborFinset r₁ ∩ N).erase d).card)
      obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem h2d, hA2]; omega : 0 < ((F.neighborFinset r₂ ∩ N).erase d).card)
      have hx1d : x₁ ≠ d := (Finset.mem_erase.mp hx₁).1
      have hx2d : x₂ ≠ d := (Finset.mem_erase.mp hx₂).1
      have hx1T : x₁ ∈ T := Finset.mem_erase.mpr ⟨hx1d, (Finset.mem_inter.mp (Finset.mem_erase.mp hx₁).2).2⟩
      have hx2T : x₂ ∈ T := Finset.mem_erase.mpr ⟨hx2d, (Finset.mem_inter.mp (Finset.mem_erase.mp hx₂).2).2⟩
      have hr1_d : F.Adj r₁ d := (F.mem_neighborFinset r₁ d).mp (Finset.mem_inter.mp h1d).1
      have hr2_d : F.Adj r₂ d := (F.mem_neighborFinset r₂ d).mp (Finset.mem_inter.mp h2d).1
      have hr1_x1 : F.Adj r₁ x₁ := (F.mem_neighborFinset r₁ x₁).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx₁).2).1
      have hr2_x2 : F.Adj r₂ x₂ := (F.mem_neighborFinset r₂ x₂).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx₂).2).1
      by_cases hx12 : x₁ = x₂
      · subst hx12
        have hrd1 : r₁ ≠ d := fun h => hr1N (Finset.mem_insert_of_mem (h ▸ hdN))
        have hrd2 : r₂ ≠ d := fun h => hr2N (Finset.mem_insert_of_mem (h ▸ hdN))
        have hrx1 : r₁ ≠ x₁ := fun h => hr1N (Finset.mem_insert_of_mem (h ▸ Finset.mem_of_mem_erase hx1T))
        have hrx2 : r₂ ≠ x₁ := fun h => hr2N (Finset.mem_insert_of_mem (h ▸ Finset.mem_of_mem_erase hx1T))
        have hdv : d ≠ v := fun h => hvN (h ▸ hdN)
        have hx1v : x₁ ≠ v := fun h => hvN (h ▸ Finset.mem_of_mem_erase hx1T)
        have hrv1 : r₁ ≠ v := fun h => hr1N (h ▸ Finset.mem_insert_self _ _)
        have hrv2 : r₂ ≠ v := fun h => hr2N (h ▸ Finset.mem_insert_self _ _)
        let C₅ : Finset W := {d, x₁, r₁, r₂, v}
        have hC₅_card : C₅.card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hx1d.symm, hrd1.symm, hrd2.symm, hdv]),
            Finset.card_insert_of_notMem (by simp [hrx1.symm, hrx2.symm, hx1v]),
            Finset.card_insert_of_notMem (by simp [hr12, hrv1]), Finset.card_pair hrv2]
        exact (hExt C₅ hC₅_card).2.2 ⟨d, by simp [C₅], x₁, by simp [C₅], r₁, by simp [C₅],
          r₂, by simp [C₅], v, by simp [C₅],
          hx1d.symm, hrd1.symm, hrd2.symm, hdv, hrx1.symm, hrx2.symm, hx1v, hr12, hrv1, hrv2,
          hr1_d.symm, hr2_d.symm, (hv_adj d hdN).symm, hr1_x1.symm, hr2_x2.symm,
          (hv_adj x₁ (Finset.mem_of_mem_erase hx1T)).symm, hAdj12⟩
      · obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hx12, hx2T⟩),
            Finset.card_erase_of_mem hx1T, hT3]; omega : 0 < ((T.erase x₁).erase x₂).card)
        have hx32 := (Finset.mem_erase.mp hx₃).1
        have hx31 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1
        have hx3T := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2
        have hx3d : x₃ ≠ d := (Finset.mem_erase.mp hx3T).1
        have hN_ne_r : ∀ w ∈ N, ∀ r ∈ ({r₁, r₂} : Finset W), w ≠ r := fun w hw r hr h => by
          subst h
          rcases Finset.mem_insert.mp hr with rfl | h2
          · exact hr1N (Finset.mem_insert_of_mem hw)
          · exact hr2N (Finset.mem_insert_of_mem ((Finset.mem_singleton.mp h2) ▸ hw))
        exact false_of_six_cycle_ld8 hC6 d r₁ x₁ x₃ x₂ r₂
          (hN_ne_r d hdN r₁ (by simp)) hx1d.symm hx3d.symm hx2d.symm (hN_ne_r d hdN r₂ (by simp))
          (hN_ne_r x₁ (Finset.mem_of_mem_erase hx1T) r₁ (by simp)).symm
          (hN_ne_r x₃ (Finset.mem_of_mem_erase hx3T) r₁ (by simp)).symm
          (hN_ne_r x₂ (Finset.mem_of_mem_erase hx2T) r₁ (by simp)).symm
          hr12
          hx31.symm hx12 (hN_ne_r x₁ (Finset.mem_of_mem_erase hx1T) r₂ (by simp))
          hx32 (hN_ne_r x₃ (Finset.mem_of_mem_erase hx3T) r₂ (by simp))
          (hN_ne_r x₂ (Finset.mem_of_mem_erase hx2T) r₂ (by simp))
          hr1_d.symm hr1_x1 (hTK3 x₁ hx1T x₃ hx3T hx31.symm)
          (hTK3 x₃ hx3T x₂ hx2T hx32) hr2_x2.symm hr2_d
    · push Not at hex0
      have hge1 : ∀ w ∈ N, 1 ≤ (F.neighborFinset w ∩ N).card := fun w hw => by
        have := hex0 w hw; omega
      let D2 := N.filter fun w => (F.neighborFinset w ∩ N).card = 2
      have hD2_card : D2.card = 2 := by
        have hp := (Finset.sum_filter_add_sum_filter_not N (fun w => (F.neighborFinset w ∩ N).card = 2)
          (fun w => (F.neighborFinset w ∩ N).card)).symm
        have h2s : ∑ w ∈ D2, (F.neighborFinset w ∩ N).card = 2 * D2.card := by
          calc ∑ w ∈ D2, (F.neighborFinset w ∩ N).card = ∑ _w ∈ D2, 2 :=
                Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
            _ = 2 * D2.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
        have h1s : ∑ w ∈ N.filter (fun w => ¬ (F.neighborFinset w ∩ N).card = 2),
            (F.neighborFinset w ∩ N).card = (N.filter fun w => ¬ (F.neighborFinset w ∩ N).card = 2).card := by
          calc ∑ w ∈ N.filter _, (F.neighborFinset w ∩ N).card
              = ∑ _w ∈ N.filter _, 1 := Finset.sum_congr rfl fun w hw => by
                have hwN := (Finset.mem_filter.mp hw).1; have hne2 := (Finset.mem_filter.mp hw).2
                have := hle2 w hwN; have := hge1 w hwN; omega
            _ = (N.filter _).card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
        have hfc := Finset.card_filter_add_card_filter_not (fun w => (F.neighborFinset w ∩ N).card = 2) (s := N)
        rw [hN4] at hfc; dsimp only [D2] at h2s ⊢; omega
      obtain ⟨b, c, hbc, hD2_eq⟩ := Finset.card_eq_two.mp hD2_card
      have hbD : b ∈ D2 := hD2_eq ▸ Finset.mem_insert_self _ _
      have hcD : c ∈ D2 := hD2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hbN : b ∈ N := (Finset.mem_filter.mp hbD).1
      have hcN : c ∈ N := (Finset.mem_filter.mp hcD).1
      have hb2 : (F.neighborFinset b ∩ N).card = 2 := (Finset.mem_filter.mp hbD).2
      have hc2 : (F.neighborFinset c ∩ N).card = 2 := (Finset.mem_filter.mp hcD).2
      have hRest_card : (N \ D2).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ N), hN4, hD2_card]
      obtain ⟨a, d, had, hRest_eq⟩ := Finset.card_eq_two.mp hRest_card
      have haR : a ∈ N \ D2 := hRest_eq ▸ Finset.mem_insert_self _ _
      have hdR : d ∈ N \ D2 := hRest_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have haN : a ∈ N := (Finset.mem_sdiff.mp haR).1
      have hdN : d ∈ N := (Finset.mem_sdiff.mp hdR).1
      have ha1 : (F.neighborFinset a ∩ N).card = 1 := by
        have := hle2 a haN; have := hge1 a haN; have hn : a ∉ D2 := (Finset.mem_sdiff.mp haR).2
        simp only [D2, Finset.mem_filter, haN, true_and] at hn; omega
      have hd1 : (F.neighborFinset d ∩ N).card = 1 := by
        have := hle2 d hdN; have := hge1 d hdN; have hn : d ∉ D2 := (Finset.mem_sdiff.mp hdR).2
        simp only [D2, Finset.mem_filter, hdN, true_and] at hn; omega
      have hbc_adj : F.Adj b c := by
        by_contra hnbc
        have hb_sub : F.neighborFinset b ∩ N ⊆ N \ D2 := fun z hz =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2, fun hz2 => by
            rw [hD2_eq] at hz2
            rcases Finset.mem_insert.mp hz2 with hz_b | hb_c
            · exact F.loopless.irrefl b ((F.mem_neighborFinset b b).mp (hz_b ▸ (Finset.mem_inter.mp hz).1))
            · rw [Finset.mem_singleton] at hb_c
              exact hnbc ((F.mem_neighborFinset b c).mp (hb_c ▸ (Finset.mem_inter.mp hz).1))⟩
        have hb_eq : F.neighborFinset b ∩ N = N \ D2 := Finset.eq_of_subset_of_card_le hb_sub (by omega)
        have hc_sub : F.neighborFinset c ∩ N ⊆ N \ D2 := fun z hz =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2, fun hz2 => by
            rw [hD2_eq] at hz2
            rcases Finset.mem_insert.mp hz2 with hz_b | hc_c
            · exact hnbc ((F.mem_neighborFinset c b).mp (hz_b ▸ (Finset.mem_inter.mp hz).1)).symm
            · rw [Finset.mem_singleton] at hc_c
              exact F.loopless.irrefl c ((F.mem_neighborFinset c c).mp (hc_c ▸ (Finset.mem_inter.mp hz).1))⟩
        have hc_eq : F.neighborFinset c ∩ N = N \ D2 := Finset.eq_of_subset_of_card_le hc_sub (by omega)
        have hba : F.Adj a b := ((F.mem_neighborFinset b a).mp (Finset.mem_inter.mp
          (hb_eq.symm ▸ haR)).1).symm
        have hca : F.Adj a c := ((F.mem_neighborFinset c a).mp (Finset.mem_inter.mp
          (hc_eq.symm ▸ haR)).1).symm
        have h2le := (Finset.one_lt_card.mpr ⟨b, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset a b).mpr hba, hbN⟩,
          c, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset a c).mpr hca, hcN⟩, hbc⟩)
        omega
      have hex_b_other : ∃ u ∈ N \ D2, F.Adj b u := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(F.mem_neighborFinset b c).mpr hbc_adj, hcN⟩), hb2]
          omega : 0 < ((F.neighborFinset b ∩ N).erase c).card)
        have huc := (Finset.mem_erase.mp hu).1
        have hu' := Finset.mem_inter.mp (Finset.mem_erase.mp hu).2
        have hub : u ≠ b := (F.ne_of_adj ((F.mem_neighborFinset b u).mp hu'.1)).symm
        refine ⟨u, Finset.mem_sdiff.mpr ⟨hu'.2, fun h => ?_⟩, (F.mem_neighborFinset b u).mp hu'.1⟩
        rw [hD2_eq] at h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hub h1
        · exact huc (Finset.mem_singleton.mp h2)
      obtain ⟨u₁, hu₁R, hbu1⟩ := hex_b_other
      have hex_c_other : ∃ u ∈ N \ D2, F.Adj c u := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(F.mem_neighborFinset c b).mpr hbc_adj.symm, hbN⟩), hc2]
          omega : 0 < ((F.neighborFinset c ∩ N).erase b).card)
        have hub := (Finset.mem_erase.mp hu).1
        have hu' := Finset.mem_inter.mp (Finset.mem_erase.mp hu).2
        have huc : u ≠ c := (F.ne_of_adj ((F.mem_neighborFinset c u).mp hu'.1)).symm
        refine ⟨u, Finset.mem_sdiff.mpr ⟨hu'.2, fun h => ?_⟩, (F.mem_neighborFinset c u).mp hu'.1⟩
        rw [hD2_eq] at h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hub h1
        · exact huc (Finset.mem_singleton.mp h2)
      obtain ⟨u₂, hu₂R, hcu2⟩ := hex_c_other
      have hu12 : u₁ ≠ u₂ := fun h => by
        subst h
        have hu1_1 : (F.neighborFinset u₁ ∩ N).card = 1 := by
          rw [hRest_eq] at hu₁R
          rcases Finset.mem_insert.mp hu₁R with rfl | h2
          · exact ha1
          · rw [Finset.mem_singleton.mp h2]; exact hd1
        have h2le := (Finset.one_lt_card.mpr ⟨b, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset u₁ b).mpr hbu1.symm, hbN⟩,
          c, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset u₁ c).mpr hcu2.symm, hcN⟩, hbc⟩)
        omega
      have hu1N : u₁ ∈ N := (Finset.mem_sdiff.mp hu₁R).1
      have hu2N : u₂ ∈ N := (Finset.mem_sdiff.mp hu₂R).1
      have hu1b : u₁ ≠ b := F.ne_of_adj hbu1.symm
      have hu1c : u₁ ≠ c := fun h => (Finset.mem_sdiff.mp hu₁R).2 (h ▸ hD2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hu2b : u₂ ≠ b := fun h => (Finset.mem_sdiff.mp hu₂R).2 (h ▸ hD2_eq ▸ Finset.mem_insert_self _ _)
      have hu2c : u₂ ≠ c := F.ne_of_adj hcu2.symm
      have hvu1 : v ≠ u₁ := fun h => hvN (h ▸ hu1N); have hvb : v ≠ b := fun h => hvN (h ▸ hbN)
      have hvc : v ≠ c := fun h => hvN (h ▸ hcN); have hvu2 : v ≠ u₂ := fun h => hvN (h ▸ hu2N)
      let C₅ : Finset W := {v, u₁, b, c, u₂}
      have hC₅_card : C₅.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hvu1, hvb, hvc, hvu2]),
          Finset.card_insert_of_notMem (by simp [hu1b, hu1c, hu12]),
          Finset.card_insert_of_notMem (by simp [hbc, hu2b.symm]),
          Finset.card_pair hu2c.symm]
      exact (hExt C₅ hC₅_card).2.1 ⟨v, by simp [C₅], u₁, by simp [C₅], b, by simp [C₅],
        c, by simp [C₅], u₂, by simp [C₅],
        hvu1, hvb, hvc, hvu2, hu1b, hu1c, hu12, hbc, hu2b.symm, hu2c.symm,
        hv_adj u₁ hu1N, hv_adj b hbN, hv_adj c hcN, hv_adj u₂ hu2N, hbu1.symm, hbc_adj, hcu2⟩

end LD7
