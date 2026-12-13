/-
  `LD7/ExtR3_Nbhd.lean`: Barrier 2 (`|U| ∈ {0, 1}`, `Δ = 7`) `ExtR3` neighborhood edge bounds
  (`PROOF_1D_D7.md` §3.1 Lemma D5(3)): `extR3_nbhd_edges_le_of_not_dvd3` and
  `extR3_nbhd_edges_le_six` (`≤ 5` or `2K₃`).
-/

import LD7.ExtR3_Conn

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma edgeFinset_card_eq_of_bij {W U : Type*} [Fintype W] [Fintype U]
    (F : SimpleGraph W) (G₀ : SimpleGraph U) {N : Finset W}
    (f : U → W) (hf_inj : Function.Injective f)
    (hf_mem : ∀ u, f u ∈ N) (hf_surj : ∀ w ∈ N, ∃ u, f u = w)
    (hf_adj : ∀ u₁ u₂, G₀.Adj u₁ u₂ ↔ F.Adj (f u₁) (f u₂)) :
    G₀.edgeFinset.card = (F.induce (N : Set W)).edgeFinset.card := by
  let g : U → N := fun u => ⟨f u, hf_mem u⟩
  have hg_inj : Function.Injective g := fun u₁ u₂ h => hf_inj (congrArg (fun z : N => z.1) h)
  refine Finset.card_bij (fun e _ => Sym2.map g e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u₁ u₂ =>
      have hadj : G₀.Adj u₁ u₂ := G₀.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
      exact (hf_adj u₁ u₂).mp hadj
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective hg_inj heq
  · intro e' he'
    induction e' using Sym2.ind with
    | _ x y =>
      have hadjF : F.Adj x.1 y.1 := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'; exact he'
      obtain ⟨u₁, hu₁⟩ := hf_surj x.1 x.2
      obtain ⟨u₂, hu₂⟩ := hf_surj y.1 y.2
      have hadjG : G₀.Adj u₁ u₂ := (hf_adj u₁ u₂).mpr (by rw [hu₁, hu₂]; exact hadjF)
      refine ⟨s(u₁, u₂), SimpleGraph.mem_edgeFinset.mpr hadjG, ?_⟩
      rw [Sym2.map_mk]
      exact congrArg₂ (fun a b : N => s(a, b)) (Subtype.ext hu₁) (Subtype.ext hu₂)

private lemma nbhd_comp_bounds {W U : Type*} [Fintype W] [Fintype U]
    {F : SimpleGraph W} (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (v : W)
    (G₀ : SimpleGraph U) (f : U → W) (hf_inj : Function.Injective f)
    (hf_mem : ∀ u, f u ∈ F.neighborFinset v)
    (hf_adj : ∀ u₁ u₂, G₀.Adj u₁ u₂ ↔ F.Adj (f u₁) (f u₂)) :
    (∀ c : G₀.ConnectedComponent, c.supp.ncard ≠ 3 →
      (G₀.induce c.supp).edgeFinset.card + 1 ≤ c.supp.ncard) ∧
    (∀ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card ≤ c.supp.ncard) ∧
    ((∑ c : G₀.ConnectedComponent, c.supp.ncard) = Fintype.card U) := by
  have hP5 : IsP5Free G₀ := by
    rintro ⟨u₀, u₁, u₂, u₃, u₄, hnd, e01, e12, e23, e34⟩
    have hP5F := c6free_neighbor_p5free F hC6 v
    exact hP5F
      ⟨⟨f u₀, hf_mem u₀⟩, ⟨f u₁, hf_mem u₁⟩, ⟨f u₂, hf_mem u₂⟩,
       ⟨f u₃, hf_mem u₃⟩, ⟨f u₄, hf_mem u₄⟩,
       hnd.map (f := fun u : U => (⟨f u, hf_mem u⟩ : F.neighborFinset v))
         (fun x y h => hf_inj (congrArg (fun z : F.neighborFinset v => z.1) h)),
       (hf_adj u₀ u₁).mp e01, (hf_adj u₁ u₂).mp e12,
       (hf_adj u₂ u₃).mp e23, (hf_adj u₃ u₄).mp e34⟩
  have h4 : ∀ c : G₀.ConnectedComponent, ∀ S₀ : Finset c.supp, S₀.card = 4 →
      ((G₀.induce c.supp).induce (S₀ : Set c.supp)).edgeFinset.card ≤ 3 := by
    intro c S₀ hS₀
    let S₀' : Finset W := S₀.image (fun x : c.supp => f x.1)
    have hinj : Function.Injective (fun x : c.supp => f x.1) := fun x y h =>
      Subtype.ext (hf_inj h)
    have hS₀' : S₀'.card = 4 := by rw [Finset.card_image_of_injective S₀ hinj, hS₀]
    have hsub : S₀' ⊆ F.neighborFinset v := fun w hw => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
      exact hf_mem x.1
    have hle3 := extR3_four_set_edges_le_three hExt v hsub hS₀'
    let g : S₀ → S₀' := fun x => ⟨f x.1.1, Finset.mem_image_of_mem _ x.2⟩
    have hg_inj : Function.Injective g := fun x y h =>
      Subtype.ext (Subtype.ext (hf_inj (congrArg (fun z : S₀' => z.1) h)))
    have hcard_le : ((G₀.induce c.supp).induce (S₀ : Set c.supp)).edgeFinset.card ≤
        (F.induce (S₀' : Set W)).edgeFinset.card := by
      refine Finset.card_le_card_of_injOn (Sym2.map g) ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hadjG : G₀.Adj x.1.1 y.1.1 := by
            rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
            exact he
          rw [Sym2.map_mk, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact (hf_adj x.1.1 y.1.1).mp hadjG
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective hg_inj heq
    exact hcard_le.trans hle3
  have hcomp_ne3 : ∀ c : G₀.ConnectedComponent,
      c.supp.ncard ≠ 3 → (G₀.induce c.supp).edgeFinset.card + 1 ≤ c.supp.ncard := by
    intro c hcne3
    have hc_card : Fintype.card c.supp = c.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hconn : (G₀.induce c.supp).Connected := (c.maximal_connected_induce_supp).1
    have hpos : 1 ≤ Fintype.card c.supp := Fintype.card_pos_iff.mpr hconn.nonempty
    have hc_p5 : IsP5Free (G₀.induce c.supp) := by
      rintro ⟨u₀, u₁, u₂, u₃, u₄, hnd, e01, e12, e23, e34⟩
      exact hP5 ⟨u₀.1, u₁.1, u₂.1, u₃.1, u₄.1, hnd.map Subtype.val_injective, e01, e12, e23, e34⟩
    have h1 := extR3_conn_edges_le_pred hconn hc_p5 (h4 c) (hc_card ▸ hcne3) hpos
    rw [hc_card] at h1
    exact h1
  have hcomp_le : ∀ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card ≤ c.supp.ncard := by
    intro c
    by_cases hc3 : c.supp.ncard = 3
    · have hc_card : Fintype.card c.supp = 3 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hc3]
      have hk2 := (G₀.induce c.supp).card_edgeFinset_le_card_choose_two
      rw [hc_card] at hk2; have hc : Nat.choose 3 2 = 3 := by decide
      omega
    · have := hcomp_ne3 c hc3; omega
  have hsum_ncard : (∑ c : G₀.ConnectedComponent, c.supp.ncard) = Fintype.card U := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := G₀.connectedComponentMk) (s := (Finset.univ : Finset U))
      (t := (Finset.univ : Finset G₀.ConnectedComponent)) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have heq : Fintype.card c.supp =
        Fintype.card (Finset.univ.filter fun w : U => G₀.connectedComponentMk w = c) :=
      Fintype.card_congr
        { toFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
          invFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    have hflt_coe : Fintype.card (Finset.univ.filter fun w : U => G₀.connectedComponentMk w = c) =
        (Finset.univ.filter fun w : U => G₀.connectedComponentMk w = c).card := Fintype.card_coe _
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at heq
    rw [hflt_coe] at heq
    exact heq
  exact ⟨hcomp_ne3, hcomp_le, hsum_ncard⟩

private lemma exists_comp_ne_three {U : Type*} [Fintype U] (G₀ : SimpleGraph U)
    (hsum : (∑ c : G₀.ConnectedComponent, c.supp.ncard) = Fintype.card U)
    (hndiv : Fintype.card U % 3 ≠ 0) :
    ∃ c₀ : G₀.ConnectedComponent, c₀.supp.ncard ≠ 3 := by
  by_contra hall
  push Not at hall
  have h3 : Fintype.card U = 3 * (Finset.univ : Finset G₀.ConnectedComponent).card := by
    rw [← hsum, Finset.sum_congr rfl fun c _ => hall c,
      Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
  exact hndiv (by rw [h3]; exact Nat.mul_mod_right 3 _)

private lemma not_dvd3_abstract {W U : Type*} [Fintype W] [Fintype U]
    {F : SimpleGraph W} (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (v : W)
    (G₀ : SimpleGraph U) (f : U → W) (hf_inj : Function.Injective f)
    (hf_mem : ∀ u, f u ∈ F.neighborFinset v)
    (hf_surj : ∀ w ∈ F.neighborFinset v, ∃ u, f u = w)
    (hf_adj : ∀ u₁ u₂, G₀.Adj u₁ u₂ ↔ F.Adj (f u₁) (f u₂))
    (hf_card : Fintype.card U = (F.neighborFinset v).card)
    (hndiv : (F.neighborFinset v).card % 3 ≠ 0) :
    (F.induce (F.neighborFinset v : Set W)).edgeFinset.card + 1 ≤ (F.neighborFinset v).card := by
  obtain ⟨hcomp_ne3, hcomp_le, hsum_ncard⟩ :=
    nbhd_comp_bounds hC6 hExt v G₀ f hf_inj hf_mem hf_adj
  obtain ⟨c₀, hc₀⟩ := exists_comp_ne_three G₀ hsum_ncard (hf_card ▸ hndiv)
  have hdecomp : G₀.edgeFinset.card =
      ∑ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card :=
    card_edgeFinset_eq_sum_components_d7 G₀
  have hlt : ∑ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card <
      ∑ c : G₀.ConnectedComponent, c.supp.ncard :=
    Finset.sum_lt_sum (fun c _ => hcomp_le c)
      ⟨c₀, Finset.mem_univ c₀, Nat.lt_of_succ_le (hcomp_ne3 c₀ hc₀)⟩
  have heq_edges := edgeFinset_card_eq_of_bij F G₀ f hf_inj hf_mem hf_surj hf_adj
  rw [← hdecomp, heq_edges, hsum_ncard, hf_card] at hlt
  exact hlt

/-- **Lemma D5(3a) (`PROOF_1D_D7.md` §3.1):** If `3 ∤ |N_F(v)|`, then `|E(F[N_F(v)])| + 1 ≤ |N_F(v)|`. -/
theorem extR3_nbhd_edges_le_of_not_dvd3 {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (v : W)
    (hndiv : (F.neighborFinset v).card % 3 ≠ 0) :
    (F.induce (F.neighborFinset v : Set W)).edgeFinset.card + 1 ≤ (F.neighborFinset v).card :=
  not_dvd3_abstract hC6 hExt v (F.induce (F.neighborFinset v : Set W))
    Subtype.val Subtype.val_injective (fun u => u.2) (fun w hw => ⟨⟨w, hw⟩, rfl⟩)
    (fun _ _ => Iff.rfl) (Fintype.card_coe (F.neighborFinset v)) hndiv

private lemma le_six_abstract {W U : Type*} [Fintype W] [Fintype U]
    {F : SimpleGraph W} (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (v : W)
    (G₀ : SimpleGraph U) (f : U → W) (hf_inj : Function.Injective f)
    (hf_mem : ∀ u, f u ∈ F.neighborFinset v)
    (hf_surj : ∀ w ∈ F.neighborFinset v, ∃ u, f u = w)
    (hf_adj : ∀ u₁ u₂, G₀.Adj u₁ u₂ ↔ F.Adj (f u₁) (f u₂))
    (hf_card : Fintype.card U = (F.neighborFinset v).card)
    (h6 : (F.neighborFinset v).card = 6) :
    (F.induce (F.neighborFinset v : Set W)).edgeFinset.card ≤ 5 ∨
      ((F.induce (F.neighborFinset v : Set W)).edgeFinset.card = 6 ∧
        ∃ T₁ T₂ : Finset W, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = F.neighborFinset v ∧
          T₁.card = 3 ∧ T₂.card = 3 ∧
          (∀ x ∈ T₁, ∀ y ∈ T₁, x ≠ y → F.Adj x y) ∧
          (∀ x ∈ T₂, ∀ y ∈ T₂, x ≠ y → F.Adj x y)) := by
  obtain ⟨hcomp_ne3, hcomp_le, hsum_ncard⟩ :=
    nbhd_comp_bounds hC6 hExt v G₀ f hf_inj hf_mem hf_adj
  have hdecomp : G₀.edgeFinset.card =
      ∑ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card :=
    card_edgeFinset_eq_sum_components_d7 G₀
  have heq_edges := edgeFinset_card_eq_of_bij F G₀ f hf_inj hf_mem hf_surj hf_adj
  have hU6 : Fintype.card U = 6 := hf_card.trans h6
  have hle6 : G₀.edgeFinset.card ≤ 6 := by
    calc G₀.edgeFinset.card
        = ∑ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card := hdecomp
      _ ≤ ∑ c : G₀.ConnectedComponent, c.supp.ncard := Finset.sum_le_sum fun c _ => hcomp_le c
      _ = Fintype.card U := hsum_ncard
      _ = 6 := hU6
  by_cases hle5 : (F.induce (F.neighborFinset v : Set W)).edgeFinset.card ≤ 5
  · exact Or.inl hle5
  · right
    have heq6_ind : (F.induce (F.neighborFinset v : Set W)).edgeFinset.card = 6 := by omega
    have heq6 : G₀.edgeFinset.card = 6 := heq_edges.trans heq6_ind
    refine ⟨heq6_ind, ?_⟩
    have hall3 : ∀ c : G₀.ConnectedComponent, c.supp.ncard = 3 ∧
        (G₀.induce c.supp).edgeFinset.card = 3 := by
      intro c
      have hce : (G₀.induce c.supp).edgeFinset.card = c.supp.ncard := by
        by_contra hne
        have hlt_c : (G₀.induce c.supp).edgeFinset.card < c.supp.ncard := by
          have := hcomp_le c; omega
        have hlt_sum : ∑ x : G₀.ConnectedComponent, (G₀.induce x.supp).edgeFinset.card <
            ∑ x : G₀.ConnectedComponent, x.supp.ncard :=
          Finset.sum_lt_sum (fun x _ => hcomp_le x) ⟨c, Finset.mem_univ c, hlt_c⟩
        rw [← hdecomp, heq6, hsum_ncard, hU6] at hlt_sum
        exact Nat.lt_irrefl 6 hlt_sum
      have hc3 : c.supp.ncard = 3 := by
        by_contra hne3
        have := hcomp_ne3 c hne3; omega
      exact ⟨hc3, hc3 ▸ hce⟩
    have hcomp_cnt : (Finset.univ : Finset G₀.ConnectedComponent).card = 2 := by
      have h3 : 6 = 3 * (Finset.univ : Finset G₀.ConnectedComponent).card := by
        rw [← hU6, ← hsum_ncard, Finset.sum_congr rfl fun c _ => (hall3 c).1,
          Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
      omega
    obtain ⟨c₁, c₂, hc12, hc_eq⟩ := Finset.card_eq_two.mp hcomp_cnt
    let toFin : G₀.ConnectedComponent → Finset W := fun c =>
      (Finset.univ.filter fun u : U => G₀.connectedComponentMk u = c).image f
    have hT_props : ∀ c : G₀.ConnectedComponent,
        (toFin c).card = 3 ∧ (∀ x ∈ toFin c, ∀ y ∈ toFin c, x ≠ y → F.Adj x y) := by
      intro c
      let Sc := Finset.univ.filter fun u : U => G₀.connectedComponentMk u = c
      have hSc_card : Sc.card = 3 := by
        have heq : Fintype.card c.supp = Sc.card := by
          have hcoe : Fintype.card (Sc : Set U) = Sc.card := Fintype.card_coe Sc
          rw [← hcoe]
          exact Fintype.card_congr
            { toFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
              invFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
        have hnc : Fintype.card c.supp = c.supp.ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        rw [(hall3 c).1] at hnc
        exact heq.symm.trans hnc
      have hto_card : (toFin c).card = 3 := by
        dsimp [toFin]; rw [Finset.card_image_of_injective _ hf_inj, hSc_card]
      refine ⟨hto_card, ?_⟩
      let g : c.supp → toFin c := fun x => ⟨f x.1, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)⟩
      have hg_inj : Function.Injective g := fun x y h =>
        Subtype.ext (hf_inj (congrArg (fun z : toFin c => z.1) h))
      have hsub_ind : (G₀.induce c.supp).edgeFinset.card ≤
          (F.induce (toFin c : Set W)).edgeFinset.card := by
        refine Finset.card_le_card_of_injOn (Sym2.map g) ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hadjG : G₀.Adj x.1 y.1 := by
              rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
              exact he
            rw [Sym2.map_mk, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact (hf_adj x.1 y.1).mp hadjG
        · intro e₁ _ e₂ _ heq
          exact Sym2.map.injective hg_inj heq
      have hcoe_to : Fintype.card (toFin c : Set W) = (toFin c).card := Fintype.card_coe (toFin c)
      have h3_edges : (F.induce (toFin c : Set W)).edgeFinset.card = 3 := by
        have hk2 := (F.induce (toFin c : Set W)).card_edgeFinset_le_card_choose_two
        rw [hcoe_to, hto_card] at hk2
        have hc : Nat.choose 3 2 = 3 := by decide
        have hlo : 3 ≤ (F.induce (toFin c : Set W)).edgeFinset.card :=
          (hall3 c).2 ▸ hsub_ind
        omega
      intro x hx y hy hxy
      by_contra hn
      let G' : SimpleGraph (toFin c : Set W) :=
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
      have hsub_G' : insert s(⟨x, hx⟩, ⟨y, hy⟩) (F.induce (toFin c : Set W)).edgeFinset ⊆
          G'.edgeFinset := by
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
      have hnot_old : s(⟨x, hx⟩, ⟨y, hy⟩) ∉ (F.induce (toFin c : Set W)).edgeFinset := fun h => by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h; exact hn h
      have h4_le : 4 ≤ G'.edgeFinset.card := by
        have h1 := Finset.card_le_card hsub_G'
        rw [Finset.card_insert_of_notMem hnot_old, h3_edges] at h1
        exact h1
      have hk2 := G'.card_edgeFinset_le_card_choose_two
      rw [hcoe_to, hto_card] at hk2
      have hc : Nat.choose 3 2 = 3 := by decide
      omega
    have hdisj12 : Disjoint (toFin c₁) (toFin c₂) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp hw2
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      rw [hf_inj heq.symm, h2] at h1
      exact hc12 h1.symm
    have hunion : toFin c₁ ∪ toFin c₂ = F.neighborFinset v := by
      ext w
      simp only [Finset.mem_union, toFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) <;> exact hf_mem u
      · intro hwN
        obtain ⟨u, rfl⟩ := hf_surj w hwN
        have hc : G₀.connectedComponentMk u ∈ ({c₁, c₂} : Finset G₀.ConnectedComponent) := by
          rw [← hc_eq]; exact Finset.mem_univ _
        rcases Finset.mem_insert.mp hc with h1 | h2
        · exact Or.inl ⟨u, h1, rfl⟩
        · exact Or.inr ⟨u, Finset.mem_singleton.mp h2, rfl⟩
    exact ⟨toFin c₁, toFin c₂, hdisj12, hunion, (hT_props c₁).1, (hT_props c₂).1,
      (hT_props c₁).2, (hT_props c₂).2⟩

/-- **Lemma D5(3b) (`PROOF_1D_D7.md` §3.1):** At `|N_F(v)| = 6`, either `|E(F[N_F(v)])| ≤ 5`
    or `F[N_F(v)] ≅ 2K₃` (partitioned into two vertex-disjoint triangles `T₁, T₂`). -/
theorem extR3_nbhd_edges_le_six {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (v : W)
    (h6 : (F.neighborFinset v).card = 6) :
    (F.induce (F.neighborFinset v : Set W)).edgeFinset.card ≤ 5 ∨
      ((F.induce (F.neighborFinset v : Set W)).edgeFinset.card = 6 ∧
        ∃ T₁ T₂ : Finset W, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = F.neighborFinset v ∧
          T₁.card = 3 ∧ T₂.card = 3 ∧
          (∀ x ∈ T₁, ∀ y ∈ T₁, x ≠ y → F.Adj x y) ∧
          (∀ x ∈ T₂, ∀ y ∈ T₂, x ≠ y → F.Adj x y)) :=
  le_six_abstract hC6 hExt v (F.induce (F.neighborFinset v : Set W))
    Subtype.val Subtype.val_injective (fun u => u.2) (fun w hw => ⟨⟨w, hw⟩, rfl⟩)
    (fun _ _ => Iff.rfl) (Fintype.card_coe (F.neighborFinset v)) h6

end LD7
