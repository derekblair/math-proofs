/-
  `LD3/CaseU4.lean`: Full resolution of `|U| = 4` for `Δ ≥ 11` (`PROOF_1A.md` §6),
  with private `finset_sum_eq_one_exists` (`MAJOR-3` fix), `r_x^{C₀}`-safe accounting
  (`k3_u4_accounting`), and subtraction-free Subcases 4.1A & 4.1B.
-/

import LD3.CommonC6
import LD3.TutteBergeEasy
import Mathlib.Data.Finset.Max

namespace LD3

open scoped Classical
open SimpleGraph CCKP43

/-- `MAJOR-3` fix: extract the unique support element when a `ℕ`-valued `Finset.sum` equals `1`. -/
private lemma finset_sum_eq_one_exists {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℕ} (h : ∑ x ∈ s, f x = 1) :
    ∃ x₀ ∈ s, f x₀ = 1 ∧ ∀ x ∈ s, x ≠ x₀ → f x = 0 := by
  have hne : ∃ x₀ ∈ s, f x₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [Finset.sum_eq_zero h0] at h
    omega
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  have hsplit := Finset.add_sum_erase s f hx₀
  have hfx₀_eq : f x₀ = 1 := by omega
  have hrest : ∑ x ∈ s.erase x₀, f x = 0 := by omega
  refine ⟨x₀, hx₀, hfx₀_eq, fun x hx hne' => ?_⟩
  exact (Finset.sum_eq_zero_iff.mp hrest) x (Finset.mem_erase.mpr ⟨hne', hx⟩)

/-- Subcase 4.1 structure lemma: `compHalfSum = 1` extracts a unique nontrivial component `C₀`. -/
lemma exists_unique_comp_of_compHalfSum_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) (h1 : compHalfSum H U = 1) :
    ∃ (C₀ : Finset V),
      Disjoint U C₀ ∧ C₀.card ≤ 3 ∧
      (H.induce (C₀ : Set V)).edgeFinset.card ≤ 3 ∧
      (delGraph H U).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card := by
  obtain ⟨c₀, _, hc₀_one, hc_other⟩ :=
    finset_sum_eq_one_exists (s := (Finset.univ : Finset (delGraph H U).ConnectedComponent))
      (f := fun c => c.supp.ncard / 2) h1
  let W := ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts
  let C₀ : Finset V := Finset.univ.filter fun v =>
    ∃ hv : v ∈ W, (⟨v, hv⟩ : W) ∈ c₀.supp
  have hdisj : Disjoint U C₀ := by
    rw [Finset.disjoint_left]
    intro v hvU hvC
    obtain ⟨hvW, _⟩ := (Finset.mem_filter.mp hvC).2
    exact hvW.2 hvU
  have hc₀_card : C₀.card = c₀.supp.ncard := by
    have hcongr : Fintype.card C₀ = Fintype.card c₀.supp := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x =>
            ⟨⟨x.1, ((Finset.mem_filter.mp x.2).2).choose⟩,
              ((Finset.mem_filter.mp x.2).2).choose_spec⟩
          invFun := fun y =>
            ⟨y.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2⟩⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun y => Subtype.ext (Subtype.ext rfl) }
    rw [← Fintype.card_coe C₀, hcongr, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hC₀_le : C₀.card ≤ 3 := by omega
  have heC₀_le : (H.induce (C₀ : Set V)).edgeFinset.card ≤ 3 := by
    have hk2 : (H.induce (C₀ : Set V)).edgeFinset.card ≤ (Fintype.card (C₀ : Set V)).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    have hcard_coe : Fintype.card (C₀ : Set V) = C₀.card := Fintype.card_coe C₀
    rw [hcard_coe] at hk2
    have hch : (C₀.card).choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 hC₀_le
    have h32 : Nat.choose 3 2 = 3 := by decide
    omega
  let toSupp : C₀ → c₀.supp := fun x =>
    ⟨⟨x.1, ((Finset.mem_filter.mp x.2).2).choose⟩,
      ((Finset.mem_filter.mp x.2).2).choose_spec⟩
  have htoSupp_inj : Function.Injective toSupp := fun x₁ x₂ h =>
    Subtype.ext (congrArg (fun z : c₀.supp => z.1.1) h)
  have hedges_eq :
      (H.induce (C₀ : Set V)).edgeFinset.card =
        ((delGraph H U).induce c₀.supp).edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map toSupp e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.Adj x.1 y.1 := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he
        have hadj' : ((delGraph H U).induce c₀.supp).Adj (toSupp x) (toSupp y) :=
          ⟨(toSupp x).1.2, (toSupp y).1.2, hadj⟩
        rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hadj'
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective htoSupp_inj heq
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hadjH : H.Adj x.1.1 y.1.1 := he.2.2
        have hxC : x.1.1 ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩
        have hyC : y.1.1 ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2⟩
        refine ⟨s(⟨x.1.1, hxC⟩, ⟨y.1.1, hyC⟩), ?_, ?_⟩
        · simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
            using hadjH
        · have h1x : toSupp ⟨x.1.1, hxC⟩ = x := Subtype.ext (Subtype.ext rfl)
          have h1y : toSupp ⟨y.1.1, hyC⟩ = y := Subtype.ext (Subtype.ext rfl)
          rw [Sym2.map_mk, h1x, h1y]
  have hsum_del :
      (delGraph H U).edgeFinset.card = ((delGraph H U).induce c₀.supp).edgeFinset.card := by
    rw [card_edgeFinset_delGraph_eq_sum_components H U]
    refine Finset.sum_eq_single c₀ ?_ (fun h => absurd (Finset.mem_univ c₀) h)
    intro c _ hne
    have h0 : c.supp.ncard / 2 = 0 := hc_other c (Finset.mem_univ c) hne
    have hc_card : Fintype.card c.supp = c.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hle1 : Fintype.card c.supp ≤ 1 := by omega
    have hk2 : ((delGraph H U).induce c.supp).edgeFinset.card ≤ (Fintype.card c.supp).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    have hch : (Fintype.card c.supp).choose 2 = 0 := by
      rcases (by omega : Fintype.card c.supp = 0 ∨ Fintype.card c.supp = 1) with h | h <;> simp [h]
    omega
  refine ⟨C₀, hdisj, hC₀_le, heC₀_le, ?_⟩
  rw [hsum_del]
  convert hedges_eq.symm

/-- **Lemma 6.1 (`PROOF_1A.md`, Finding F5 `k3_u4_accounting`):**
    Exact `r_x^{C₀}`-safe accounting in subtraction-free `ℕ` form. -/
theorem k3_u4_accounting {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 4) (hdisj : Disjoint U C₀) (hC₀_card : C₀.card ≤ 3)
    (hdel : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
            ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card) :
    let H := edgeInducedGraph G S hS.1
    let I₀ := (Finset.univ \ U) \ C₀
    let dx := fun x => (G.neighborFinset x ∩ U).card
    let cx := fun x => (G.neighborFinset x ∩ C₀).card
    let rxC₀ := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ C₀).card
    let rxI₀ := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ I₀).card
    let ex := fun x => (Δ - G.degree x) + rxC₀ x + rxI₀ x
    let eGU := (G.induce (U : Set V)).edgeFinset.card
    let eHU := (H.induce (U : Set V)).edgeFinset.card
    let m_ex := eGU - eHU
    let eC₀ := (H.induce (C₀ : Set V)).edgeFinset.card
    (∀ x ∈ U, cx x ≤ 3) ∧
    (∀ x ∈ U, (G.neighborFinset x ∩ I₀).card + dx x + cx x ≤ Δ) ∧
    (∀ x ∈ U, (H.neighborFinset x ∩ I₀).card + dx x + cx x + ex x = Δ + rxC₀ x) ∧
    eHU ≤ eGU ∧
    S.card + eGU + m_ex + (∑ x ∈ U, ex x) = 4 * Δ + eC₀ := by
  intro H I₀ dx cx rxC₀ rxI₀ ex eGU eHU m_ex eC₀
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have hnbr_sub : ∀ x : V, H.neighborFinset x ⊆ G.neighborFinset x := fun x y hy =>
    (G.mem_neighborFinset x y).mpr (hH_le ((H.mem_neighborFinset x y).mp hy))
  have hcx_le : ∀ x ∈ U, cx x ≤ 3 := fun x _ =>
    (Finset.card_le_card Finset.inter_subset_right).trans hC₀_card
  have hpart_set : ∀ (N : Finset V),
      N.card = (N ∩ U).card + (N ∩ C₀).card + (N ∩ I₀).card := by
    intro N
    have hUC : Disjoint (N ∩ U) (N ∩ C₀) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hUI : Disjoint (N ∩ U) (N ∩ I₀) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1).2
          (Finset.mem_inter.mp h1).2
    have hCI : Disjoint (N ∩ C₀) (N ∩ I₀) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have heq : N = (N ∩ U) ∪ ((N ∩ C₀) ∪ (N ∩ I₀)) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, I₀, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    conv_lhs => rw [heq]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hUC, hUI⟩),
      Finset.card_union_of_disjoint hCI]
    omega
  have hG_deg_split : ∀ x : V,
      G.degree x = dx x + cx x + (G.neighborFinset x ∩ I₀).card := fun x => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact hpart_set (G.neighborFinset x)
  have hSub_split : ∀ (x : V) (A : Finset V),
      (G.neighborFinset x ∩ A).card =
        (H.neighborFinset x ∩ A).card + ((G.neighborFinset x \ H.neighborFinset x) ∩ A).card := by
    intro x A
    have hsub : H.neighborFinset x ∩ A ⊆ G.neighborFinset x ∩ A :=
      Finset.inter_subset_inter_right (hnbr_sub x)
    have hsdiff : (G.neighborFinset x ∩ A) \ (H.neighborFinset x ∩ A) =
        (G.neighborFinset x \ H.neighborFinset x) ∩ A := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hsum := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff] at hsum
    omega
  have hS_ub : ∀ x ∈ U, (G.neighborFinset x ∩ I₀).card + dx x + cx x ≤ Δ := fun x _ => by
    have hd := hdeg x
    have hsp := hG_deg_split x
    omega
  have hN_eq : ∀ x ∈ U, (H.neighborFinset x ∩ I₀).card + dx x + cx x + ex x = Δ + rxC₀ x := by
    intro x _
    have hd := hdeg x
    have hsp := hG_deg_split x
    have hI := hSub_split x I₀
    dsimp [ex, rxI₀]
    omega
  have heHU_le : eHU ≤ eGU := by
    refine Finset.card_le_card (SimpleGraph.edgeFinset_mono ?_)
    intro a b hab
    exact hH_le hab
  have hsum_degH :
      (∑ x ∈ U, H.degree x) + (∑ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card) +
        (∑ x ∈ U, ex x) = 4 * Δ := by
    have hpt : ∀ x ∈ U,
        H.degree x + ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card + ex x = Δ := by
      intro x _
      have hHsp : H.degree x =
          (H.neighborFinset x ∩ U).card + (H.neighborFinset x ∩ C₀).card +
          (H.neighborFinset x ∩ I₀).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact hpart_set (H.neighborFinset x)
      have hU_sp := hSub_split x U
      have hC_sp := hSub_split x C₀
      have hI_sp := hSub_split x I₀
      have hGsp := hG_deg_split x
      have hd := hdeg x
      dsimp [ex, rxC₀, rxI₀, dx, cx] at *
      omega
    calc
      (∑ x ∈ U, H.degree x) +
          (∑ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card) +
          (∑ x ∈ U, ex x)
          = ∑ x ∈ U, (H.degree x +
              ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card + ex x) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = ∑ _x ∈ U, Δ := Finset.sum_congr rfl hpt
      _ = 4 * Δ := by rw [Finset.sum_const_nat (fun _ _ => rfl), hU, Nat.mul_comm]
  have hind_deg : ∀ (F : SimpleGraph V),
      (∑ x ∈ U, (F.neighborFinset x ∩ U).card) = 2 * (F.induce (U : Set V)).edgeFinset.card := by
    intro F
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (F.induce (U : Set V))]
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
    · intro y hy
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
      exact (F.mem_neighborFinset x.1 y).mp (Finset.mem_inter.mp hy).1
    · intro _ _ _ _ heq
      exact congrArg Subtype.val heq
    · intro y hy
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hy
      exact ⟨y.1, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩,
        Subtype.ext rfl⟩
  have hsum_dxEx :
      2 * eHU + (∑ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card) = 2 * eGU := by
    have hG2 := hind_deg G
    have hH2 := hind_deg H
    have hadd : (∑ x ∈ U, (H.neighborFinset x ∩ U).card) +
        (∑ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card) =
        ∑ x ∈ U, (G.neighborFinset x ∩ U).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => (hSub_split x U).symm
    dsimp [eHU, eGU]
    omega
  have hsplit := card_edgeFinset_add_induce_eq H U
  have hS_card : S.card = H.edgeFinset.card :=
    congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hdel' : (delGraph H U).edgeFinset.card = eC₀ := hdel
  refine ⟨hcx_le, hS_ub, hN_eq, heHU_le, ?_⟩
  dsimp [m_ex, eC₀, eGU, eHU] at *
  omega

/-- **Lemma 6.2 (`PROOF_1A.md`):** Triple-intersection bound on `I₀` for `u₁, u₂, u₃ ∈ U`. -/
lemma u4_triple_inter_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀)
    {g d_c : V → ℕ}
    (hN : ∀ x ∈ U, Δ ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card + g x)
    (hS_ub : ∀ x ∈ U, (G.neighborFinset x ∩ I₀).card + d_c x ≤ Δ)
    {u₁ u₂ u₃ : V} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U)
    (h13 : u₃ ≠ u₁) (h23 : u₃ ≠ u₂) (hn13 : ¬ G.Adj u₃ u₁) (hn23 : ¬ G.Adj u₃ u₂) :
    Δ + d_c u₃ ≤
      ((G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃) ∩ I₀).card +
      max (g u₃) (g u₁) + max (g u₃) (g u₂) + 2 := by
  have hs1 := (step5_bipartite_C6_common_nbrs hS hC6 hdisj hu₃ hu₁ h13 hn13).2
  have hs2 := (step5_bipartite_C6_common_nbrs hS hC6 hdisj hu₃ hu₂ h23 hn23).2
  have hN1 := hN u₁ hu₁
  have hN2 := hN u₂ hu₂
  have hN3 := hN u₃ hu₃
  have hS3 := hS_ub u₃ hu₃
  have htri := card_inter_tri_bound
    (G.neighborFinset u₁ ∩ I₀) (G.neighborFinset u₂ ∩ I₀) (G.neighborFinset u₃ ∩ I₀)
  have heq2 : (G.neighborFinset u₁ ∩ I₀) ∩ (G.neighborFinset u₂ ∩ I₀) ∩
      (G.neighborFinset u₃ ∩ I₀) =
      (G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃) ∩ I₀ := by
    ext z
    simp only [Finset.mem_inter]
    tauto
  rw [heq2] at htri
  have hm1 : Δ ≤ ((G.neighborFinset u₃ ∩ I₀) ∩ (G.neighborFinset u₁ ∩ I₀)).card +
      max (g u₃) (g u₁) + 1 := by omega
  have hm2 : Δ ≤ ((G.neighborFinset u₃ ∩ I₀) ∩ (G.neighborFinset u₂ ∩ I₀)).card +
      max (g u₃) (g u₂) + 1 := by omega
  omega

/-- **Theorem 6.3 (`PROOF_1A.md`):** Full refutation of `|U| = 4` for all `Δ ≥ 11`. -/
theorem case_U_eq_4 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 11 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 4)
    (hTB : compHalfSum (edgeInducedGraph G S hS.1) U ≤ 1) :
    S.card ≤ 5 * Δ - 10 := by
  set H := edgeInducedGraph G S hS.1
  have hS_eq : S.card = H.edgeFinset.card :=
    congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hsum_deg : ∑ x ∈ U, H.degree x ≤ 4 * Δ := by
    calc
      ∑ x ∈ U, H.degree x ≤ ∑ _x ∈ U, Δ := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact (edgeInducedGraph_degree_le G S hS.1 x).trans (hdeg x)
      _ = 4 * Δ := by rw [Finset.sum_const_nat (fun _ _ => rfl), hU, Nat.mul_comm]
  rcases (by omega : compHalfSum H U = 0 ∨ compHalfSum H U = 1) with h0 | h1
  · have hdel0 := delGraph_edges_zero_of_compHalfSum_zero H U h0
    have hsplit := card_edgeFinset_le_sum_deg_add_del H U
    omega
  · by_contra hlt
    have hbig : 5 * Δ ≤ S.card + 9 := by omega
    obtain ⟨C₀, hdisjC₀, hC₀_card, hC₀_e, hdel⟩ :=
      exists_unique_comp_of_compHalfSum_one H U h1
    let I₀ := (Finset.univ \ U) \ C₀
    let dx : V → ℕ := fun x => (G.neighborFinset x ∩ U).card
    let cx : V → ℕ := fun x => (G.neighborFinset x ∩ C₀).card
    let rxC₀ : V → ℕ := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ C₀).card
    let rxI₀ : V → ℕ := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ I₀).card
    let ex : V → ℕ := fun x => (Δ - G.degree x) + rxC₀ x + rxI₀ x
    let eGU := (G.induce (U : Set V)).edgeFinset.card
    let eHU := (H.induce (U : Set V)).edgeFinset.card
    let m_ex := eGU - eHU
    let eC₀ := (H.induce (C₀ : Set V)).edgeFinset.card
    have hacc := k3_u4_accounting hdeg hS hU hdisjC₀ hC₀_card hdel
    change (∀ x ∈ U, cx x ≤ 3) ∧
      (∀ x ∈ U, (G.neighborFinset x ∩ I₀).card + dx x + cx x ≤ Δ) ∧
      (∀ x ∈ U, (H.neighborFinset x ∩ I₀).card + dx x + cx x + ex x = Δ + rxC₀ x) ∧
      eHU ≤ eGU ∧
      S.card + eGU + m_ex + (∑ x ∈ U, ex x) = 4 * Δ + eC₀ at hacc
    rcases hacc with ⟨hcx_le, hS_ub, hN_eq, heHU_le, h_eq⟩
    have hdisjI₀ : Disjoint U I₀ := by
      rw [Finset.disjoint_left]
      intro x hxU hxI
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxI).1).2 hxU
    have hN_ge : ∀ x ∈ U, Δ ≤ (H.neighborFinset x ∩ I₀).card + (dx x + cx x + ex x) := by
      intro x hx
      have h := hN_eq x hx
      omega
    have hS_ub' : ∀ x ∈ U, (G.neighborFinset x ∩ I₀).card + (dx x + cx x) ≤ Δ := by
      intro x hx
      have h := hS_ub x hx
      omega
    have hbudget : eGU + (∑ x ∈ U, ex x) ≤ 1 := by
      change eC₀ ≤ 3 at hC₀_e
      omega
    rcases (by omega : (eGU = 0 ∧ ∑ x ∈ U, ex x ≤ 1) ∨ (eGU = 1 ∧ ∑ x ∈ U, ex x = 0)) with
      ⟨heGU0, he1⟩ | ⟨heGU1, he0⟩
    · have hdx0 : ∀ x ∈ U, dx x = 0 := by
        intro x hx
        by_contra hpos
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < dx x)
        obtain ⟨hadj, hyU⟩ := Finset.mem_inter.mp hy
        have hadj' : G.Adj x y := (G.mem_neighborFinset x y).mp hadj
        have hmem : s(⟨x, hx⟩, ⟨y, hyU⟩) ∈ (G.induce (U : Set V)).edgeFinset := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
            using hadj'
        have hpos_e : 0 < eGU := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      have hnadj_U : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y := by
        intro x hx y hy hadj
        have hmem : s(⟨x, hx⟩, ⟨y, hy⟩) ∈ (G.induce (U : Set V)).edgeFinset := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
            using hadj
        have hpos_e : 0 < eGU := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      let U0 := U.filter fun x => ex x = 0
      have hU0_diff : (U \ U0).card ≤ ∑ x ∈ U, ex x := by
        have h1_le : (U \ U0).card ≤ ∑ x ∈ U \ U0, ex x := by
          calc
            (U \ U0).card = ∑ _x ∈ U \ U0, 1 :=
              (Finset.sum_const_nat (fun _ _ => rfl)).trans (by simp) |>.symm
            _ ≤ ∑ x ∈ U \ U0, ex x := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx' := Finset.mem_sdiff.mp hx
              have hne0 : ex x ≠ 0 := fun h => hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, h⟩)
              omega
        exact h1_le.trans (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
      have hU0_card : 3 ≤ U0.card := by
        have hsum_card := Finset.card_sdiff_add_card_inter U U0
        have hinter : U ∩ U0 = U0 := Finset.inter_eq_right.mpr (Finset.filter_subset _ U)
        rw [hinter] at hsum_card
        omega
      obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h12, h13, h23⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < U0.card)
      let T : Finset V := {v₁, v₂, v₃}
      have hT_sub : T ⊆ U0 := by
        intro x hx
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hT_card : T.card = 3 := by
        simp only [T]
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      obtain ⟨u₃, hu₃T, hu₃_max⟩ := Finset.exists_max_image T cx ⟨v₁, by simp [T]⟩
      have hTer_card : (T.erase u₃).card = 2 := by
        rw [Finset.card_erase_of_mem hu₃T, hT_card]
      obtain ⟨u₁, hu₁_er, u₂, hu₂_er, hu12⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (T.erase u₃).card)
      have hu₁T : u₁ ∈ T := (Finset.mem_erase.mp hu₁_er).2
      have hu₂T : u₂ ∈ T := (Finset.mem_erase.mp hu₂_er).2
      have h13' : u₃ ≠ u₁ := (Finset.mem_erase.mp hu₁_er).1.symm
      have h23' : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₂_er).1.symm
      have hu₁U0 : u₁ ∈ U0 := hT_sub hu₁T
      have hu₂U0 : u₂ ∈ U0 := hT_sub hu₂T
      have hu₃U0 : u₃ ∈ U0 := hT_sub hu₃T
      have hu₁U : u₁ ∈ U := (Finset.mem_filter.mp hu₁U0).1
      have hu₂U : u₂ ∈ U := (Finset.mem_filter.mp hu₂U0).1
      have hu₃U : u₃ ∈ U := (Finset.mem_filter.mp hu₃U0).1
      have heu₁ : ex u₁ = 0 := (Finset.mem_filter.mp hu₁U0).2
      have heu₂ : ex u₂ = 0 := (Finset.mem_filter.mp hu₂U0).2
      have heu₃ : ex u₃ = 0 := (Finset.mem_filter.mp hu₃U0).2
      have htri := u4_triple_inter_bound hS hC6 hdisjI₀ hN_ge hS_ub'
        hu₁U hu₂U hu₃U h13' h23' (hnadj_U u₃ hu₃U u₁ hu₁U) (hnadj_U u₃ hu₃U u₂ hu₂U)
      have hdx1 : dx u₁ = 0 := hdx0 u₁ hu₁U
      have hdx2 : dx u₂ = 0 := hdx0 u₂ hu₂U
      have hdx3 : dx u₃ = 0 := hdx0 u₃ hu₃U
      have hcx1 : cx u₁ ≤ cx u₃ := hu₃_max u₁ hu₁T
      have hcx2 : cx u₂ ≤ cx u₃ := hu₃_max u₂ hu₂T
      have hcx3 : cx u₃ ≤ 3 := hcx_le u₃ hu₃U
      let Y := (G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃) ∩ I₀
      have hY_card : 3 ≤ Y.card := by
        dsimp [Y]
        omega
      let X : Finset V := {u₁, u₂, u₃}
      have hX_disj : Disjoint X Y :=
        Finset.disjoint_of_subset_left (by
          intro x hx
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjI₀)
      have hX_card : 3 ≤ X.card := by
        simp only [X]
        rw [Finset.card_insert_of_notMem (by simp [hu12, h13'.symm]),
          Finset.card_insert_of_notMem (by simp [h23'.symm]), Finset.card_singleton]
      have hadj_XY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := by
        intro x hx y hy
        have hy' := (Finset.mem_inter.mp hy).1
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy'
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hy'.1.1
        · exact hy'.1.2
        · exact hy'.2
      exact K33_contains_C6 hX_disj hX_card hY_card hadj_XY hC6
    · have hex0 : ∀ x ∈ U, ex x = 0 := fun x hx =>
        Finset.sum_eq_zero_iff.mp he0 x hx
      obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp heGU1
      induction e using Sym2.ind with
      | _ v_pt w_pt =>
        rcases v_pt with ⟨v, hvU⟩
        rcases w_pt with ⟨w, hwU⟩
        have he_mem : s((⟨v, hvU⟩ : U), (⟨w, hwU⟩ : U)) ∈
            (G.induce (U : Set V)).edgeFinset := by
          rw [he_eq]
          exact Finset.mem_singleton_self _
        have hvw_adj : G.Adj v w := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
            using he_mem
        have hvw_ne : v ≠ w := G.ne_of_adj hvw_adj
        have hU_vw : (U \ {v, w}).card = 2 := by
          have hsub : ({v, w} : Finset V) ⊆ U := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have h2 : ({v, w} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]
          have hsum := Finset.card_sdiff_add_card_eq_card hsub
          omega
        obtain ⟨u₁, hu₁s, u₂, hu₂s, hu12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (U \ {v, w}).card)
        have hu₁U : u₁ ∈ U := (Finset.mem_sdiff.mp hu₁s).1
        have hu₂U : u₂ ∈ U := (Finset.mem_sdiff.mp hu₂s).1
        have hu₁_ne : u₁ ≠ v ∧ u₁ ≠ w := by
          have hnot := (Finset.mem_sdiff.mp hu₁s).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hnot
        have hu₂_ne : u₂ ≠ v ∧ u₂ ≠ w := by
          have hnot := (Finset.mem_sdiff.mp hu₂s).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hnot
        have honly_edge : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y →
            (x = v ∧ y = w) ∨ (x = w ∧ y = v) := by
          intro x hx y hy hadj
          have hmem : s((⟨x, hx⟩ : U), (⟨y, hy⟩ : U)) ∈
              (G.induce (U : Set V)).edgeFinset := by
            simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
              using hadj
          rw [he_eq, Finset.mem_singleton, Sym2.eq_iff] at hmem
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          · right; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        have hdx1 : dx u₁ = 0 := by
          by_contra hpos
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < dx u₁)
          obtain ⟨hadj, hyU⟩ := Finset.mem_inter.mp hy
          rcases honly_edge u₁ hu₁U y hyU ((G.mem_neighborFinset u₁ y).mp hadj) with
            ⟨h, _⟩ | ⟨h, _⟩
          · exact hu₁_ne.1 h
          · exact hu₁_ne.2 h
        have hdx2 : dx u₂ = 0 := by
          by_contra hpos
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < dx u₂)
          obtain ⟨hadj, hyU⟩ := Finset.mem_inter.mp hy
          rcases honly_edge u₂ hu₂U y hyU ((G.mem_neighborFinset u₂ y).mp hadj) with
            ⟨h, _⟩ | ⟨h, _⟩
          · exact hu₂_ne.1 h
          · exact hu₂_ne.2 h
        have hdx3 : dx v = 1 := by
          have hsub : G.neighborFinset v ∩ U = {w} := by
            ext y
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro ⟨hadj, hyU⟩
              rcases honly_edge v hvU y hyU hadj with ⟨_, rfl⟩ | ⟨h, _⟩
              · rfl
              · exact absurd h hvw_ne
            · rintro rfl
              exact ⟨hvw_adj, hwU⟩
          dsimp [dx]
          rw [hsub, Finset.card_singleton]
        have hn13 : ¬ G.Adj v u₁ := fun hadj => by
          rcases honly_edge v hvU u₁ hu₁U hadj with ⟨_, h⟩ | ⟨h, _⟩
          · exact hu₁_ne.2 h
          · exact hvw_ne h
        have hn23 : ¬ G.Adj v u₂ := fun hadj => by
          rcases honly_edge v hvU u₂ hu₂U hadj with ⟨_, h⟩ | ⟨h, _⟩
          · exact hu₂_ne.2 h
          · exact hvw_ne h
        have htri := u4_triple_inter_bound hS hC6 hdisjI₀ hN_ge hS_ub'
          hu₁U hu₂U hvU hu₁_ne.1.symm hu₂_ne.1.symm hn13 hn23
        have heu₁ : ex u₁ = 0 := hex0 u₁ hu₁U
        have heu₂ : ex u₂ = 0 := hex0 u₂ hu₂U
        have hev : ex v = 0 := hex0 v hvU
        have hcx1 : cx u₁ ≤ 3 := hcx_le u₁ hu₁U
        have hcx2 : cx u₂ ≤ 3 := hcx_le u₂ hu₂U
        have hcx3 : cx v ≤ 3 := hcx_le v hvU
        let Y := (G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset v) ∩ I₀
        have hY_card : 3 ≤ Y.card := by
          dsimp [Y]
          omega
        let X : Finset V := {u₁, u₂, v}
        have hX_disj : Disjoint X Y :=
          Finset.disjoint_of_subset_left (by
            intro x hx
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption)
            (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjI₀)
        have hX_card : 3 ≤ X.card := by
          simp only [X]
          rw [Finset.card_insert_of_notMem (by simp [hu12, hu₁_ne.1]),
            Finset.card_insert_of_notMem (by simp [hu₂_ne.1]), Finset.card_singleton]
        have hadj_XY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := by
          intro x hx y hy
          have hy' := (Finset.mem_inter.mp hy).1
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy'
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hy'.1.1
          · exact hy'.1.2
          · exact hy'.2
        exact K33_contains_C6 hX_disj hX_card hY_card hadj_XY hC6

end LD3
