/-
  `LD10/CaseU4_D10.lean`: Full resolution of `|U| = 4` for `10 ≤ Δ` (`PROOF_1B_D10.md` §3.4,
  Theorem B8). Dispatches `H[C₀] ≅ K₃` to `LD10.case_U_eq_4_k3_killer` and closes
  `|E(H[C₀])| ≤ 2` via `LD3.k3_u4_accounting`, `LD3.u4_triple_inter_bound`, and
  `LD3.K33_contains_C6` (reusing Subcases 4.1A/4.1B from `LD3/CaseU4.lean:359–574`).
-/

import LD3.CaseU4
import LD10.CaseU4_K3
import Mathlib.Data.Finset.Max

namespace LD10

open scoped Classical
open SimpleGraph CCKP43 LD3

private lemma close_u4_K33 {V : Type*} [Fintype V] {G : SimpleGraph V} (hC6 : IsC6Free G)
    {U I₀ : Finset V} (hdisjI₀ : Disjoint U I₀)
    {u₁ u₂ u₃ : V} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₃ ≠ u₁) (h23 : u₃ ≠ u₂)
    (hY : 3 ≤ ((G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃) ∩ I₀).card) :
    False := by
  let Y := (G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃) ∩ I₀
  let X : Finset V := {u₁, u₂, u₃}
  have hX_disj : Disjoint X Y :=
    Finset.disjoint_of_subset_left (by
      intro x hx
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjI₀)
  have hX_card : 3 ≤ X.card := by
    simp only [X]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13.symm]),
      Finset.card_insert_of_notMem (by simp [h23.symm]), Finset.card_singleton]
  have hadj_XY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := by
    intro x hx y hy
    have hy' := (Finset.mem_inter.mp hy).1
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy'
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hy'.1.1
    · exact hy'.1.2
    · exact hy'.2
  exact K33_contains_C6 hX_disj hX_card hY hadj_XY hC6

/-- **Theorem B8 (`PROOF_1B_D10.md` §3.4):** Full refutation of `|U| = 4` for all `Δ ≥ 10`. -/
theorem case_U_eq_4_d10 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 10 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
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
  · obtain ⟨C₀, hdisjC₀, hC₀_card, _, hdel, hdel_mem, hdich⟩ :=
      exists_unique_comp_k3_or_le_two H U h1
    rcases hdich with hC₀_le2 | ⟨p, q, r, hpq, hpr, hqr, hC₀_eq, hpqH, hqrH, hrpH⟩
    · by_contra hlt
      have hbig : 5 * Δ ≤ S.card + 9 := by omega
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
      rcases hacc with ⟨hcx_le, hS_ub, hN_eq, _, h_eq⟩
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
        change eC₀ ≤ 2 at hC₀_le2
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
        exact close_u4_K33 hC6 hdisjI₀ hu₁U hu₂U hu₃U hu12 h13' h23' (by omega)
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
          exact close_u4_K33 hC6 hdisjI₀ hu₁U hu₂U hvU hu12 hu₁_ne.1.symm hu₂_ne.1.symm (by omega)
    · exact case_U_eq_4_k3_killer (by omega : 7 ≤ Δ) hdeg hC6 hS hU hdisjC₀
        hpq hpr hqr hC₀_eq hpqH hqrH hrpH hdel_mem

end LD10