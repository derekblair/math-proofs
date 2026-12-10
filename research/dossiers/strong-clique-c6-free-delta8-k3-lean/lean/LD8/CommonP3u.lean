/-
  `LD8/CommonP3u.lean`: Shared 6-cycle helpers and Lemma C12 (`P3_plus_u_C6`, `p3_plus_u_trigger`),
  reused by both `|U| = 4` (`CaseU4_D8`) and `|U| = 5` (`CaseU5_D8`).
-/

import LD3.CommonC6

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3

/-- Close `False` from `IsC6Free G` given 6 vertices, `Nodup`, and 6 cycle adjacencies. -/
lemma false_of_six_cycle_nodup {V : Type*} {G : SimpleGraph V} (hC6 : IsC6Free G)
    (v₁ v₂ v₃ v₄ v₅ v₆ : V)
    (hnd : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup)
    (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃) (e34 : G.Adj v₃ v₄)
    (e45 : G.Adj v₄ v₅) (e56 : G.Adj v₅ v₆) (e61 : G.Adj v₆ v₁) : False := by
  have hchain : [v₁, v₂, v₃, v₄, v₅, v₆].IsChain G.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨e12, e23, e34, e45, e56⟩
  have hclose : G.Adj
      ([v₁, v₂, v₃, v₄, v₅, v₆].getLast (by simp))
      ([v₁, v₂, v₃, v₄, v₅, v₆].head (by simp)) := by
    simpa using e61
  exact hC6 (list_to_isCycle [v₁, v₂, v₃, v₄, v₅, v₆] (by simp) hnd hchain hclose)

/-- Close `False` from `IsC6Free G` given 6 vertices, 15 pairwise distinctness proofs, and 6 edges. -/
lemma false_of_six_cycle_ld8 {V : Type*} {G : SimpleGraph V} (hC6 : IsC6Free G)
    (v₁ v₂ v₃ v₄ v₅ v₆ : V)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆)
    (h56 : v₅ ≠ v₆)
    (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃) (e34 : G.Adj v₃ v₄)
    (e45 : G.Adj v₄ v₅) (e56 : G.Adj v₅ v₆) (e61 : G.Adj v₆ v₁) : False := by
  have hnd : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
      ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  exact false_of_six_cycle_nodup hC6 v₁ v₂ v₃ v₄ v₅ v₆ hnd e12 e23 e34 e45 e56 e61

/-- **Lemma C12 (`PROOF_1C_D8.md` §4.1):** Shared `P3+u` pattern (`u` plus path `a-w-b` in `U`,
    with `|S_u^0 ∩ S_a^0| ≥ 1` and `|S_u^0 ∩ S_b^0| ≥ 2`) yields a `C₆` in `G`. -/
theorem P3_plus_u_C6 {V : Type*} [Fintype V] {G : SimpleGraph V} {U I₀ : Finset V}
    (hdisj : Disjoint U I₀) {u a w b : V}
    (hu : u ∈ U) (ha : a ∈ U) (hw : w ∈ U) (hb : b ∈ U)
    (hua : u ≠ a) (huw : u ≠ w) (hub : u ≠ b) (haw : a ≠ w) (hab : a ≠ b) (hwb : w ≠ b)
    (h_aw : G.Adj a w) (h_wb : G.Adj w b)
    (h1 : 1 ≤ (G.neighborFinset u ∩ G.neighborFinset a ∩ I₀).card)
    (h2 : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset b ∩ I₀).card) :
    ¬ IsC6Free G := by
  intro hC6
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ G.neighborFinset a ∩ I₀).card)
  have hx_int := Finset.mem_inter.mp hx
  have hx_ua := Finset.mem_inter.mp hx_int.1
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx_ua.1
  have hxa : G.Adj x a := ((G.mem_neighborFinset a x).mp hx_ua.2).symm
  have hxI : x ∈ I₀ := hx_int.2
  let Sb := (G.neighborFinset u ∩ G.neighborFinset b ∩ I₀).erase x
  have hSb_pos : 0 < Sb.card := by
    dsimp [Sb]
    by_cases hmem : x ∈ G.neighborFinset u ∩ G.neighborFinset b ∩ I₀
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hSb_pos
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hy_mem := Finset.mem_erase.mp hy |>.2
  have hy_int := Finset.mem_inter.mp hy_mem
  have hy_ub := Finset.mem_inter.mp hy_int.1
  have hby : G.Adj b y := (G.mem_neighborFinset b y).mp hy_ub.2
  have hyu : G.Adj y u := ((G.mem_neighborFinset u y).mp hy_ub.1).symm
  have hyI : y ∈ I₀ := hy_int.2
  have hUI : ∀ z ∈ U, ∀ t ∈ I₀, z ≠ t := fun z hz t ht heq =>
    Finset.disjoint_left.mp hdisj hz (heq ▸ ht)
  exact false_of_six_cycle_ld8 hC6 u x a w b y
    (hUI u hu x hxI) hua huw hub (hUI u hu y hyI)
    (hUI a ha x hxI).symm (hUI w hw x hxI).symm (hUI b hb x hxI).symm hyx.symm
    haw hab (hUI a ha y hyI)
    hwb (hUI w hw y hyI)
    (hUI b hb y hyI)
    hux hxa h_aw h_wb hby hyu

/-- **Step 5 `P3+u` Trigger (`PROOF_1C_D8.md` §4.1):** Under Step 5 hypotheses on disjoint `U, I₀`,
    if `a-w-b` is a `P₃` in `G[U]`, `u` is non-adjacent to `a, b`, and
    `max (g u) (g a) + 3 ≤ Δ` and `max (g u) (g b) + 2 ≤ Δ`, then `False`. -/
theorem p3_plus_u_trigger {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀) {g : V → ℕ}
    (hN : ∀ x ∈ U, Δ ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card + g x)
    {u a w b : V} (hu : u ∈ U) (ha : a ∈ U) (hw : w ∈ U) (hb : b ∈ U)
    (hua : u ≠ a) (huw : u ≠ w) (hub : u ≠ b) (haw : a ≠ w) (hab : a ≠ b) (hwb : w ≠ b)
    (h_aw : G.Adj a w) (h_wb : G.Adj w b) (hn_ua : ¬ G.Adj u a) (hn_ub : ¬ G.Adj u b)
    (hga : max (g u) (g a) + 3 ≤ Δ) (hgb : max (g u) (g b) + 2 ≤ Δ) :
    False := by
  have hsa := (step5_bipartite_C6_common_nbrs hS hC6 hdisj hu ha hua hn_ua).2
  have hsb := (step5_bipartite_C6_common_nbrs hS hC6 hdisj hu hb hub hn_ub).2
  have hNu := hN u hu
  have hNa := hN a ha
  have hNb := hN b hb
  have heq_ua : (G.neighborFinset u ∩ I₀) ∩ (G.neighborFinset a ∩ I₀) =
      G.neighborFinset u ∩ G.neighborFinset a ∩ I₀ := by
    ext z; simp only [Finset.mem_inter]; tauto
  have heq_ub : (G.neighborFinset u ∩ I₀) ∩ (G.neighborFinset b ∩ I₀) =
      G.neighborFinset u ∩ G.neighborFinset b ∩ I₀ := by
    ext z; simp only [Finset.mem_inter]; tauto
  change min ((edgeInducedGraph G S hS.1).neighborFinset u ∩ I₀).card
      ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card ≤
      ((G.neighborFinset u ∩ I₀) ∩ (G.neighborFinset a ∩ I₀)).card + 1 at hsa
  change min ((edgeInducedGraph G S hS.1).neighborFinset u ∩ I₀).card
      ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card ≤
      ((G.neighborFinset u ∩ I₀) ∩ (G.neighborFinset b ∩ I₀)).card + 1 at hsb
  rw [heq_ua] at hsa
  rw [heq_ub] at hsb
  have h2 : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset a ∩ I₀).card := by omega
  have h1 : 1 ≤ (G.neighborFinset u ∩ G.neighborFinset b ∩ I₀).card := by omega
  exact P3_plus_u_C6 hdisj hu hb hw ha hub huw hua hwb.symm hab.symm haw.symm
    h_wb.symm h_aw.symm h1 h2 hC6

end LD8
