/-
  `LD7/Common2K2.lean`: Shared `2K₂` and complement-triangle `C₆` builders and Step 5 triggers
  (`PROOF_1D_D7.md` Lemma D1 `twoK2_C6`/`twoK2_trigger` and Lemma D16 Rule M4 `comp_tri_C6`/`comp_tri_trigger`).
-/

import LD8.CommonP3u
import LD3.CommonC6

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3

/-- **Lemma D1(1) (`PROOF_1D_D7.md` §2.1):** Shared `2K₂` pattern on disjoint `U, I₀`
    (`a₁-b₁`, `a₂-b₂` in `U`, `|S_{a₁}^0 ∩ S_{a₂}^0| ≥ 2`, `|S_{b₁}^0 ∩ S_{b₂}^0| ≥ 1`) yields `C₆`. -/
theorem twoK2_C6 {V : Type*} [Fintype V] {G : SimpleGraph V} {U I₀ : Finset V}
    (hdisj : Disjoint U I₀) {a₁ b₁ a₂ b₂ : V}
    (ha₁ : a₁ ∈ U) (hb₁ : b₁ ∈ U) (ha₂ : a₂ ∈ U) (hb₂ : b₂ ∈ U)
    (ha1b1 : a₁ ≠ b₁) (ha1a2 : a₁ ≠ a₂) (ha1b2 : a₁ ≠ b₂)
    (hb1a2 : b₁ ≠ a₂) (hb1b2 : b₁ ≠ b₂) (ha2b2 : a₂ ≠ b₂)
    (h_e1 : G.Adj a₁ b₁) (h_e2 : G.Adj a₂ b₂)
    (h2 : 2 ≤ (G.neighborFinset a₁ ∩ G.neighborFinset a₂ ∩ I₀).card)
    (h1 : 1 ≤ (G.neighborFinset b₁ ∩ G.neighborFinset b₂ ∩ I₀).card) :
    ¬ IsC6Free G := by
  intro hC6
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (by omega : 0 < (G.neighborFinset b₁ ∩ G.neighborFinset b₂ ∩ I₀).card)
  have hy_int := Finset.mem_inter.mp hy
  have hy_bb := Finset.mem_inter.mp hy_int.1
  have hb1y : G.Adj b₁ y := (G.mem_neighborFinset b₁ y).mp hy_bb.1
  have hyb2 : G.Adj y b₂ := ((G.mem_neighborFinset b₂ y).mp hy_bb.2).symm
  have hyI : y ∈ I₀ := hy_int.2
  let Sa := (G.neighborFinset a₁ ∩ G.neighborFinset a₂ ∩ I₀).erase y
  have hSa_pos : 0 < Sa.card := by
    dsimp [Sa]
    by_cases hmem : y ∈ G.neighborFinset a₁ ∩ G.neighborFinset a₂ ∩ I₀
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hSa_pos
  have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
  have hx_mem := (Finset.mem_erase.mp hx).2
  have hx_int := Finset.mem_inter.mp hx_mem
  have hx_aa := Finset.mem_inter.mp hx_int.1
  have ha2x : G.Adj a₂ x := (G.mem_neighborFinset a₂ x).mp hx_aa.2
  have hxa1 : G.Adj x a₁ := ((G.mem_neighborFinset a₁ x).mp hx_aa.1).symm
  have hxI : x ∈ I₀ := hx_int.2
  have hUI : ∀ z ∈ U, ∀ t ∈ I₀, z ≠ t := fun z hz t ht heq =>
    Finset.disjoint_left.mp hdisj hz (heq ▸ ht)
  exact LD8.false_of_six_cycle_ld8 hC6 a₁ b₁ y b₂ a₂ x
    ha1b1 (hUI a₁ ha₁ y hyI) ha1b2 ha1a2 (hUI a₁ ha₁ x hxI)
    (hUI b₁ hb₁ y hyI) hb1b2 hb1a2 (hUI b₁ hb₁ x hxI)
    (hUI b₂ hb₂ y hyI).symm (hUI a₂ ha₂ y hyI).symm hxy.symm
    ha2b2.symm (hUI b₂ hb₂ x hxI)
    (hUI a₂ ha₂ x hxI)
    h_e1 hb1y hyb2 h_e2.symm ha2x hxa1

/-- **Lemma D1(2) (`PROOF_1D_D7.md` §2.1):** Step 5 trigger for `2K₂` on disjoint `U, I₀`
    (`max (g a₁) (g a₂) + 3 ≤ Δ` and `max (g b₁) (g b₂) + 2 ≤ Δ`). -/
theorem twoK2_trigger {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀) {g : V → ℕ}
    (hN : ∀ x ∈ U, Δ ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card + g x)
    {a₁ b₁ a₂ b₂ : V} (ha₁ : a₁ ∈ U) (hb₁ : b₁ ∈ U) (ha₂ : a₂ ∈ U) (hb₂ : b₂ ∈ U)
    (ha1b1 : a₁ ≠ b₁) (ha1a2 : a₁ ≠ a₂) (ha1b2 : a₁ ≠ b₂)
    (hb1a2 : b₁ ≠ a₂) (hb1b2 : b₁ ≠ b₂) (ha2b2 : a₂ ≠ b₂)
    (h_e1 : G.Adj a₁ b₁) (h_e2 : G.Adj a₂ b₂)
    (hn_aa : ¬ G.Adj a₁ a₂) (hn_bb : ¬ G.Adj b₁ b₂)
    (hga : max (g a₁) (g a₂) + 3 ≤ Δ) (hgb : max (g b₁) (g b₂) + 2 ≤ Δ) :
    False := by
  have hsa := (step5_bipartite_C6_common_nbrs hS hC6 hdisj ha₁ ha₂ ha1a2 hn_aa).2
  have hsb := (step5_bipartite_C6_common_nbrs hS hC6 hdisj hb₁ hb₂ hb1b2 hn_bb).2
  have hNa1 := hN a₁ ha₁
  have hNa2 := hN a₂ ha₂
  have hNb1 := hN b₁ hb₁
  have hNb2 := hN b₂ hb₂
  have heq_aa : (G.neighborFinset a₁ ∩ I₀) ∩ (G.neighborFinset a₂ ∩ I₀) =
      G.neighborFinset a₁ ∩ G.neighborFinset a₂ ∩ I₀ := by
    ext z; simp only [Finset.mem_inter]; tauto
  have heq_bb : (G.neighborFinset b₁ ∩ I₀) ∩ (G.neighborFinset b₂ ∩ I₀) =
      G.neighborFinset b₁ ∩ G.neighborFinset b₂ ∩ I₀ := by
    ext z; simp only [Finset.mem_inter]; tauto
  change min ((edgeInducedGraph G S hS.1).neighborFinset a₁ ∩ I₀).card
      ((edgeInducedGraph G S hS.1).neighborFinset a₂ ∩ I₀).card ≤
      ((G.neighborFinset a₁ ∩ I₀) ∩ (G.neighborFinset a₂ ∩ I₀)).card + 1 at hsa
  change min ((edgeInducedGraph G S hS.1).neighborFinset b₁ ∩ I₀).card
      ((edgeInducedGraph G S hS.1).neighborFinset b₂ ∩ I₀).card ≤
      ((G.neighborFinset b₁ ∩ I₀) ∩ (G.neighborFinset b₂ ∩ I₀)).card + 1 at hsb
  rw [heq_aa] at hsa
  rw [heq_bb] at hsb
  have h2 : 2 ≤ (G.neighborFinset a₁ ∩ G.neighborFinset a₂ ∩ I₀).card := by omega
  have h1 : 1 ≤ (G.neighborFinset b₁ ∩ G.neighborFinset b₂ ∩ I₀).card := by omega
  exact twoK2_C6 hdisj ha₁ hb₁ ha₂ hb₂ ha1b1 ha1a2 ha1b2 hb1a2 hb1b2 ha2b2
    h_e1 h_e2 h2 h1 hC6

/-- **Rule M4 (`PROOF_1D_D7.md` §6.3):** Shared complement-triangle `C₆` builder on disjoint
    `U, I₀` (`|S_a^0 ∩ S_b^0| ≥ 3`, `|S_a^0 ∩ S_c^0| ≥ 2`, `|S_b^0 ∩ S_c^0| ≥ 2`). -/
theorem comp_tri_C6 {V : Type*} [Fintype V] {G : SimpleGraph V} {U I₀ : Finset V}
    (hdisj : Disjoint U I₀) {a b c : V}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab3 : 3 ≤ (G.neighborFinset a ∩ G.neighborFinset b ∩ I₀).card)
    (hac2 : 2 ≤ (G.neighborFinset a ∩ G.neighborFinset c ∩ I₀).card)
    (hbc2 : 2 ≤ (G.neighborFinset b ∩ G.neighborFinset c ∩ I₀).card) :
    ¬ IsC6Free G := by
  intro hC6
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by omega : 0 < (G.neighborFinset b ∩ G.neighborFinset c ∩ I₀).card)
  have hx_int := Finset.mem_inter.mp hx
  have hx_bc := Finset.mem_inter.mp hx_int.1
  have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hx_bc.1
  have hxc : G.Adj x c := ((G.mem_neighborFinset c x).mp hx_bc.2).symm
  have hxI : x ∈ I₀ := hx_int.2
  let Sac := (G.neighborFinset a ∩ G.neighborFinset c ∩ I₀).erase x
  have hSac_pos : 0 < Sac.card := by
    dsimp [Sac]
    by_cases hmem : x ∈ G.neighborFinset a ∩ G.neighborFinset c ∩ I₀
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hSac_pos
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hy_int := Finset.mem_inter.mp (Finset.mem_erase.mp hy).2
  have hy_ac := Finset.mem_inter.mp hy_int.1
  have hcy : G.Adj c y := (G.mem_neighborFinset c y).mp hy_ac.2
  have hya : G.Adj y a := ((G.mem_neighborFinset a y).mp hy_ac.1).symm
  have hyI : y ∈ I₀ := hy_int.2
  let Sab1 := (G.neighborFinset a ∩ G.neighborFinset b ∩ I₀).erase x
  have hSab1 : 2 ≤ Sab1.card := by
    dsimp [Sab1]
    by_cases hmem : x ∈ G.neighborFinset a ∩ G.neighborFinset b ∩ I₀
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  let Sab2 := Sab1.erase y
  have hSab2_pos : 0 < Sab2.card := by
    dsimp [Sab2]
    by_cases hmem : y ∈ Sab1
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hSab2_pos
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hz_int := Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hz_ab := Finset.mem_inter.mp hz_int.1
  have haz : G.Adj a z := (G.mem_neighborFinset a z).mp hz_ab.1
  have hzb : G.Adj z b := ((G.mem_neighborFinset b z).mp hz_ab.2).symm
  have hzI : z ∈ I₀ := hz_int.2
  have hUI : ∀ u ∈ U, ∀ t ∈ I₀, u ≠ t := fun u hu t ht heq =>
    Finset.disjoint_left.mp hdisj hu (heq ▸ ht)
  exact LD8.false_of_six_cycle_ld8 hC6 a z b x c y
    (hUI a ha z hzI) hab (hUI a ha x hxI) hac (hUI a ha y hyI)
    (hUI b hb z hzI).symm hzx (hUI c hc z hzI).symm hzy
    (hUI b hb x hxI) hbc (hUI b hb y hyI)
    (hUI c hc x hxI).symm hyx.symm (hUI c hc y hyI)
    haz hzb hbx hxc hcy hya

/-- Step 5 trigger for `comp_tri_C6` on disjoint `U, I₀` (`¬Adj` on `{a, b, c}`,
    `max (g a) (g b) + 4 ≤ Δ`, `max (g a) (g c) + 3 ≤ Δ`, `max (g b) (g c) + 3 ≤ Δ`). -/
theorem comp_tri_trigger {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀) {g : V → ℕ}
    (hN : ∀ x ∈ U, Δ ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card + g x)
    {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hn_ab : ¬ G.Adj a b) (hn_ac : ¬ G.Adj a c) (hn_bc : ¬ G.Adj b c)
    (hgab : max (g a) (g b) + 4 ≤ Δ)
    (hgac : max (g a) (g c) + 3 ≤ Δ)
    (hgbc : max (g b) (g c) + 3 ≤ Δ) :
    False := by
  have hsab := (step5_bipartite_C6_common_nbrs hS hC6 hdisj ha hb hab hn_ab).2
  have hsac := (step5_bipartite_C6_common_nbrs hS hC6 hdisj ha hc hac hn_ac).2
  have hsbc := (step5_bipartite_C6_common_nbrs hS hC6 hdisj hb hc hbc hn_bc).2
  have hNa := hN a ha; have hNb := hN b hb; have hNc := hN c hc
  have heq : ∀ x y : V, (G.neighborFinset x ∩ I₀) ∩ (G.neighborFinset y ∩ I₀) =
      G.neighborFinset x ∩ G.neighborFinset y ∩ I₀ := fun x y => by
    ext z; simp only [Finset.mem_inter]; tauto
  change min ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card
      ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card ≤
      ((G.neighborFinset a ∩ I₀) ∩ (G.neighborFinset b ∩ I₀)).card + 1 at hsab
  change min ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card
      ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card ≤
      ((G.neighborFinset a ∩ I₀) ∩ (G.neighborFinset c ∩ I₀)).card + 1 at hsac
  change min ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card
      ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card ≤
      ((G.neighborFinset b ∩ I₀) ∩ (G.neighborFinset c ∩ I₀)).card + 1 at hsbc
  rw [heq a b] at hsab; rw [heq a c] at hsac; rw [heq b c] at hsbc
  exact comp_tri_C6 hdisj ha hb hc hab hac hbc
    (by omega) (by omega) (by omega) hC6

end LD7
