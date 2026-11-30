/-
  `LD7/CaseU4_P3_Rules.lean`: Barrier 5 (`|U| = 4`, `Δ = 7`, `H[C₀] ≅ P₃`) context `U4P3Ctx`
  (`CRITIQUE_1D.md` `MAJOR-2` complete fields) and subtraction-free structural Rules M1–M3, P1–P6.
-/

import LD7.CaseU3_D7
import LD8.CaseU4_Cases_D8
import LD3.CaseU4

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

/-- Strong-clique disjointness helper (`H`-edges with disjoint nonadjacent `u` force `y` adj `c₁` or `c₂`). -/
lemma strongAdj_disjoint_pair_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsStrongCliqueSet G S) {u y c₁ c₂ : V}
    (huy : (edgeInducedGraph G S hS.1).Adj u y)
    (hc12 : (edgeInducedGraph G S hS.1).Adj c₁ c₂)
    (huc1 : u ≠ c₁) (huc2 : u ≠ c₂) (hyc1 : y ≠ c₁) (hyc2 : y ≠ c₂)
    (hnu1 : ¬G.Adj u c₁) (hnu2 : ¬G.Adj u c₂) :
    G.Adj y c₁ ∨ G.Adj y c₂ := by
  let H := edgeInducedGraph G S hS.1
  have huy_S : s(u, y) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸
    H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr huy)
  have hc12_S : s(c₁, c₂) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸
    H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hc12)
  obtain ⟨q₁, q₂, hq1, hq2, hq⟩ := hS.2 s(u, y) huy_S s(c₁, c₂) hc12_S
  have hq1' : q₁ = u ∨ q₁ = y := by simpa only [Sym2.mem_iff] using hq1
  have hq2' : q₂ = c₁ ∨ q₂ = c₂ := by simpa only [Sym2.mem_iff] using hq2
  rcases hq with heq | hadj
  · rcases hq1' with rfl | rfl <;> rcases hq2' with rfl | rfl
    · exact absurd heq huc1
    · exact absurd heq huc2
    · exact absurd heq hyc1
    · exact absurd heq hyc2
  · rcases hq1' with rfl | rfl <;> rcases hq2' with rfl | rfl
    · exact absurd hadj hnu1
    · exact absurd hadj hnu2
    · exact Or.inl hadj
    · exact Or.inr hadj

/-- Context for `|U| = 4`, `Δ = 7`, `H[C₀] ≅ P₃: p-q-r` (`CRITIQUE_1D.md` `MAJOR-2`). -/
structure U4P3Ctx {V : Type*} [Fintype V] (G : SimpleGraph V) where
  hdeg7 : ∀ v : V, G.degree v ≤ 7
  hC6 : IsC6Free G
  S : Finset (Sym2 V)
  hS : IsStrongCliqueSet G S
  U : Finset V
  C₀ : Finset V
  I₀ : Finset V
  p : V
  q : V
  r : V
  hU_card : U.card = 4
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r
  hC_eq : C₀ = {p, q, r}
  hpqH : (edgeInducedGraph G S hS.1).Adj p q
  hqrH : (edgeInducedGraph G S hS.1).Adj q r
  hdisj_UC : Disjoint U C₀
  hI₀ : I₀ = (Finset.univ \ U) \ C₀
  ex : V → ℕ
  rxC₀ : V → ℕ
  hrx_le : ∀ x ∈ U, rxC₀ x ≤ (G.neighborFinset x ∩ C₀).card ∧
    rxC₀ x + ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x
  hcx_le : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 3
  h_acct : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
    (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x = 7 + rxC₀ x
  h_ex_sum : (G.induce (U : Set V)).edgeFinset.card +
    ((G.induce (U : Set V)).edgeFinset.card - ((edgeInducedGraph G S hS.1).induce (U : Set V)).edgeFinset.card) +
    ∑ x ∈ U, ex x ≤ 4

namespace U4P3Ctx

lemma disj_UI {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G) :
    Disjoint ctx.U ctx.I₀ := by
  rw [ctx.hI₀, Finset.disjoint_left]
  intro u hu hI
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hI).1).2 hu

lemma disj_CI {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G) :
    Disjoint ctx.C₀ ctx.I₀ := by
  rw [ctx.hI₀, Finset.disjoint_left]
  intro c hc hI
  exact (Finset.mem_sdiff.mp hI).2 hc

lemma p_mem {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G) : ctx.p ∈ ctx.C₀ := by
  rw [ctx.hC_eq]; simp

lemma q_mem {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G) : ctx.q ∈ ctx.C₀ := by
  rw [ctx.hC_eq]; simp

lemma r_mem {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G) : ctx.r ∈ ctx.C₀ := by
  rw [ctx.hC_eq]; simp

lemma deg_H_I0_le7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G) (u : V) :
    ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u ∩ ctx.I₀).card ≤ 7 := by
  have hle1 : ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u ∩ ctx.I₀).card ≤
      (edgeInducedGraph G ctx.S ctx.hS.1).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  exact hle1.trans ((edgeInducedGraph_degree_le G ctx.S ctx.hS.1 u).trans (ctx.hdeg7 u))

end U4P3Ctx

/-- **Rule M1 (`P₃ + u` trigger at `Δ = 7`):** `a-w-b` `P₃` in `G[U]`, `u` nonadj to `a, b`,
    `3 ≤ |H_u ∩ I₀|`, `3 ≤ |Hₐ ∩ I₀|`, `2 ≤ |H_b ∩ I₀|` gives `False`. -/
theorem u4_p3_rule_M1 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {u a w b : V} (hu : u ∈ ctx.U) (ha : a ∈ ctx.U) (hw : w ∈ ctx.U) (hb : b ∈ ctx.U)
    (hua : u ≠ a) (huw : u ≠ w) (hub : u ≠ b) (haw : a ≠ w) (hab : a ≠ b) (hwb : w ≠ b)
    (h_aw : G.Adj a w) (h_wb : G.Adj w b) (hn_ua : ¬G.Adj u a) (hn_ub : ¬G.Adj u b)
    (hHu3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u ∩ ctx.I₀).card)
    (hHa3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card)
    (hHb2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card) : False := by
  let g : V → ℕ := fun x => 7 - ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card
  have hN : ∀ x ∈ ctx.U, 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card + g x :=
    fun x _ => by dsimp only [g]; omega
  have hga : max (g u) (g a) + 3 ≤ 7 := by dsimp only [g]; omega
  have hgb : max (g u) (g b) + 2 ≤ 7 := by dsimp only [g]; omega
  exact p3_plus_u_trigger ctx.hC6 ctx.hS ctx.disj_UI hN hu ha hw hb hua huw hub haw hab hwb
    h_aw h_wb hn_ua hn_ub hga hgb

/-- **Rule M2 (`P₄` at `Δ = 7`):** `4 ≤ |H_{v₁}|, 3 ≤ |H_{v₂}|, 3 ≤ |H_{v₃}|, 4 ≤ |H_{v₄}|` gives `False`. -/
theorem u4_p3_rule_M2 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {v₁ v₂ v₃ v₄ : V} (hv1 : v₁ ∈ ctx.U) (hv2 : v₂ ∈ ctx.U) (hv3 : v₃ ∈ ctx.U) (hv4 : v₄ ∈ ctx.U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e12 : G.Adj v₁ v₂) (e34 : G.Adj v₃ v₄) (hn13 : ¬G.Adj v₁ v₃) (hn24 : ¬G.Adj v₂ v₄)
    (hH1 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v₁ ∩ ctx.I₀).card)
    (hH2 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v₂ ∩ ctx.I₀).card)
    (hH3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v₃ ∩ ctx.I₀).card)
    (hH4 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v₄ ∩ ctx.I₀).card) : False :=
  u4_p4_contra ctx.hC6 ctx.hS ctx.disj_UI hv1 hv2 hv3 hv4 h12 h13 h14 h23 h24 h34
    e12 e34 hn13 hn24 hH1 hH2 hH3 hH4

/-- **Rule M3 (`2K₂` at `Δ = 7`):** `2 ≤ |H_{v₁}|, |H_{v₄}|` and `3 ≤ |H_{v₂}|, |H_{v₃}|` gives `False`. -/
theorem u4_p3_rule_M3 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {v₁ v₂ v₃ v₄ : V} (hv1 : v₁ ∈ ctx.U) (hv2 : v₂ ∈ ctx.U) (hv3 : v₃ ∈ ctx.U) (hv4 : v₄ ∈ ctx.U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e12 : G.Adj v₁ v₂) (e34 : G.Adj v₃ v₄) (hn14 : ¬G.Adj v₁ v₄) (hn23 : ¬G.Adj v₂ v₃)
    (hH1 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v₁ ∩ ctx.I₀).card)
    (hH2 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v₂ ∩ ctx.I₀).card)
    (hH3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v₃ ∩ ctx.I₀).card)
    (hH4 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v₄ ∩ ctx.I₀).card) : False := by
  have huI : ∀ u ∈ ctx.U, u ∉ ctx.I₀ := fun u hu h => Finset.disjoint_left.mp ctx.disj_UI hu h
  have hx_ex : 1 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₄ ∩ ctx.I₀).card := by
    rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS h14 hn14 (huI v₁ hv1) (huI v₄ hv4) with h | h <;> omega
  have hy_ex : 2 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ ctx.I₀).card := by
    rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS h23 hn23 (huI v₂ hv2) (huI v₃ hv3) with h | h <;> omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hx_ex
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hy_ex x
  have hx' := Finset.mem_inter.mp hx; have hx14 := Finset.mem_inter.mp hx'.1
  have hy' := Finset.mem_inter.mp hy; have hy23 := Finset.mem_inter.mp hy'.1
  have hUI : ∀ u ∈ ctx.U, ∀ w ∈ ctx.I₀, u ≠ w := fun u hu w hw heq => Finset.disjoint_left.mp ctx.disj_UI hu (heq ▸ hw)
  exact false_of_six_cycle_ld8 ctx.hC6 v₁ v₂ y v₃ v₄ x
    h12 (hUI v₁ hv1 y hy'.2) h13 h14 (hUI v₁ hv1 x hx'.2)
    (hUI v₂ hv2 y hy'.2) h23 h24 (hUI v₂ hv2 x hx'.2)
    (hUI v₃ hv3 y hy'.2).symm (hUI v₄ hv4 y hy'.2).symm hyx
    h34 (hUI v₃ hv3 x hx'.2) (hUI v₄ hv4 x hx'.2)
    e12 ((G.mem_neighborFinset v₂ y).mp hy23.1) ((G.mem_neighborFinset v₃ y).mp hy23.2).symm
    e34 ((G.mem_neighborFinset v₄ x).mp hx14.2) ((G.mem_neighborFinset v₁ x).mp hx14.1).symm

/-- **Rule P1 (`cx = 3` neighbor rigidity):** nonadjacent `v` to `cx = 3` vertex `u` has `cx v = 1` and `G.Adj v q`. -/
theorem u4_p3_rule_P1 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {u v : V} (huU : u ∈ ctx.U) (hvU : v ∈ ctx.U) (huv : u ≠ v) (hnuv : ¬G.Adj u v)
    (hu_cx3 : (G.neighborFinset u ∩ ctx.C₀).card = 3)
    (hHu2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u ∩ ctx.I₀).card)
    (hHv2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v ∩ ctx.I₀).card) :
    (G.neighborFinset v ∩ ctx.C₀).card = 1 ∧ G.Adj v ctx.q :=
  u4_c0_p3_cx3_nbr ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI
    ctx.hpq ctx.hpr ctx.hqr ctx.hC_eq ctx.hpqH ctx.hqrH huU hvU huv hnuv hu_cx3 hHu2 hHv2

/-- **Rule P2 (shared `C₀`-neighbor `C₆`):** two `U`-vertices sharing `c₀ ∈ C₀` cannot share `1` and `2`
    `I₀`-neighbors with a third `U`-vertex. -/
theorem u4_p3_rule_P2 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {v₁ v₂ v₄ : V} (hv1 : v₁ ∈ ctx.U) (hv2 : v₂ ∈ ctx.U) (hv4 : v₄ ∈ ctx.U)
    (h12 : v₁ ≠ v₂) (h14 : v₁ ≠ v₄) (h24 : v₂ ≠ v₄) {c₀ : V} (hc0 : c₀ ∈ ctx.C₀)
    (hc1 : G.Adj v₁ c₀) (hc2 : G.Adj v₂ c₀)
    (h14_pos : 1 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₄ ∩ ctx.I₀).card)
    (h24_pos : 2 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v₄ ∩ ctx.I₀).card) : False :=
  u4_c0_shared_pair_c6 ctx.hC6 ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hv1 hv2 hv4 h12 h14 h24
    hc0 hc1 hc2 h14_pos h24_pos

/-- **Rule P3 (`CRITIQUE_1D.md` `MAJOR-2` subtraction-free):** if `cx u = 0`,
    then `2 + c_q + |N_u^0| ≤ 8`. -/
theorem u4_p3_rule_P3 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {u : V} (huU : u ∈ ctx.U) (hcu0 : (G.neighborFinset u ∩ ctx.C₀).card = 0) :
    2 + (G.neighborFinset ctx.q ∩ ctx.U).card +
      ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u ∩ ctx.I₀).card ≤ 8 := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have hHG := edgeInducedGraph_le G ctx.S ctx.hS.1
  have hnu : ∀ c ∈ ctx.C₀, ¬G.Adj u c := fun c hc hadj =>
    Finset.notMem_empty c ((Finset.card_eq_zero.mp hcu0) ▸
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u c).mpr hadj, hc⟩)
  have hmiss_q : ((H.neighborFinset u ∩ ctx.I₀) \ (G.neighborFinset ctx.q ∩ ctx.I₀)).card ≤ 1 := by
    by_contra hgt
    obtain ⟨y₁, hy1, y₂, hy2, hy12⟩ := Finset.one_lt_card.mp
      (by omega : 1 < ((H.neighborFinset u ∩ ctx.I₀) \ (G.neighborFinset ctx.q ∩ ctx.I₀)).card)
    have hpr_both : ∀ {y : V}, y ∈ (H.neighborFinset u ∩ ctx.I₀) \ (G.neighborFinset ctx.q ∩ ctx.I₀) →
        y ∈ ctx.I₀ ∧ G.Adj y ctx.p ∧ G.Adj y ctx.r := fun {y} hy => by
      have hy_sd := Finset.mem_sdiff.mp hy
      have hy_int := Finset.mem_inter.mp hy_sd.1
      have huy_H : H.Adj u y := (H.mem_neighborFinset u y).mp hy_int.1
      have hnyq : ¬G.Adj y ctx.q := fun h =>
        hy_sd.2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset ctx.q y).mpr h.symm, hy_int.2⟩)
      have hyC : ∀ c ∈ ctx.C₀, y ≠ c := fun c hc heq =>
        Finset.disjoint_right.mp ctx.disj_CI hy_int.2 (heq ▸ hc)
      have huC : ∀ c ∈ ctx.C₀, u ≠ c := fun c hc heq =>
        Finset.disjoint_left.mp ctx.hdisj_UC huU (heq ▸ hc)
      have hpq_disj := strongAdj_disjoint_pair_d7 ctx.hS huy_H ctx.hpqH
        (huC ctx.p ctx.p_mem) (huC ctx.q ctx.q_mem) (hyC ctx.p ctx.p_mem) (hyC ctx.q ctx.q_mem)
        (hnu ctx.p ctx.p_mem) (hnu ctx.q ctx.q_mem)
      have hqr_disj := strongAdj_disjoint_pair_d7 ctx.hS huy_H ctx.hqrH
        (huC ctx.q ctx.q_mem) (huC ctx.r ctx.r_mem) (hyC ctx.q ctx.q_mem) (hyC ctx.r ctx.r_mem)
        (hnu ctx.q ctx.q_mem) (hnu ctx.r ctx.r_mem)
      exact ⟨hy_int.2, hpq_disj.resolve_right hnyq, hqr_disj.resolve_left hnyq⟩
    have hp1 := hpr_both hy1; have hp2 := hpr_both hy2
    have hUC : ∀ c ∈ ctx.C₀, u ≠ c := fun c hc heq => Finset.disjoint_left.mp ctx.hdisj_UC huU (heq ▸ hc)
    have hUI : ∀ y ∈ ctx.I₀, u ≠ y := fun y hy heq => Finset.disjoint_left.mp ctx.disj_UI huU (heq ▸ hy)
    have hCI : ∀ c ∈ ctx.C₀, ∀ y ∈ ctx.I₀, c ≠ y := fun c hc y hy heq =>
      Finset.disjoint_left.mp ctx.disj_CI hc (heq ▸ hy)
    exact false_of_six_cycle_ld8 ctx.hC6 u y₁ ctx.p ctx.q ctx.r y₂
      (hUI y₁ hp1.1) (hUC ctx.p ctx.p_mem) (hUC ctx.q ctx.q_mem) (hUC ctx.r ctx.r_mem) (hUI y₂ hp2.1)
      (hCI ctx.p ctx.p_mem y₁ hp1.1).symm (hCI ctx.q ctx.q_mem y₁ hp1.1).symm
      (hCI ctx.r ctx.r_mem y₁ hp1.1).symm hy12
      ctx.hpq ctx.hpr (hCI ctx.p ctx.p_mem y₂ hp2.1)
      ctx.hqr (hCI ctx.q ctx.q_mem y₂ hp2.1) (hCI ctx.r ctx.r_mem y₂ hp2.1)
      (hHG ((H.mem_neighborFinset u y₁).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy1).1).1))
      hp1.2.1 (hHG ctx.hpqH) (hHG ctx.hqrH) hp2.2.2.symm
      (hHG ((H.mem_neighborFinset u y₂).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy2).1).1)).symm
  have hs := Finset.card_sdiff_add_card_inter (H.neighborFinset u ∩ ctx.I₀) (G.neighborFinset ctx.q ∩ ctx.I₀)
  have hle_qI : ((H.neighborFinset u ∩ ctx.I₀) ∩ (G.neighborFinset ctx.q ∩ ctx.I₀)).card ≤
      (G.neighborFinset ctx.q ∩ ctx.I₀).card := Finset.card_le_card Finset.inter_subset_right
  have hsub_q : ({ctx.p, ctx.r} : Finset V) ∪ (G.neighborFinset ctx.q ∩ ctx.U) ∪ (G.neighborFinset ctx.q ∩ ctx.I₀) ⊆
      G.neighborFinset ctx.q := fun w hw => by
    rcases Finset.mem_union.mp hw with hw1 | hwI
    · rcases Finset.mem_union.mp hw1 with hwC | hwU
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
        rcases hwC with rfl | rfl
        · exact (G.mem_neighborFinset ctx.q ctx.p).mpr (hHG ctx.hpqH).symm
        · exact (G.mem_neighborFinset ctx.q ctx.r).mpr (hHG ctx.hqrH)
      · exact (Finset.mem_inter.mp hwU).1
    · exact (Finset.mem_inter.mp hwI).1
  have hd_CU : Disjoint ({ctx.p, ctx.r} : Finset V) (G.neighborFinset ctx.q ∩ ctx.U) :=
    Finset.disjoint_left.mpr fun w hwC hwU => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
      have hwC' : w ∈ ctx.C₀ := by rcases hwC with rfl | rfl <;> [exact ctx.p_mem; exact ctx.r_mem]
      exact Finset.disjoint_right.mp ctx.hdisj_UC hwC' (Finset.mem_inter.mp hwU).2
  have hd_CU_I : Disjoint (({ctx.p, ctx.r} : Finset V) ∪ (G.neighborFinset ctx.q ∩ ctx.U))
      (G.neighborFinset ctx.q ∩ ctx.I₀) :=
    Finset.disjoint_left.mpr fun w hw1 hwI => by
      have hwI' := (Finset.mem_inter.mp hwI).2
      rcases Finset.mem_union.mp hw1 with hwC | hwU
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
        rcases hwC with rfl | rfl <;> exact Finset.disjoint_left.mp ctx.disj_CI (by first | exact ctx.p_mem | exact ctx.r_mem) hwI'
      · exact Finset.disjoint_left.mp ctx.disj_UI (Finset.mem_inter.mp hwU).2 hwI'
  have hcard_q := Finset.card_le_card hsub_q
  rw [Finset.card_union_of_disjoint hd_CU_I, Finset.card_union_of_disjoint hd_CU,
    Finset.card_pair ctx.hpr, G.card_neighborFinset_eq_degree] at hcard_q
  have hq7 := ctx.hdeg7 ctx.q
  dsimp only [H] at hmiss_q hs hle_qI
  omega

/-- **Rule P5 (`u4_c0_p3_d7_v0`):** if `2 ≤ cx u`, `cx v = 0`, `6 ≤ |H_v ∩ I₀|`, `2 ≤ |G_u ∩ G_v ∩ I₀|`, `False`. -/
theorem u4_p3_rule_P5 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {u v : V} (huU : u ∈ ctx.U) (hvU : v ∈ ctx.U) (huv : u ≠ v)
    (hu_cx2 : 2 ≤ (G.neighborFinset u ∩ ctx.C₀).card)
    (hv_cx0 : (G.neighborFinset v ∩ ctx.C₀).card = 0)
    (hHv6 : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v ∩ ctx.I₀).card)
    (hz2 : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset v ∩ ctx.I₀).card) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have hHG := edgeInducedGraph_le G ctx.S ctx.hS.1
  have hu_pr : ∃ a, (a = ctx.p ∨ a = ctx.r) ∧ G.Adj u a := by
    by_contra hnone; push Not at hnone
    have hsub : G.neighborFinset u ∩ ctx.C₀ ⊆ {ctx.q} := fun w hw => by
      have hw' := Finset.mem_inter.mp hw
      have hwC : w = ctx.p ∨ w = ctx.q ∨ w = ctx.r := by simpa [ctx.hC_eq] using hw'.2
      rcases hwC with hwp | hwq | hwr
      · exact absurd ((G.mem_neighborFinset u w).mp hw'.1) (hnone w (Or.inl hwp))
      · rw [hwq]; exact Finset.mem_singleton_self ctx.q
      · exact absurd ((G.mem_neighborFinset u w).mp hw'.1) (hnone w (Or.inr hwr))
    have := Finset.card_le_card hsub; simp at this; omega
  obtain ⟨a, ha_pr, hua⟩ := hu_pr
  have haC : a ∈ ctx.C₀ := by rcases ha_pr with rfl | rfl <;> [exact ctx.p_mem; exact ctx.r_mem]
  have haq_H : H.Adj a ctx.q := by rcases ha_pr with rfl | rfl <;> [exact ctx.hpqH; exact ctx.hqrH.symm]
  have haq_ne : a ≠ ctx.q := by rcases ha_pr with rfl | rfl <;> [exact ctx.hpq; exact ctx.hqr.symm]
  have ha_deg_I : (G.neighborFinset a ∩ ctx.I₀).card ≤ 5 := by
    have hdisj_aq : Disjoint (G.neighborFinset a ∩ ctx.I₀) ({u, ctx.q} : Finset V) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwI := (Finset.mem_inter.mp hw1).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with hwu | hwq
      · exact Finset.disjoint_left.mp ctx.disj_UI huU (hwu ▸ hwI)
      · exact Finset.disjoint_left.mp ctx.disj_CI ctx.q_mem (hwq ▸ hwI)
    have hsub : G.neighborFinset a ∩ ctx.I₀ ∪ ({u, ctx.q} : Finset V) ⊆ G.neighborFinset a := fun w hw => by
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact (Finset.mem_inter.mp hw1).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with hwu | hwq
        · rw [hwu]; exact (G.mem_neighborFinset a u).mpr hua.symm
        · rw [hwq]; exact (G.mem_neighborFinset a ctx.q).mpr (hHG haq_H)
    have hcard_u := Finset.card_le_card hsub
    have huq : u ≠ ctx.q := fun h => Finset.disjoint_left.mp ctx.hdisj_UC huU (h ▸ ctx.q_mem)
    rw [Finset.card_union_of_disjoint hdisj_aq, Finset.card_pair huq,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard_u
    have := ctx.hdeg7 a; omega
  have hdiff1 : 1 ≤ ((H.neighborFinset v ∩ ctx.I₀) \ (G.neighborFinset a ∩ ctx.I₀)).card := by
    have hs := Finset.card_sdiff_add_card_inter (H.neighborFinset v ∩ ctx.I₀) (G.neighborFinset a ∩ ctx.I₀)
    have hle : ((H.neighborFinset v ∩ ctx.I₀) ∩ (G.neighborFinset a ∩ ctx.I₀)).card ≤
        (G.neighborFinset a ∩ ctx.I₀).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [H] at hs hle ⊢; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff1
  obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne hz2 y
  have hyz : y ≠ z := hzy.symm
  have hz' := Finset.mem_inter.mp hz; have hzuv := Finset.mem_inter.mp hz'.1
  have hy_sd := Finset.mem_sdiff.mp hy; have hy' := Finset.mem_inter.mp hy_sd.1
  have hnya : ¬G.Adj y a := fun h => hy_sd.2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr h.symm, hy'.2⟩)
  have hnv0 : ∀ c ∈ ctx.C₀, ¬G.Adj v c := fun c hc hvc =>
    Finset.notMem_empty c ((Finset.card_eq_zero.mp hv_cx0) ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v c).mpr hvc, hc⟩)
  have hyC : ∀ c ∈ ctx.C₀, y ≠ c := fun c hc h => Finset.disjoint_right.mp ctx.disj_CI hy'.2 (h ▸ hc)
  have hvC : ∀ c ∈ ctx.C₀, v ≠ c := fun c hc h => Finset.disjoint_left.mp ctx.hdisj_UC hvU (h ▸ hc)
  have hyq : G.Adj y ctx.q :=
    (strongAdj_disjoint_pair_d7 ctx.hS ((H.mem_neighborFinset v y).mp hy'.1) haq_H
      (hvC a haC) (hvC ctx.q ctx.q_mem) (hyC a haC) (hyC ctx.q ctx.q_mem)
      (hnv0 a haC) (hnv0 ctx.q ctx.q_mem)).resolve_left hnya
  have hUC : ∀ w ∈ ctx.U, ∀ c ∈ ctx.C₀, w ≠ c := fun w hw c hc heq => Finset.disjoint_left.mp ctx.hdisj_UC hw (heq ▸ hc)
  have hUI : ∀ w ∈ ctx.U, ∀ x ∈ ctx.I₀, w ≠ x := fun w hw x hx heq => Finset.disjoint_left.mp ctx.disj_UI hw (heq ▸ hx)
  have hCI : ∀ c ∈ ctx.C₀, ∀ x ∈ ctx.I₀, c ≠ x := fun c hc x hx heq => Finset.disjoint_left.mp ctx.disj_CI hc (heq ▸ hx)
  exact false_of_six_cycle_ld8 ctx.hC6 u a ctx.q y v z (hUC u huU a haC) (hUC u huU ctx.q ctx.q_mem)
    (hUI u huU y hy'.2) huv (hUI u huU z hz'.2) haq_ne (hCI a haC y hy'.2) (hUC v hvU a haC).symm
    (hCI a haC z hz'.2) (hCI ctx.q ctx.q_mem y hy'.2) (hUC v hvU ctx.q ctx.q_mem).symm
    (hCI ctx.q ctx.q_mem z hz'.2) (hUI v hvU y hy'.2).symm hyz (hUI v hvU z hz'.2)
    hua (hHG haq_H) hyq.symm (hHG ((H.mem_neighborFinset v y).mp hy'.1)).symm
    ((G.mem_neighborFinset v z).mp hzuv.2) ((G.mem_neighborFinset u z).mp hzuv.1).symm

/-- **Rule P6 (`c0_edge_cx0_deg_contra`):** works for any `H`-edge `c₁-c₂` in `C₀` (`|C₀| ≤ 3`). -/
theorem u4_c0_edge_cx0_deg_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {c₁ c₂ : V} (hc1C : c₁ ∈ C₀) (hc2C : c₂ ∈ C₀) (hc12 : c₁ ≠ c₂)
    (hc12H : (edgeInducedGraph G S hS.1).Adj c₁ c₂)
    {b d : V} (hbU : b ∈ U) (hdU : d ∈ U) (hbd : b ≠ d)
    (hb_cx0 : (G.neighborFinset b ∩ C₀).card = 0)
    (hb6 : 6 ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card)
    (hdc1 : G.Adj d c₁)
    (hbd2 : 2 ≤ (G.neighborFinset b ∩ G.neighborFinset d ∩ I₀).card) : False := by
  let H := edgeInducedGraph G S hS.1
  have hHG := edgeInducedGraph_le G S hS.1
  have hnb : ∀ c ∈ C₀, ¬G.Adj b c := fun c hc hadj =>
    Finset.notMem_empty c ((Finset.card_eq_zero.mp hb_cx0) ▸
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b c).mpr hadj, hc⟩)
  have hbC : ∀ c ∈ C₀, b ≠ c := fun c hc heq => Finset.disjoint_left.mp hU_C hbU (heq ▸ hc)
  have hdC : ∀ c ∈ C₀, d ≠ c := fun c hc heq => Finset.disjoint_left.mp hU_C hdU (heq ▸ hc)
  have hUI : ∀ w ∈ U, ∀ x ∈ I₀, w ≠ x := fun w hw x hx heq => Finset.disjoint_left.mp hU_I hw (heq ▸ hx)
  have hCI : ∀ c ∈ C₀, ∀ x ∈ I₀, c ≠ x := fun c hc x hx heq => Finset.disjoint_left.mp hC_I hc (heq ▸ hx)
  have hy_c1 : ∀ y ∈ H.neighborFinset b ∩ I₀, G.Adj y c₁ := fun y hy => by
    have hy' := Finset.mem_inter.mp hy
    have hdisj := strongAdj_disjoint_pair_d7 hS ((H.mem_neighborFinset b y).mp hy'.1) hc12H
      (hbC c₁ hc1C) (hbC c₂ hc2C) (hCI c₁ hc1C y hy'.2).symm (hCI c₂ hc2C y hy'.2).symm
      (hnb c₁ hc1C) (hnb c₂ hc2C)
    rcases hdisj with hyc1 | hyc2
    · exact hyc1
    · obtain ⟨x, hx, hxy⟩ := Finset.exists_mem_ne hbd2 y
      have hx' := Finset.mem_inter.mp hx; have hxbd := Finset.mem_inter.mp hx'.1
      exact absurd (false_of_six_cycle_ld8 hC6 b y c₂ c₁ d x
        (hUI b hbU y hy'.2) (hbC c₂ hc2C) (hbC c₁ hc1C) hbd (hUI b hbU x hx'.2)
        (hCI c₂ hc2C y hy'.2).symm (hCI c₁ hc1C y hy'.2).symm (hUI d hdU y hy'.2).symm hxy.symm
        hc12.symm (hdC c₂ hc2C).symm (hCI c₂ hc2C x hx'.2) (hdC c₁ hc1C).symm
        (hCI c₁ hc1C x hx'.2) (hUI d hdU x hx'.2)
        (hHG ((H.mem_neighborFinset b y).mp hy'.1)) hyc2 (hHG hc12H).symm hdc1.symm
        ((G.mem_neighborFinset d x).mp hxbd.2) ((G.mem_neighborFinset b x).mp hxbd.1).symm) id
  have hsub : insert c₂ (insert d ((H.neighborFinset b ∩ I₀).image id)) ⊆ G.neighborFinset c₁ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwc2 | hw1
    · rw [hwc2]; exact (G.mem_neighborFinset c₁ c₂).mpr (hHG hc12H)
    · rcases Finset.mem_insert.mp hw1 with hwd | hwI
      · rw [hwd]; exact (G.mem_neighborFinset c₁ d).mpr hdc1.symm
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hwI
        exact (G.mem_neighborFinset c₁ y).mpr (hy_c1 y hy).symm
  have hc2_n : c₂ ∉ insert d ((H.neighborFinset b ∩ I₀).image id) := fun h => by
    rcases Finset.mem_insert.mp h with hdc2 | hI
    · exact (hdC c₂ hc2C).symm hdc2
    · obtain ⟨y, hy, hyc2⟩ := Finset.mem_image.mp hI
      exact (hCI c₂ hc2C y (Finset.mem_inter.mp hy).2) hyc2.symm
  have hd_n : d ∉ (H.neighborFinset b ∩ I₀).image id := fun h => by
    obtain ⟨y, hy, hyd⟩ := Finset.mem_image.mp h
    exact (hUI d hdU y (Finset.mem_inter.mp hy).2) hyd.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hc2_n, Finset.card_insert_of_notMem hd_n,
    Finset.card_image_of_injective _ Function.injective_id, G.card_neighborFinset_eq_degree] at hcard
  have hc1_7 := hdeg7 c₁
  dsimp only [H] at hb6 hcard
  omega
