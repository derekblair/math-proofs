module

public import KGLow.K4_P7Free
public import KGLow.Staircase_Refute
public import KGen.Step5Bipartite

/-!
  #14 `KGLow.K4_KST_N15`: Exact `k = 4` `K_{4,4}`-free Kővári–Sós–Turán double counting
  (**Lemma 9.1**), superadditive function `h_K4`, **Corollary 9.3**, `Wall 1` (`largeT_k4_bound_slack`),
  and **UNCONDITIONAL M1 Corollary** `c8free_strongClique_le_d14` (`Δ ≥ 14`, **ZERO** Woodall,
  **ZERO** `open scoped Classical` in public headers, `PROOF_R1.md` §9, **E2**).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- **Lemma 9.1 / Cor. 9.3 (`k = 4` Exterior Bound Function):** sharp small-order upper
bound on `|E(K)|` for a `C_8`-free component `K` with `⌊|V(K)| / 2⌋ = t ≤ 7`. -/
def h_K4 (t : ℕ) : ℕ :=
  match t with
  | 0 => 0
  | 1 => 3
  | 2 => 10
  | 3 => 21
  | 4 => 32
  | 5 => 45
  | 6 => 61
  | _ => 75

/-- Superadditivity of `h_K4` on `a + b ≤ 7`. -/
theorem h_K4_superadd {a b : ℕ} (hab : a + b ≤ 7) :
    h_K4 a + h_K4 b ≤ h_K4 (a + b) := by
  have hfin : ∀ x : Fin 8, ∀ y : Fin 8, x.1 + y.1 ≤ 7 →
      h_K4 x.1 + h_K4 y.1 ≤ h_K4 (x.1 + y.1) := by decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ hab

private lemma choose_four_tangent {d₀ c₁ c₀ : ℕ}
    (hbase : ∀ d ≤ d₀, c₁ * d ≤ d.choose 4 + c₀) (hslope : c₁ ≤ d₀.choose 3) :
    ∀ d : ℕ, c₁ * d ≤ d.choose 4 + c₀ := fun d => by
  by_cases hd : d ≤ d₀
  · exact hbase d hd
  · induction d with
    | zero => omega
    | succ d ih =>
      by_cases hdd : d ≤ d₀
      · have hd_eq : d = d₀ := by omega
        have hb := hd_eq ▸ hbase d₀ le_rfl
        have hch : d.choose 3 + d.choose 4 = (d + 1).choose 4 := by
          rw [Nat.choose_succ_succ d 3]
        have hs' : c₁ ≤ d.choose 3 := hd_eq ▸ hslope
        rw [Nat.mul_succ]; omega
      · have ih' := ih hdd
        have hch_mono := Nat.choose_le_choose 3 (by omega : d₀ ≤ d)
        have hch : d.choose 3 + d.choose 4 = (d + 1).choose 4 := by
          rw [Nat.choose_succ_succ d 3]
        rw [Nat.mul_succ]; omega

private lemma common_nbrs_le_three_of_c8free {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (hC8 : KGen.IsC2kFree K 4)
    {S : Finset W} (hS : S.card = 4) :
    (Finset.univ.filter fun v : W => S ⊆ K.neighborFinset v).card ≤ 3 := by
  let N := Finset.univ.filter fun v : W => S ⊆ K.neighborFinset v
  by_contra hlt
  have hdisj : Disjoint S N := Finset.disjoint_left.mpr fun x hxS hxN => by
    have hsub := (Finset.mem_filter.mp hxN).2 hxS
    exact K.notMem_neighborFinset_self x hsub
  have hadj : ∀ a ∈ S, ∀ b ∈ N, K.Adj a b := fun a haS b hbN =>
    ((K.mem_neighborFinset b a).mp ((Finset.mem_filter.mp hbN).2 haS)).symm
  have hltN : 4 ≤ N.card := by dsimp only [N]; omega
  exact hC8 (KGen.complete_bipartite_isCycle_two_mul (by decide : 3 ≤ 4)
    hdisj (by omega) hltN hadj)

private lemma c8free_edges_le_of_tangent {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (hC8 : KGen.IsC2kFree K 4)
    {n₀ c₁ c₀ B : ℕ} (hn : Fintype.card W ≤ n₀)
    (htan : ∀ d : ℕ, c₁ * d ≤ d.choose 4 + c₀)
    (hB : 3 * n₀.choose 4 + c₀ * n₀ < 2 * c₁ * (B + 1)) :
    K.edgeFinset.card ≤ B := by
  have hsum_deg : ∑ v : W, c₁ * K.degree v ≤ ∑ v : W, ((K.degree v).choose 4 + c₀) :=
    Finset.sum_le_sum fun v _ => htan (K.degree v)
  have hLHS : ∑ v : W, c₁ * K.degree v = c₁ * (2 * K.edgeFinset.card) := by
    rw [← Finset.mul_sum, K.sum_degrees_eq_twice_card_edges]
  have hchoose_pow : ∑ v : W, (K.degree v).choose 4 =
      ∑ v : W, ((K.neighborFinset v).powersetCard 4).card := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_powersetCard, K.card_neighborFinset_eq_degree]
  have hfilter_eq : ∀ v : W,
      ((K.neighborFinset v).powersetCard 4).card =
        ∑ S ∈ Finset.univ.powersetCard 4, if S ⊆ K.neighborFinset v then 1 else 0 := fun v => by
    have hfil : (Finset.univ.powersetCard 4).filter (fun S => S ⊆ K.neighborFinset v) =
        (K.neighborFinset v).powersetCard 4 := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨h4, hsub⟩ => ⟨hsub, h4⟩, fun ⟨hsub, h4⟩ => ⟨h4, hsub⟩⟩
    rw [← hfil, Finset.card_filter]
  have hdc : ∑ v : W, (K.degree v).choose 4 =
      ∑ S ∈ Finset.univ.powersetCard 4,
        (Finset.univ.filter fun v : W => S ⊆ K.neighborFinset v).card := by
    rw [hchoose_pow]
    calc ∑ v : W, ((K.neighborFinset v).powersetCard 4).card
        = ∑ v : W, ∑ S ∈ Finset.univ.powersetCard 4, if S ⊆ K.neighborFinset v then 1 else 0 :=
          Finset.sum_congr rfl fun v _ => hfilter_eq v
      _ = ∑ S ∈ Finset.univ.powersetCard 4, ∑ v : W, if S ⊆ K.neighborFinset v then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ Finset.univ.powersetCard 4,
            (Finset.univ.filter fun v : W => S ⊆ K.neighborFinset v).card := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.card_filter]
  have hdc_le : ∑ v : W, (K.degree v).choose 4 ≤ 3 * (Fintype.card W).choose 4 := by
    rw [hdc]
    calc ∑ S ∈ Finset.univ.powersetCard 4,
          (Finset.univ.filter fun v : W => S ⊆ K.neighborFinset v).card
        ≤ ∑ _S ∈ Finset.univ.powersetCard 4, 3 :=
          Finset.sum_le_sum fun S hS =>
            common_nbrs_le_three_of_c8free K hC8 (Finset.mem_powersetCard.mp hS).2
      _ = 3 * (Fintype.card W).choose 4 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  have hconst : ∑ _v : W, c₀ = c₀ * Fintype.card W := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  rw [hLHS, Finset.sum_add_distrib, hconst] at hsum_deg
  have hmono_ch : (Fintype.card W).choose 4 ≤ n₀.choose 4 := Nat.choose_le_choose 4 hn
  have hmono_cn : c₀ * Fintype.card W ≤ c₀ * n₀ := Nat.mul_le_mul_left c₀ hn
  have h2c : (2 * c₁) * K.edgeFinset.card ≤ 3 * n₀.choose 4 + c₀ * n₀ := by
    rw [Nat.mul_comm 2 c₁, Nat.mul_assoc]; omega
  by_contra hgt
  have hmul : (2 * c₁) * (B + 1) ≤ (2 * c₁) * K.edgeFinset.card :=
    Nat.mul_le_mul_left (2 * c₁) (by omega)
  omega

/-- **Lemma 9.1 + Cor. 9.3(1) (`h_K4` Component Bound):** for every `C_8`-free graph `K`
with `⌊|V(K)| / 2⌋ ≤ 7`, `|E(K)| ≤ h_K4 (⌊|V(K)| / 2⌋)`. -/
theorem c8free_edges_le_hK4 {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hn : Fintype.card W / 2 ≤ 7) (hC8 : KGen.IsC2kFree K 4) :
    K.edgeFinset.card ≤ h_K4 (Fintype.card W / 2) := by
  by_cases ht3 : Fintype.card W / 2 ≤ 3
  · have hch := K.card_edgeFinset_le_card_choose_two
    have hn_le : Fintype.card W ≤ 2 * (Fintype.card W / 2) + 1 := by omega
    have hch2 := Nat.choose_le_choose 2 hn_le
    have hle := le_trans hch hch2
    rcases (by omega : Fintype.card W / 2 = 0 ∨ Fintype.card W / 2 = 1 ∨
        Fintype.card W / 2 = 2 ∨ Fintype.card W / 2 = 3) with h | h | h | h <;>
      · rw [h] at hle ⊢; exact le_trans hle (by decide)
  · by_cases ht4 : Fintype.card W / 2 = 4
    · rw [ht4]
      exact c8free_edges_le_of_tangent K hC8 (n₀ := 9) (c₁ := 35) (c₀ := 210) (B := 32)
        (by omega) (choose_four_tangent (d₀ := 7) (by decide) (by decide)) (by decide)
    · by_cases ht5 : Fintype.card W / 2 = 5
      · rw [ht5]
        exact c8free_edges_le_of_tangent K hC8 (n₀ := 11) (c₁ := 56) (c₀ := 378) (B := 45)
          (by omega) (choose_four_tangent (d₀ := 8) (by decide) (by decide)) (by decide)
      · by_cases ht6 : Fintype.card W / 2 = 6
        · rw [ht6]
          exact c8free_edges_le_of_tangent K hC8 (n₀ := 13) (c₁ := 84) (c₀ := 630) (B := 61)
            (by omega) (choose_four_tangent (d₀ := 9) (by decide) (by decide)) (by decide)
        · have ht7 : Fintype.card W / 2 = 7 := by omega
          rw [ht7]
          exact c8free_n_le_15_edges_le_75 K (by omega) hC8

section ClassicalBridge

open scoped Classical

/-- **Corollary 9.3(2) (`k = 4` Exterior Bound on `H - U`):** -/
theorem card_delGraph_edges_le_hK4 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hC8 : KGen.IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U ≤ 7) :
    (KGen.delGraph (KGen.edgeInducedGraph G C hC) U).edgeFinset.card ≤
      h_K4 (KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U) := by
  let H := KGen.edgeInducedGraph G C hC
  have hH_free : KGen.IsC2kFree H 4 := KGen.isC2kFree_of_le (KGen.edgeInducedGraph_le G C hC) hC8
  let embDel : KGen.delGraph H U ↪g H :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := by
        intro ⟨x, hx⟩ ⟨y, hy⟩
        change H.Adj x y ↔ (KGen.delGraph H U).Adj ⟨x, hx⟩ ⟨y, hy⟩
        simp only [KGen.delGraph, SimpleGraph.Subgraph.coe_adj,
          SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj,
          SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and]
        exact ⟨fun h => ⟨hx.2, hy.2, h⟩, fun ⟨_, _, h⟩ => h⟩ }
  have hDel_free : KGen.IsC2kFree (KGen.delGraph H U) 4 := KGen.isC2kFree_of_embedding embDel hH_free
  rw [KGen.card_edgeFinset_delGraph_eq_sum_components]
  have hcomp_bound : ∀ c : (KGen.delGraph H U).ConnectedComponent,
      ((KGen.delGraph H U).induce c.supp).edgeFinset.card ≤ h_K4 (c.supp.ncard / 2) := by
    intro c
    have hc_free : KGen.IsC2kFree ((KGen.delGraph H U).induce c.supp) 4 :=
      KGen.isC2kFree_of_embedding (SimpleGraph.Embedding.induce c.supp) hDel_free
    let cf := Finset.univ.filter fun v => (KGen.delGraph H U).connectedComponentMk v = c
    have hcf_coe : (cf : Set ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts) = c.supp := by
      ext v; simp [cf, ConnectedComponent.mem_supp_iff]
    have hcard_cf : Fintype.card c.supp = cf.card := by
      rw [← Fintype.card_coe cf]
      exact Fintype.card_congr
        { toFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
          invFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    have hc_card : Fintype.card c.supp = c.supp.ncard := by
      rw [hcard_cf, ← hcf_coe, Set.ncard_coe_finset]
    have htc : c.supp.ncard / 2 ≤ 7 := by
      have hs := Finset.single_le_sum (f := fun c' : (KGen.delGraph H U).ConnectedComponent => c'.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      exact le_trans hs hT
    have h0 := c8free_edges_le_hK4 ((KGen.delGraph H U).induce c.supp) (hc_card ▸ htc) hc_free
    rwa [hc_card] at h0
  have hsum_hk4 : ∀ s : Finset (KGen.delGraph H U).ConnectedComponent,
      ∑ c ∈ s, c.supp.ncard / 2 ≤ 7 →
      ∑ c ∈ s, h_K4 (c.supp.ncard / 2) ≤ h_K4 (∑ c ∈ s, c.supp.ncard / 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [h_K4]
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha] at hs ⊢
      rw [Finset.sum_insert ha]
      exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (h_K4_superadd hs)
  calc ∑ c : (KGen.delGraph H U).ConnectedComponent, ((KGen.delGraph H U).induce c.supp).edgeFinset.card
      ≤ ∑ c : (KGen.delGraph H U).ConnectedComponent, h_K4 (c.supp.ncard / 2) :=
        Finset.sum_le_sum fun c _ => hcomp_bound c
    _ ≤ h_K4 (∑ c : (KGen.delGraph H U).ConnectedComponent, c.supp.ncard / 2) := hsum_hk4 _ hT

end ClassicalBridge

private lemma largeT_k4_arith (Δ T : ℕ) (hΔ : 14 ≤ Δ) (hT1 : 3 ≤ T) (hT2 : T ≤ 7) :
    (7 - T) * Δ + h_K4 T + T * (Δ - 14) ≤ 7 * (Δ - 3) := by
  have hsumΔ : (7 - T) * Δ + T * Δ = 7 * Δ := by
    rw [← Nat.add_mul, show (7 - T) + T = 7 by omega]
  have hsub14 : T * (Δ - 14) + 14 * T = T * Δ := by
    rw [Nat.mul_comm 14 T, Nat.mul_sub_left_distrib]
    have h14 : T * 14 ≤ T * Δ := Nat.mul_le_mul_left T hΔ
    omega
  have hsub3 : 7 * (Δ - 3) + 21 = 7 * Δ := by
    rw [Nat.mul_sub_left_distrib]; omega
  rcases (by omega : T = 3 ∨ T = 4 ∨ T = 5 ∨ T = 6 ∨ T = 7) with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [h_K4] at *; omega

/-- **`Wall 1` for `k = 4` (`E2` exact bound on `T ∈ {3..7}` with stability slack):** -/
theorem largeT_k4_bound_slack {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 14 ≤ Δ) (hC8 : KGen.IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U ≤ 7)
    (hT : 3 ≤ KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U) :
    C.card + (KGen.inducedEdges G U).card +
      (7 - KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U - U.card) * Δ +
      KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U * (Δ - 14) ≤
      7 * (Δ - 3) := by
  let T := KGen.compHalfSum (KGen.edgeInducedGraph G C hC) U
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC U Δ hdeg
  have h2 := card_delGraph_edges_le_hK4 G hC8 C hC U (by omega)
  have harith := largeT_k4_arith Δ T hΔ hT (by omega)
  have hsum_Δ : U.card * Δ + (7 - T - U.card) * Δ = (7 - T) * Δ := by
    rw [← Nat.add_mul, show U.card + (7 - T - U.card) = 7 - T by omega]
  rw [← hsum_Δ] at harith
  dsimp only [T] at h1 h2 harith
  omega

/-- **Unconditional `k = 4, Δ ≥ 14` Corollary (`E1`/`E2` clean, ZERO Woodall):** -/
theorem c8free_strongClique_le_d14
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 14 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3) := by
  have hdeg : ∀ x : V, G.degree x ≤ Δ := fun x => (G.degree_le_maxDegree x).trans hmax
  let _ : DecidableEq V := Classical.decEq V
  have hC_sc : KGen.CCKP43M.IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (KGen.CCKP43M.strongAdj_iff_lineGraph_edist_le_two G
        ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  obtain ⟨U, hUT⟩ := KGen.tutte_berge_exists_strongClique G (by decide : 3 ≤ 4) hC8 C hC_sc
  by_cases hT : 3 ≤ KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U
  · exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _)
        (largeT_k4_bound_slack G hΔ hC8 C hC_sub U (fun x _ => hdeg x) hUT hT)))
  · by_contra hgt
    have hlow : (2 * 4 - 1) * (Δ - 4 + 1) + 1 ≤ C.card := by omega
    exact smallT_refute G (by decide : 3 ≤ 4)
      (by rw [threshR1_eq_4k_sub_2 (by decide)]; exact hΔ)
      hC8 C hC_sc U (fun x _ => hdeg x) hUT (by omega) hlow

/-- **`Δ = G.maxDegree` Specialization (`k = 4, Δ ≥ 14`, Unconditional, ZERO Woodall):** -/
theorem c8free_strongClique_le_maxDegree_d14
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 14 ≤ G.maxDegree)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (G.maxDegree - 3) :=
  c8free_strongClique_le_d14 G hΔ le_rfl hC8 C hC_sub hC_dist

end
end KGLow
