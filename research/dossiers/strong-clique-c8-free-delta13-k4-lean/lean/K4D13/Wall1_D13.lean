module

public import K4D13.N9_P7Free
public import K4D13.Dense7_Core
public import KGLow.CliquePaddedWoodall
public import KGLow.Woodall_Thm4

/-!
  #5 `K4D13.Wall1_D13`: **Lemma 5.1** (`h_D13`, `h_D13_superadd`, `c8free_edges_le_hD13`),
  **Proposition 5.2** (`wall1_T_ge_4_bound_slack` for `T ∈ {4..7}`), and **Proposition 5.4**
  (`wall1_T_eq_3_dispatch` for `T = 3`, closing bound, `Δ = 13` uniqueness, and `Δ ≥ 14` stability).
-/

namespace K4D13

open SimpleGraph KGen KGLow

@[expose] public section

/-- Exterior component edge bound `h_{13}(t)` for `C_8`-free graphs with `⌊|V(K)| / 2⌋ = t ≤ 7`. -/
def h_D13 (t : ℕ) : ℕ :=
  match t with
  | 0 => 0
  | 1 => 3
  | 2 => 10
  | 3 => 21
  | 4 => 29
  | 5 => 39
  | 6 => 42
  | _ => 56

/-- **Lemma 5.1(2):** Superadditivity of `h_D13` on `a + b ≤ 7`. -/
theorem h_D13_superadd {a b : ℕ} (hab : a + b ≤ 7) :
    h_D13 a + h_D13 b ≤ h_D13 (a + b) := by
  have hfin : ∀ x : Fin 8, ∀ y : Fin 8, x.1 + y.1 ≤ 7 →
      h_D13 x.1 + h_D13 y.1 ≤ h_D13 (x.1 + y.1) := by decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ hab

private lemma woodallThm4_k4 : WoodallThm4Prop 4 := fun n F _ hn hC => by
  have h0 := woodall_thm4_c2kfree (by decide : 3 ≤ 4) F (by rw [Fintype.card_fin]; exact hn) hC
  rwa [Fintype.card_fin] at h0

/-- **Lemma 5.1(1):** Every `C_8`-free graph `K` with `⌊|V(K)| / 2⌋ ≤ 7` has `|E(K)| ≤ h_D13 (⌊|V(K)| / 2⌋)`. -/
theorem c8free_edges_le_hD13 {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hn : Fintype.card W / 2 ≤ 7) (hC8 : IsC2kFree K 4) :
    K.edgeFinset.card ≤ h_D13 (Fintype.card W / 2) := by
  by_cases ht3 : Fintype.card W / 2 ≤ 3
  · have hch := K.card_edgeFinset_le_card_choose_two
    have hn_le : Fintype.card W ≤ 2 * (Fintype.card W / 2) + 1 := by omega
    have hle := le_trans hch (Nat.choose_le_choose 2 hn_le)
    rcases (by omega : Fintype.card W / 2 = 0 ∨ Fintype.card W / 2 = 1 ∨
        Fintype.card W / 2 = 2 ∨ Fintype.card W / 2 = 3) with h | h | h | h <;>
      · rw [h] at hle ⊢; exact le_trans hle (by decide)
  · by_cases ht4 : Fintype.card W / 2 = 4
    · rw [ht4]; exact c8free_n_le_9_edges_le_29 K (by omega) hC8
    · have hcpw := card_edges_le_hCPW_component (by decide : 3 ≤ 4) woodallThm4_k4 K hC8 (by omega)
      rcases (by omega : Fintype.card W / 2 = 5 ∨ Fintype.card W / 2 = 6 ∨
          Fintype.card W / 2 = 7) with h | h | h <;>
        · rw [h] at hcpw ⊢; exact le_trans hcpw (by decide)

section ClassicalBridge

open scoped Classical

private lemma delGraph_isC2kFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V) :
    IsC2kFree (delGraph (edgeInducedGraph G C hC) U) 4 := by
  let H := edgeInducedGraph G C hC
  have hH_free : IsC2kFree H 4 := isC2kFree_of_le (edgeInducedGraph_le G C hC) hC8
  let embDel : delGraph H U ↪g H :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := by
        intro ⟨x, hx⟩ ⟨y, hy⟩
        change H.Adj x y ↔ (delGraph H U).Adj ⟨x, hx⟩ ⟨y, hy⟩
        simp only [delGraph, SimpleGraph.Subgraph.coe_adj,
          SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj,
          SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and]
        exact ⟨fun h => ⟨hx.2, hy.2, h⟩, fun ⟨_, _, h⟩ => h⟩ }
  exact isC2kFree_of_embedding embDel hH_free

private lemma comp_card_eq_ncard {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) (c : (delGraph H U).ConnectedComponent) :
    Fintype.card c.supp = c.supp.ncard := by
  let cf := Finset.univ.filter fun v => (delGraph H U).connectedComponentMk v = c
  have hcf_coe : (cf : Set ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts) = c.supp := by
    ext v; simp [cf, ConnectedComponent.mem_supp_iff]
  have hcard_cf : Fintype.card c.supp = cf.card := by
    rw [← Fintype.card_coe cf]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
        invFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  rw [hcard_cf, ← hcf_coe, Set.ncard_coe_finset]

/-- **Lemma 5.1(3):** Exterior edge bound `|E(H - U)| ≤ h_D13 T` for `T ≤ 7`. -/
theorem card_delGraph_edges_le_hD13 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hT : compHalfSum (edgeInducedGraph G C hC) U ≤ 7) :
    (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card ≤
      h_D13 (compHalfSum (edgeInducedGraph G C hC) U) := by
  let H := edgeInducedGraph G C hC
  have hDel_free := delGraph_isC2kFree G hC8 C hC U
  rw [card_edgeFinset_delGraph_eq_sum_components]
  have hcomp_bound : ∀ c : (delGraph H U).ConnectedComponent,
      ((delGraph H U).induce c.supp).edgeFinset.card ≤ h_D13 (c.supp.ncard / 2) := by
    intro c
    have hc_free : IsC2kFree ((delGraph H U).induce c.supp) 4 :=
      isC2kFree_of_embedding (SimpleGraph.Embedding.induce c.supp) hDel_free
    have hc_card := comp_card_eq_ncard H U c
    have htc : c.supp.ncard / 2 ≤ 7 := by
      have hs := Finset.single_le_sum (f := fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      exact le_trans hs hT
    have h0 := c8free_edges_le_hD13 ((delGraph H U).induce c.supp) (hc_card ▸ htc) hc_free
    rwa [hc_card] at h0
  have hsum_hd13 : ∀ s : Finset (delGraph H U).ConnectedComponent,
      ∑ c ∈ s, c.supp.ncard / 2 ≤ 7 →
      ∑ c ∈ s, h_D13 (c.supp.ncard / 2) ≤ h_D13 (∑ c ∈ s, c.supp.ncard / 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [h_D13]
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha] at hs ⊢
      rw [Finset.sum_insert ha]
      exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (h_D13_superadd hs)
  calc ∑ c : (delGraph H U).ConnectedComponent, ((delGraph H U).induce c.supp).edgeFinset.card
      ≤ ∑ c : (delGraph H U).ConnectedComponent, h_D13 (c.supp.ncard / 2) :=
        Finset.sum_le_sum fun c _ => hcomp_bound c
    _ ≤ h_D13 (∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard / 2) := hsum_hd13 _ hT

private lemma card_filter_avoid_le_delGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V) :
    (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤
      (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card := by
  let H := edgeInducedGraph G C hC
  have hsub : C.filter (fun e => ∀ v ∈ e, v ∉ U) ⊆
      (delGraph H U).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have haU : a ∉ U := hall a (Sym2.mem_mk_left a b)
    have hbU : b ∉ U := hall b (Sym2.mem_mk_right a b)
    have hadj : H.Adj a b := (H.mem_edgeFinset).mp (by rw [edgeInducedGraph_edgeFinset]; exact heC)
    have ha_del : a ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := by
      simp [SimpleGraph.Subgraph.deleteVerts, haU]
    have hb_del : b ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := by
      simp [SimpleGraph.Subgraph.deleteVerts, hbU]
    refine Finset.mem_image.mpr ⟨s(⟨a, ha_del⟩, ⟨b, hb_del⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    simpa [delGraph, SimpleGraph.Subgraph.deleteVerts] using ⟨haU, hbU, hadj⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma choose_two_le_half (n : ℕ) : n.choose 2 ≤ (n / 2) * (2 * (n / 2) + 1) := by
  have h := Nat.choose_le_choose 2 (show n ≤ 2 * (n / 2) + 1 by omega)
  rw [Nat.choose_two_right] at h ⊢
  have hid : (2 * (n / 2) + 1) * (2 * (n / 2) + 1 - 1) = 2 * ((n / 2) * (2 * (n / 2) + 1)) := by
    rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_assoc]
  rw [Nat.choose_two_right, hid, Nat.mul_div_cancel_left _ (by decide)] at h
  exact h

private lemma exists_dense7_comp_of_t3_ge_19 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (hT3 : compHalfSum (edgeInducedGraph G C hC) U = 3)
    (h19 : 19 ≤ (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card) :
    ∃ U' : Finset V, U'.card = 7 ∧
      19 ≤ (C.filter (p := fun e => ∀ v ∈ e, v ∈ U')).card := by
  let H := edgeInducedGraph G C hC
  replace hT3 : compHalfSum H U = 3 := hT3
  replace h19 : 19 ≤ (delGraph H U).edgeFinset.card := h19
  have hcomp_triv : ∀ c : (delGraph H U).ConnectedComponent,
      ((delGraph H U).induce c.supp).edgeFinset.card ≤
        (c.supp.ncard / 2) * (2 * (c.supp.ncard / 2) + 1) := fun c => by
    have hch := ((delGraph H U).induce c.supp).card_edgeFinset_le_card_choose_two
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hch
    exact le_trans hch (choose_two_le_half _)
  have hc0_ex : ∃ c₀ : (delGraph H U).ConnectedComponent, 3 ≤ c₀.supp.ncard / 2 := by
    by_contra hnone
    simp only [not_exists] at hnone
    have hle5 : ∑ c : (delGraph H U).ConnectedComponent,
          ((delGraph H U).induce c.supp).edgeFinset.card ≤ 15 := by
      calc ∑ c : (delGraph H U).ConnectedComponent, ((delGraph H U).induce c.supp).edgeFinset.card
          ≤ ∑ c : (delGraph H U).ConnectedComponent, (c.supp.ncard / 2) * 5 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have ht2 : c.supp.ncard / 2 ≤ 2 := by have := hnone c; omega
            exact le_trans (hcomp_triv c) (Nat.mul_le_mul_left _ (by omega))
        _ = (∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard / 2) * 5 := by rw [← Finset.sum_mul]
        _ = 15 := by change compHalfSum H U * 5 = 15; rw [hT3]
    rw [card_edgeFinset_delGraph_eq_sum_components] at h19
    omega
  obtain ⟨c₀, hc₀_ge⟩ := hc0_ex
  have hsingle : c₀.supp.ncard / 2 ≤ compHalfSum H U :=
    Finset.single_le_sum (f := fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c₀)
  have hc₀_eq : c₀.supp.ncard / 2 = 3 := by omega
  have hrest_zero : ∀ c : (delGraph H U).ConnectedComponent, c ≠ c₀ →
      ((delGraph H U).induce c.supp).edgeFinset.card = 0 := fun c hc_ne => by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2) (Finset.mem_univ c₀)
    have hsum0 : ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 = 0 := by
      change c₀.supp.ncard / 2 + ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 = compHalfSum H U at hsplit
      omega
    have htc0 : c.supp.ncard / 2 = 0 :=
      Finset.sum_eq_zero_iff.mp hsum0 c (Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ c⟩)
    have hct := hcomp_triv c
    rw [htc0, Nat.zero_mul] at hct; omega
  have hsum_c₀ : (delGraph H U).edgeFinset.card = ((delGraph H U).induce c₀.supp).edgeFinset.card := by
    rw [card_edgeFinset_delGraph_eq_sum_components,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
    have h0 : ∑ c ∈ Finset.univ.erase c₀, ((delGraph H U).induce c.supp).edgeFinset.card = 0 :=
      Finset.sum_eq_zero fun c hc => hrest_zero c (Finset.mem_erase.mp hc).1
    omega
  have hc₀_edges : 19 ≤ ((delGraph H U).induce c₀.supp).edgeFinset.card := hsum_c₀ ▸ h19
  have hc₀_card7 : c₀.supp.ncard = 7 := by
    by_contra hne7
    have hnc6 : c₀.supp.ncard = 6 := by omega
    have hch := ((delGraph H U).induce c₀.supp).card_edgeFinset_le_card_choose_two
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hnc6] at hch
    have : Nat.choose 6 2 = 15 := by decide
    omega
  let U' : Finset V := Finset.univ.filter fun v =>
    ∃ hv : v ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts, (⟨v, hv⟩ : _) ∈ c₀.supp
  have hU'_card : U'.card = 7 := by
    rw [← hc₀_card7, ← comp_card_eq_ncard H U c₀]
    symm
    refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
    · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩
    · intro x₁ _ x₂ _ heq; exact Subtype.ext (Subtype.ext heq)
    · intro v hv
      obtain ⟨hv_del, hvc⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨⟨⟨v, hv_del⟩, hvc⟩, Finset.mem_univ _, rfl⟩
  have hC_in_ge : 19 ≤ (C.filter (p := fun e => ∀ v ∈ e, v ∈ U')).card := by
    have hcard_bij : ((delGraph H U).induce c₀.supp).edgeFinset.card ≤
        (C.filter (p := fun e => ∀ v ∈ e, v ∈ U')).card := by
      refine Finset.card_le_card_of_injOn (fun e => Sym2.map (fun x => x.1.1) e) ?_ ?_
      · intro e he
        rcases e with ⟨⟨⟨a, ha_del⟩, ha_c⟩, ⟨⟨b, hb_del⟩, hb_c⟩⟩
        have hadj : H.Adj a b :=
          (((delGraph H U).induce c₀.supp).mem_edgeFinset.mp he).2.2
        have heC : s(a, b) ∈ C := by
          rw [← edgeInducedGraph_edgeFinset G C hC]; exact (H.mem_edgeFinset).mpr hadj
        have haU' : a ∈ U' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_del, ha_c⟩
        have hbU' : b ∈ U' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_del, hb_c⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨heC, fun v hv => by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩)
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective (fun x y h => Subtype.ext (Subtype.ext h)) heq
    exact le_trans hc₀_edges hcard_bij
  exact ⟨U', hU'_card, hC_in_ge⟩

end ClassicalBridge

/-- **Proposition 5.2 (`Wall 1A`, `T ∈ {4..7}`):** Strict bound and stability slack for all `Δ ≥ 13`. -/
theorem wall1_T_ge_4_bound_slack {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC) U ≤ 7)
    (hT : 4 ≤ compHalfSum (edgeInducedGraph G C hC) U) :
    C.card + (inducedEdges G U).card +
      (7 - compHalfSum (edgeInducedGraph G C hC) U - U.card) * Δ +
      compHalfSum (edgeInducedGraph G C hC) U * (Δ - 13) + 2 ≤ 7 * (Δ - 3) := by
  let T := compHalfSum (edgeInducedGraph G C hC) U
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC U Δ hdeg
  have h2 := card_delGraph_edges_le_hD13 G hC8 C hC U (by omega)
  have hsum_Δ : U.card * Δ + (7 - T - U.card) * Δ = (7 - T) * Δ := by
    rw [← Nat.add_mul, show U.card + (7 - T - U.card) = 7 - T by omega]
  have harith : (7 - T) * Δ + h_D13 T + T * (Δ - 13) + 2 ≤ 7 * (Δ - 3) := by
    have hsumT : (7 - T) * Δ + T * Δ = 7 * Δ := by
      rw [← Nat.add_mul, show (7 - T) + T = 7 by omega]
    have hsub13 : T * (Δ - 13) + 13 * T = T * Δ := by
      rw [Nat.mul_comm 13 T, Nat.mul_sub_left_distrib]
      have h13 : T * 13 ≤ T * Δ := Nat.mul_le_mul_left T hΔ
      omega
    have hsub3 : 7 * (Δ - 3) + 21 = 7 * Δ := by rw [Nat.mul_sub_left_distrib]; omega
    have hv : h_D13 4 = 29 ∧ h_D13 5 = 39 ∧ h_D13 6 = 42 ∧ h_D13 7 = 56 := ⟨rfl, rfl, rfl, rfl⟩
    rcases (by omega : T = 4 ∨ T = 5 ∨ T = 6 ∨ T = 7) with h | h | h | h <;>
      · rw [h] at hsumT hsub13 ⊢; omega
  rw [← hsum_Δ] at harith
  dsimp only [T] at h1 h2 harith
  omega

/-- **Proposition 5.4 (`Wall 1B`, `T = 3`):** Dispatches `|U| ≤ 3`, `|U| = 4 ∧ |E(H-U)| ≤ 18`,
and `|U| = 4 ∧ |E(H-U)| ≥ 19` for bound, `Δ = 13` equality, and `Δ ≥ 14` stability. -/
theorem wall1_T_eq_3_dispatch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (U : Finset V) (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT3 : compHalfSum (edgeInducedGraph G C hC.1) U = 3) :
    C.card ≤ 7 * (Δ - 3) ∧
      (∀ δ : ℕ, ((Δ = 13 ∧ δ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13)) →
        7 * (Δ - 3) + 1 ≤ C.card + δ →
        ∃ U' : Finset V, U'.card = 7 ∧
          (∀ u ∈ U', ∀ v ∈ U', u ≠ v → G.Adj u v) ∧
          (∀ e ∈ C, ∃ u ∈ U', u ∈ e) ∧
          (∀ w : V, w ∉ U' → (U'.filter fun u => G.Adj u w).card ≤ 1) ∧
          (∀ u ∈ U', (Finset.univ.filter fun w => w ∉ U' ∧ s(u, w) ∈ C).card ≤ Δ - 6)) := by
  by_cases hU3 : U.card ≤ 3
  · have hdec := card_edgeFinset_le_of_decomp G C hC.1 U Δ (fun x _ => hdeg x)
    rw [hT3] at hdec
    have hUΔ : U.card * Δ ≤ 3 * Δ := Nat.mul_le_mul_right Δ hU3
    refine ⟨by omega, fun δ hmode hlow => ?_⟩
    rcases hmode with ⟨rfl, rfl⟩ | ⟨h14, rfl⟩ <;> omega
  · have hU4 : U.card = 4 := by omega
    classical
    by_cases hE18 : (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ 18
    · have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U Δ (fun x _ => hdeg x)
      rw [hU4] at h1
      refine ⟨by omega, fun δ hmode hlow => False.elim ?_⟩
      rcases hmode with ⟨rfl, rfl⟩ | ⟨h14, rfl⟩
      · have hCout := le_trans (card_filter_avoid_le_delGraph G C hC.1 U) hE18
        exact t3_u4_e18_eq70_absurd G hC8 C hC U (fun x _ => hdeg x) hU4 hCout (by omega)
      · omega
    · have h19 : 19 ≤ (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card := by omega
      obtain ⟨U', hU'_card, hCin19⟩ := exists_dense7_comp_of_t3_ge_19 G C hC.1 U hT3 h19
      rcases dense7_structure_or_bound G (by omega : 6 ≤ Δ) hC8 C hC hdeg U' hU'_card
          (by convert hCin19) with
        ⟨hC_le, hU'c, hK7, hChit, hWdeg, hBdeg⟩ | hC_drop
      · exact ⟨hC_le, fun _ _ _ => ⟨U', hU'c, hK7, hChit, hWdeg, hBdeg⟩⟩
      · refine ⟨by omega, fun δ hmode hlow => False.elim ?_⟩
        rcases hmode with ⟨rfl, rfl⟩ | ⟨h14, rfl⟩ <;> omega

end
end K4D13
