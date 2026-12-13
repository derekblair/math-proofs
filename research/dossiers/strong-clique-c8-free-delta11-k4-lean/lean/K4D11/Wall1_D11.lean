module

public import K4D11.Ex11_34
public import K4D11.CellGen
public import K4D12.Wall1_D12

/-!
  `K4D11.Wall1_D11`: the exterior table `h_D11 = (0,3,10,21,24,34,42,56)` (superadditive; `t = 4`
  by `l8_23` / Lemma B, `t = 5` by the (2,5) bound `c8free_10_11_le_34`), the exterior bound
  `e(H - U) ≤ h_D11 T`, the `T ≥ 4` cells at `Δ = 11` (cell (3,4) via a `K₇` of `C`-edges and
  `CellGen.cell_gen`), and the `T = 3` cells (`|U| = 4` dense via the refined `cell_gen`).
  Helpers are copied from `K4D12.Wall1_D12` (private there). Native, Neon review pending.
  The sparse `(4,3)` sub-cell (`13 ≤ e(H - U) ≤ 15`) is taken as a hypothesis `hsparse` here and
  discharged in `K4D11.Cell43S`.
-/

namespace K4D11

open SimpleGraph KGen KGLow

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

/-- Exterior component edge bound `h_{11}(t)`. -/
def h_D11 (t : ℕ) : ℕ :=
  match t with
  | 0 => 0
  | 1 => 3
  | 2 => 10
  | 3 => 21
  | 4 => 24
  | 5 => 34
  | 6 => 42
  | _ => 56

theorem h_D11_superadd {a b : ℕ} (hab : a + b ≤ 7) :
    h_D11 a + h_D11 b ≤ h_D11 (a + b) := by
  have hfin : ∀ x : Fin 8, ∀ y : Fin 8, x.1 + y.1 ≤ 7 →
      h_D11 x.1 + h_D11 y.1 ≤ h_D11 (x.1 + y.1) := by decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ hab

private lemma woodallThm4_k4 : WoodallThm4Prop 4 := fun n F _ hn hC => by
  have h0 := woodall_thm4_c2kfree (by decide : 3 ≤ 4) F (by rw [Fintype.card_fin]; exact hn) hC
  rwa [Fintype.card_fin] at h0

theorem c8free_edges_le_hD11 {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hn : Fintype.card W / 2 ≤ 7) (hC8 : IsC2kFree K 4) :
    K.edgeFinset.card ≤ h_D11 (Fintype.card W / 2) := by
  by_cases ht3 : Fintype.card W / 2 ≤ 3
  · have hch := K.card_edgeFinset_le_card_choose_two
    have hn_le : Fintype.card W ≤ 2 * (Fintype.card W / 2) + 1 := by omega
    have hle := le_trans hch (Nat.choose_le_choose 2 hn_le)
    rcases (by omega : Fintype.card W / 2 = 0 ∨ Fintype.card W / 2 = 1 ∨
        Fintype.card W / 2 = 2 ∨ Fintype.card W / 2 = 3) with h | h | h | h <;>
      · rw [h] at hle ⊢; exact le_trans hle (by decide)
  by_cases ht4 : Fintype.card W / 2 = 4
  · rw [ht4]
    change K.edgeFinset.card ≤ 24
    rcases (by omega : Fintype.card W = 8 ∨ Fintype.card W = 9) with h | h
    · by_contra hgt
      exact hC8 (l8_23 K h (by omega))
    · by_contra hgt
      have := (lemmaB K h (by omega) hC8).1
      omega
  by_cases ht5 : Fintype.card W / 2 = 5
  · rw [ht5]
    exact c8free_10_11_le_34 K (by omega) hC8
  have hcpw := card_edges_le_hCPW_component (by decide : 3 ≤ 4) woodallThm4_k4 K hC8 (by omega)
  rcases (by omega : Fintype.card W / 2 = 6 ∨ Fintype.card W / 2 = 7) with h | h <;>
    · rw [h] at hcpw ⊢; exact le_trans hcpw (by decide)

section ClassicalBridge11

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

/-- **Lemma 5.1(3):** Exterior edge bound `|E(H - U)| ≤ h_D11 T` for `T ≤ 7`. -/
theorem card_delGraph_edges_le_hD11 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hT : compHalfSum (edgeInducedGraph G C hC) U ≤ 7) :
    (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card ≤
      h_D11 (compHalfSum (edgeInducedGraph G C hC) U) := by
  let H := edgeInducedGraph G C hC
  have hDel_free := delGraph_isC2kFree G hC8 C hC U
  rw [card_edgeFinset_delGraph_eq_sum_components]
  have hcomp_bound : ∀ c : (delGraph H U).ConnectedComponent,
      ((delGraph H U).induce c.supp).edgeFinset.card ≤ h_D11 (c.supp.ncard / 2) := by
    intro c
    have hc_free : IsC2kFree ((delGraph H U).induce c.supp) 4 :=
      isC2kFree_of_embedding (SimpleGraph.Embedding.induce c.supp) hDel_free
    have hc_card := comp_card_eq_ncard H U c
    have htc : c.supp.ncard / 2 ≤ 7 := by
      have hs := Finset.single_le_sum (f := fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      exact le_trans hs hT
    have h0 := c8free_edges_le_hD11 ((delGraph H U).induce c.supp) (hc_card ▸ htc) hc_free
    rwa [hc_card] at h0
  have hsum_hd13 : ∀ s : Finset (delGraph H U).ConnectedComponent,
      ∑ c ∈ s, c.supp.ncard / 2 ≤ 7 →
      ∑ c ∈ s, h_D11 (c.supp.ncard / 2) ≤ h_D11 (∑ c ∈ s, c.supp.ncard / 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [h_D11]
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha] at hs ⊢
      rw [Finset.sum_insert ha]
      exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (h_D11_superadd hs)
  calc ∑ c : (delGraph H U).ConnectedComponent, ((delGraph H U).induce c.supp).edgeFinset.card
      ≤ ∑ c : (delGraph H U).ConnectedComponent, h_D11 (c.supp.ncard / 2) :=
        Finset.sum_le_sum fun c _ => hcomp_bound c
    _ ≤ h_D11 (∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard / 2) := hsum_hd13 _ hT


private lemma choose_two_le_half (n : ℕ) : n.choose 2 ≤ (n / 2) * (2 * (n / 2) + 1) := by
  have h := Nat.choose_le_choose 2 (show n ≤ 2 * (n / 2) + 1 by omega)
  rw [Nat.choose_two_right] at h ⊢
  have hid : (2 * (n / 2) + 1) * (2 * (n / 2) + 1 - 1) = 2 * ((n / 2) * (2 * (n / 2) + 1)) := by
    rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_assoc]
  rw [Nat.choose_two_right, hid, Nat.mul_div_cancel_left _ (by decide)] at h
  exact h


/-- A 7-vertex complete graph has `≥ 21` edges. -/
lemma clique7_edges {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (hn : Fintype.card W = 7) (hcl : ∀ a b : W, a ≠ b → J.Adj a b) : 21 ≤ J.edgeFinset.card := by
  have hs := J.sum_degrees_eq_twice_card_edges
  have hd : ∀ v, 6 ≤ J.degree v := fun v => by
    rw [← J.card_neighborFinset_eq_degree]
    have hsub : Finset.univ.erase v ⊆ J.neighborFinset v := fun w hw =>
      (J.mem_neighborFinset v w).mpr (hcl v w (Finset.ne_of_mem_erase hw).symm)
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn] at h2
    omega
  have h6 : ∑ _v : W, 6 ≤ ∑ v, J.degree v := Finset.sum_le_sum fun v _ => hd v
  rw [Finset.sum_const, Finset.card_univ, hn, smul_eq_mul] at h6
  omega

/-- The vertex set of a component of `H - U`, as a finset of `V`. -/
theorem comp_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (c₀ : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) :
    ∃ U' : Finset V, U'.card = c₀.supp.ncard ∧ Disjoint U' U ∧
      ((delGraph (edgeInducedGraph G C hC) U).induce c₀.supp).edgeFinset.card ≤
        (C.filter (p := fun e => ∀ v ∈ e, v ∈ U')).card := by
  let H := edgeInducedGraph G C hC
  let U' : Finset V := Finset.univ.filter fun v =>
    ∃ hv : v ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts, (⟨v, hv⟩ : _) ∈ c₀.supp
  have hU'_card : U'.card = c₀.supp.ncard := by
    rw [← comp_card_eq_ncard H U c₀]
    symm
    refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
    · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩
    · intro x₁ _ x₂ _ heq; exact Subtype.ext (Subtype.ext heq)
    · intro v hv
      obtain ⟨hv_del, hvc⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨⟨⟨v, hv_del⟩, hvc⟩, Finset.mem_univ _, rfl⟩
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
  have hdisj : Disjoint U' U := Finset.disjoint_left.mpr fun v hv hvU => by
    obtain ⟨hv_del, -⟩ := (Finset.mem_filter.mp hv).2
    simp [SimpleGraph.Subgraph.deleteVerts] at hv_del
    exact hv_del hvU
  exact ⟨U', hU'_card, hdisj, hcard_bij⟩

/-- A 7-clique of a component of `H - U` gives a 7-set of `V` avoiding `U` with `≥ 21` edges of `C`. -/
theorem comp_clique7 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (c₀ : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) (K : Finset c₀.supp)
    (hK : K.card = 7) (hcl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      ((delGraph (edgeInducedGraph G C hC) U).induce c₀.supp).Adj a b) :
    ∃ U' : Finset V, U'.card = 7 ∧ Disjoint U' U ∧
      21 ≤ (C.filter (p := fun e => ∀ v ∈ e, v ∈ U')).card := by
  let H := edgeInducedGraph G C hC
  have hkey : ∀ x y : V, H.Adj x y → s(x, y) ∈ C := fun x y hxy => by
    rw [← edgeInducedGraph_edgeFinset G C hC]; exact (H.mem_edgeFinset).mpr hxy
  let f : c₀.supp → V := fun x => x.1.1
  have finj : Function.Injective f := fun x y h => Subtype.ext (Subtype.ext h)
  let U' := K.image f
  have hU' : U'.card = 7 := by rw [Finset.card_image_of_injective _ finj, hK]
  have hdisj : Disjoint U' U := Finset.disjoint_left.mpr fun v hv hvU => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
    have hx := x.1.2
    simp [SimpleGraph.Subgraph.deleteVerts] at hx
    exact hx hvU
  let J := ((delGraph H U).induce c₀.supp).induce (K : Set c₀.supp)
  have hJ : 21 ≤ J.edgeFinset.card :=
    clique7_edges J ((K4D12.card_coe_finset K).trans hK) fun a b hab =>
      hcl a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
  have hinj : J.edgeFinset.card ≤ (C.filter (p := fun e => ∀ v ∈ e, v ∈ U')).card := by
    refine Finset.card_le_card_of_injOn (fun e => Sym2.map (fun x => x.1.1.1) e) ?_ ?_
    · intro e he
      rcases e with ⟨a, b⟩
      have hadj : H.Adj a.1.1.1 b.1.1.1 := (J.mem_edgeFinset.mp he).2.2
      have heC : s(a.1.1.1, b.1.1.1) ∈ C := hkey _ _ hadj
      have ha : a.1.1.1 ∈ U' := Finset.mem_image_of_mem f a.2
      have hb : b.1.1.1 ∈ U' := Finset.mem_image_of_mem f b.2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨heC, fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩)
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective (fun x y h => Subtype.ext (Subtype.ext (Subtype.ext h))) heq
  exact ⟨U', hU', hdisj, hJ.trans hinj⟩

lemma comp_triv {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V)
    (c : (delGraph H U).ConnectedComponent) :
    ((delGraph H U).induce c.supp).edgeFinset.card ≤
      (c.supp.ncard / 2) * (2 * (c.supp.ncard / 2) + 1) := by
  have hch := ((delGraph H U).induce c.supp).card_edgeFinset_le_card_choose_two
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hch
  exact le_trans hch (choose_two_le_half _)

/-- **Cell (3,4) extraction:** `T = 4` and `e(H - U) ≥ 24` give a 7-set avoiding `U` with
`≥ 16` edges of `C` (a `K₇` of a 7-vertex component, or Lemma B in a 9-vertex one). -/
theorem exists_dense7_comp_of_t4_ge_24 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hT4 : compHalfSum (edgeInducedGraph G C hC) U = 4)
    (h24 : 24 ≤ (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card) :
    ∃ U' : Finset V, U'.card = 7 ∧ Disjoint U' U ∧
      16 ≤ (C.filter (p := fun e => ∀ v ∈ e, v ∈ U')).card := by
  let H := edgeInducedGraph G C hC
  replace hT4 : compHalfSum H U = 4 := hT4
  replace h24 : 24 ≤ (delGraph H U).edgeFinset.card := h24
  have hDel_free := delGraph_isC2kFree G hC8 C hC U
  have hc0_ex : ∃ c₀ : (delGraph H U).ConnectedComponent, 3 ≤ c₀.supp.ncard / 2 := by
    by_contra hnone
    simp only [not_exists] at hnone
    have hle : ∑ c : (delGraph H U).ConnectedComponent,
          ((delGraph H U).induce c.supp).edgeFinset.card ≤ 20 := by
      calc ∑ c : (delGraph H U).ConnectedComponent, ((delGraph H U).induce c.supp).edgeFinset.card
          ≤ ∑ c : (delGraph H U).ConnectedComponent, (c.supp.ncard / 2) * 5 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have ht2 : c.supp.ncard / 2 ≤ 2 := by have := hnone c; omega
            exact le_trans (comp_triv H U c) (Nat.mul_le_mul_left _ (by omega))
        _ = (∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard / 2) * 5 := by rw [← Finset.sum_mul]
        _ = 20 := by change compHalfSum H U * 5 = 20; rw [hT4]
    rw [card_edgeFinset_delGraph_eq_sum_components] at h24
    omega
  obtain ⟨c₀, hc₀_ge⟩ := hc0_ex
  have hsplitT := Finset.add_sum_erase Finset.univ
    (fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2) (Finset.mem_univ c₀)
  change c₀.supp.ncard / 2 + ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 = compHalfSum H U
    at hsplitT
  have hsplitE : (delGraph H U).edgeFinset.card = ((delGraph H U).induce c₀.supp).edgeFinset.card +
      ∑ c ∈ Finset.univ.erase c₀, ((delGraph H U).induce c.supp).edgeFinset.card := by
    rw [card_edgeFinset_delGraph_eq_sum_components, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  have hrest : ∑ c ∈ Finset.univ.erase c₀, ((delGraph H U).induce c.supp).edgeFinset.card ≤
      3 * ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hle1 : c.supp.ncard / 2 ≤ ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 :=
      Finset.single_le_sum (f := fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) hc
    have ht1 : c.supp.ncard / 2 ≤ 1 := by omega
    have htr := comp_triv H U c
    rcases (by omega : c.supp.ncard / 2 = 0 ∨ c.supp.ncard / 2 = 1) with h | h <;>
      · rw [h] at htr ⊢; omega
  have hc₀_card : Fintype.card c₀.supp = c₀.supp.ncard := comp_card_eq_ncard H U c₀
  have hc_free : IsC2kFree ((delGraph H U).induce c₀.supp) 4 :=
    isC2kFree_of_embedding (SimpleGraph.Embedding.induce c₀.supp) hDel_free
  rcases (by omega : c₀.supp.ncard / 2 = 3 ∨ c₀.supp.ncard / 2 = 4) with h3 | h4
  · -- 7-vertex component with `≥ 21` edges
    have he0 : 21 ≤ ((delGraph H U).induce c₀.supp).edgeFinset.card := by omega
    have hn7 : c₀.supp.ncard = 7 := by
      by_contra hne7
      have hnc6 : c₀.supp.ncard = 6 := by omega
      have hch := ((delGraph H U).induce c₀.supp).card_edgeFinset_le_card_choose_two
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hnc6] at hch
      have : Nat.choose 6 2 = 15 := by decide
      omega
    obtain ⟨U', hU', hdisj, hle⟩ := comp_finset G C hC U c₀
    exact ⟨U', hU'.trans hn7, hdisj,
      le_trans (by omega : 16 ≤ ((delGraph H U).induce c₀.supp).edgeFinset.card) hle⟩
  · have he0 : 24 ≤ ((delGraph H U).induce c₀.supp).edgeFinset.card := by omega
    rcases (by omega : c₀.supp.ncard = 8 ∨ c₀.supp.ncard = 9) with h8 | h9
    · exact absurd (l8_23 ((delGraph H U).induce c₀.supp) (hc₀_card.trans h8) (by omega)) hc_free
    · obtain ⟨-, K, hK, hcl⟩ := lemmaB ((delGraph H U).induce c₀.supp) (hc₀_card.trans h9) he0 hc_free
      obtain ⟨U', hU', hdisj, h21⟩ := comp_clique7 G C hC U c₀ K hK hcl
      exact ⟨U', hU', hdisj, by omega⟩

/-- `T = 3`, `e(H - U) ≥ 16`: a 7-set `K` avoiding `U` carrying all of `e(H - U)` (`≥ 16`). -/
theorem exists_dense7_comp_of_t3_ge_16' {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (hT3 : compHalfSum (edgeInducedGraph G C hC) U = 3)
    (h16 : 16 ≤ (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card) :
    ∃ U' : Finset V, U'.card = 7 ∧ Disjoint U' U ∧
      (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card ≤
        (C.filter (p := fun e => ∀ v ∈ e, v ∈ U')).card := by
  let H := edgeInducedGraph G C hC
  replace hT3 : compHalfSum H U = 3 := hT3
  replace h16 : 16 ≤ (delGraph H U).edgeFinset.card := h16
  have hc0_ex : ∃ c₀ : (delGraph H U).ConnectedComponent, 3 ≤ c₀.supp.ncard / 2 := by
    by_contra hnone
    simp only [not_exists] at hnone
    have hle5 : ∑ c : (delGraph H U).ConnectedComponent,
          ((delGraph H U).induce c.supp).edgeFinset.card ≤ 15 := by
      calc ∑ c : (delGraph H U).ConnectedComponent, ((delGraph H U).induce c.supp).edgeFinset.card
          ≤ ∑ c : (delGraph H U).ConnectedComponent, (c.supp.ncard / 2) * 5 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have ht2 : c.supp.ncard / 2 ≤ 2 := by have := hnone c; omega
            exact le_trans (comp_triv H U c) (Nat.mul_le_mul_left _ (by omega))
        _ = (∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard / 2) * 5 := by rw [← Finset.sum_mul]
        _ = 15 := by change compHalfSum H U * 5 = 15; rw [hT3]
    rw [card_edgeFinset_delGraph_eq_sum_components] at h16
    omega
  obtain ⟨c₀, hc₀_ge⟩ := hc0_ex
  have hsplitT := Finset.add_sum_erase Finset.univ
    (fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2) (Finset.mem_univ c₀)
  change c₀.supp.ncard / 2 + ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 = compHalfSum H U
    at hsplitT
  have hc₀_eq : c₀.supp.ncard / 2 = 3 := by omega
  have hrest_zero : ∀ c ∈ Finset.univ.erase c₀,
      ((delGraph H U).induce c.supp).edgeFinset.card = 0 := fun c hc => by
    have hsum0 : ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 = 0 := by omega
    have htc0 : c.supp.ncard / 2 = 0 := Finset.sum_eq_zero_iff.mp hsum0 c hc
    have hct := comp_triv H U c
    rw [htc0, Nat.zero_mul] at hct; omega
  have hsum_c₀ : (delGraph H U).edgeFinset.card =
      ((delGraph H U).induce c₀.supp).edgeFinset.card := by
    rw [card_edgeFinset_delGraph_eq_sum_components,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), Finset.sum_eq_zero hrest_zero, Nat.add_zero]
  have hc₀_card7 : c₀.supp.ncard = 7 := by
    by_contra hne7
    have hnc6 : c₀.supp.ncard = 6 := by omega
    have hch := ((delGraph H U).induce c₀.supp).card_edgeFinset_le_card_choose_two
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hnc6] at hch
    have : Nat.choose 6 2 = 15 := by decide
    omega
  obtain ⟨U', hU', hdisj, hle⟩ := comp_finset G C hC U c₀
  exact ⟨U', hU'.trans hc₀_card7, hdisj, hsum_c₀ ▸ hle⟩

end ClassicalBridge11

/-- **Cells `T ≥ 4` at `Δ = 11`:** `|C| ≤ 56`. All but `(3,4)` by `11|U| + h_D11 T`; in
`(3,4)` with `|C| ≥ 57` we get `e(H - U) = 24`, a dense 7-set, and `cell_gen` gives
`|C| ≤ 24 + 21 + 11`. -/
theorem wall1_T_ge_4_d11 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hdeg : ∀ x : V, G.degree x ≤ 11)
    (U : Finset V) (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT : 4 ≤ compHalfSum (edgeInducedGraph G C hC.1) U) :
    C.card ≤ 56 := by
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U 11 (fun x _ => hdeg x)
  have h2 := card_delGraph_edges_le_hD11 G hC8 C hC.1 U (by omega)
  have hv : h_D11 4 = 24 ∧ h_D11 5 = 34 ∧ h_D11 6 = 42 ∧ h_D11 7 = 56 := ⟨rfl, rfl, rfl, rfl⟩
  by_cases h34 : U.card = 3 ∧ compHalfSum (edgeInducedGraph G C hC.1) U = 4
  · obtain ⟨hU3, hT4⟩ := h34
    rw [hT4] at h2
    by_contra hgt
    obtain ⟨K, hK, hKU, hCK⟩ :=
      exists_dense7_comp_of_t4_ge_24 G hC8 C hC.1 U hT4 (by omega)
    have hcell := (cell_gen G hC8 C hC hdeg U K hK hKU (by convert hCK)).1
    have havoid := K4D12.card_filter_avoid_le_delGraph G C hC.1 U
    omega
  rcases (by omega : compHalfSum (edgeInducedGraph G C hC.1) U = 4 ∨
      compHalfSum (edgeInducedGraph G C hC.1) U = 5 ∨ compHalfSum (edgeInducedGraph G C hC.1) U = 6 ∨
      compHalfSum (edgeInducedGraph G C hC.1) U = 7) with h | h | h | h <;>
    · rw [h] at h2 hUT; omega

open scoped Classical in
/-- **Cells `T = 3` at `Δ = 11`** given the sparse sub-cell: `|U| ≤ 3`: `33 + 21`; `|U| = 4`:
`e(H - U) ≤ 12` gives `44 + 12`; `e(H - U) ≥ 16` gives `21 + 28` (non-pendant) or `16 + 28 + 11`
(pendant); `13 ≤ e(H - U) ≤ 15` is `hsparse`. -/
theorem wall1_T_eq_3_d11 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hdeg : ∀ x : V, G.degree x ≤ 11)
    (U : Finset V) (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT3 : compHalfSum (edgeInducedGraph G C hC.1) U = 3)
    (hsparse : U.card = 4 → 13 ≤ (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card →
      (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ 15 → C.card ≤ 56) :
    C.card ≤ 56 := by
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U 11 (fun x _ => hdeg x)
  have h2 := card_delGraph_edges_le_hD11 G hC8 C hC.1 U (by omega)
  rw [hT3] at h2
  have hv3 : h_D11 3 = 21 := rfl
  by_cases hU3 : U.card ≤ 3
  · omega
  have hU4 : U.card = 4 := by omega
  by_cases hE12 : (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ 12
  · omega
  by_cases hE15 : (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ 15
  · exact hsparse hU4 (by omega) hE15
  obtain ⟨K, hK, hKU, hCK⟩ := exists_dense7_comp_of_t3_ge_16' G C hC.1 U hT3 (by omega)
  have hCK2 : (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤
      (C.filter fun e => ∀ v ∈ e, v ∈ K).card := by convert hCK
  have hCK' : 16 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ K).card := by omega
  have hcell := cell_gen G hC8 C hC hdeg U K hK hKU hCK'
  have havoid := K4D12.card_filter_avoid_le_delGraph G C hC.1 U
  rcases hcell with ⟨ha, hb | hb⟩
  · omega
  · have : (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ 16 := by
      have : (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤
          (C.filter fun e => ∀ v ∈ e, v ∈ K).card := hCK2
      omega
    omega

end
end K4D11
