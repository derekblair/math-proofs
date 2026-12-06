module

public import K4D10F.Frame

/-!
K4D10F.Acct — |C| + e(G[U]) ≤ Δ|U| + e(H − U). The three lemmas are copied from KGLow.No3T_Accounting
(Woodall dossier, same project), because that module is not in the K4D10 KGLow snapshot. native, Neon review pending.
-/

@[expose] public section
namespace K4D10F
open SimpleGraph KGen

section ClassicalBridge
open scoped Classical

private lemma sum_card_filter_mem {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) :
    ∑ e ∈ E, (S.filter (fun x => x ∈ e)).card =
    ∑ x ∈ S, (E.filter (fun e => x ∈ e)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma card_filter_mem_edgeFinset_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) (x : V) :
    (E.filter (fun e => x ∈ e)).card ≤ G.degree x := by
  have hsub : E.filter (fun e => x ∈ e) ⊆ (G.neighborFinset x).image (fun y => s(x, y)) := by
    intro e he
    obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he
    have heG : e ∈ G.edgeSet := (G.mem_edgeFinset).mp (hE heE)
    rcases e with ⟨a, b⟩
    have hadj : G.Adj a b := heG
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset x b).mpr hadj, rfl⟩
    · refine Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset x a).mpr hadj.symm, ?_⟩
      exact Sym2.eq_swap
  exact le_trans (Finset.card_le_card hsub) (Finset.card_image_le.trans (by simp))

private lemma card_filter_U_add_inducedEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ U, G.degree x ≤ Δ) :
    (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card + (inducedEdges G U).card ≤ U.card * Δ := by
  let E_G := G.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ U)
  let E_in := inducedEdges G U
  let E_cross := E_G.filter (fun e => ¬ ∀ v ∈ e, v ∈ U)
  have hsubC : C.filter (fun e => ∃ v ∈ e, v ∈ U) ⊆ E_G := by
    intro e he
    obtain ⟨heC, hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC e heC), hv⟩
  have hE_in_eq : E_in = E_G.filter (fun e => ∀ v ∈ e, v ∈ U) := by
    ext e
    simp only [E_in, inducedEdges, E_G, Finset.mem_filter]
    constructor
    · rintro ⟨he, hall⟩
      obtain ⟨a, b⟩ := e
      exact ⟨⟨he, ⟨a, Sym2.mem_mk_left a b, hall a (Sym2.mem_mk_left a b)⟩⟩, hall⟩
    · rintro ⟨⟨he, _⟩, hall⟩
      exact ⟨he, hall⟩
  have hpart : E_in.card + E_cross.card = E_G.card := by
    rw [hE_in_eq]
    exact Finset.card_filter_add_card_filter_not (s := E_G) (p := fun e => ∀ v ∈ e, v ∈ U)
  have hsum_in : 2 * E_in.card ≤ ∑ e ∈ E_in, (U.filter (fun x => x ∈ e)).card := by
    calc 2 * E_in.card = ∑ _e ∈ E_in, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ E_in, (U.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
        rcases e with ⟨a, b⟩
        have hadj : G.Adj a b := (G.mem_edgeFinset).mp heG
        have hne : a ≠ b := G.ne_of_adj hadj
        have haU : a ∈ U := hall a (Sym2.mem_mk_left a b)
        have hbU : b ∈ U := hall b (Sym2.mem_mk_right a b)
        have hsub2 : ({a, b} : Finset V) ⊆ U.filter (fun x => x ∈ s(a, b)) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨haU, Sym2.mem_mk_left _ _⟩
          · exact Finset.mem_filter.mpr ⟨hbU, Sym2.mem_mk_right _ _⟩
        exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub2
  have hsum_cross : E_cross.card ≤ ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card := by
    calc E_cross.card = ∑ _e ∈ E_cross, 1 := by simp
      _ ≤ ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heEG, _⟩ := Finset.mem_filter.mp he
        obtain ⟨_, v, hve, hvU⟩ := Finset.mem_filter.mp heEG
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvU, hve⟩⟩
  have hsum_G : ∑ e ∈ E_in, (U.filter (fun x => x ∈ e)).card +
      ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card =
      ∑ e ∈ E_G, (U.filter (fun x => x ∈ e)).card := by
    rw [hE_in_eq]
    exact Finset.sum_filter_add_sum_filter_not (s := E_G) (p := fun e => ∀ v ∈ e, v ∈ U)
      (f := fun e => (U.filter (fun x => x ∈ e)).card)
  have hdeg : ∑ e ∈ E_G, (U.filter (fun x => x ∈ e)).card ≤ U.card * Δ := by
    rw [sum_card_filter_mem]
    calc ∑ x ∈ U, (E_G.filter (fun e => x ∈ e)).card
        ≤ ∑ x ∈ U, G.degree x :=
          Finset.sum_le_sum fun x _ =>
            card_filter_mem_edgeFinset_le_degree G E_G (Finset.filter_subset _ _) x
      _ ≤ ∑ _x ∈ U, Δ := Finset.sum_le_sum fun x hx => hΔ x hx
      _ = U.card * Δ := by simp
  have hleC := Finset.card_le_card hsubC
  change (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card + E_in.card ≤ U.card * Δ
  omega

/-- Public `E6` double-counting + exterior `delGraph` bound for any exterior edge bound. -/
theorem card_edgeFinset_add_inducedEdges_le_delGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ U, G.degree x ≤ Δ) :
    C.card + (inducedEdges G U).card ≤
      U.card * Δ + (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card := by
  let H := edgeInducedGraph G C hC
  have hpart : (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card +
      (C.filter (fun e => ∀ v ∈ e, v ∉ U)).card = C.card := by
    have hneg : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U) =
        C.filter (fun e => ∀ v ∈ e, v ∉ U) := by ext e; simp
    rw [← hneg]
    exact Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U)
  have h1 := card_filter_U_add_inducedEdges_le G C hC U Δ hΔ
  have hsub : C.filter (fun e => ∀ v ∈ e, v ∉ U) ⊆
      (delGraph H U).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have haU : a ∉ U := hall a (Sym2.mem_mk_left a b)
    have hbU : b ∉ U := hall b (Sym2.mem_mk_right a b)
    have heH : s(a, b) ∈ H.edgeFinset := by rw [edgeInducedGraph_edgeFinset]; exact heC
    have hadj : H.Adj a b := (H.mem_edgeFinset).mp heH
    have ha_del : a ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := by
      simp [SimpleGraph.Subgraph.deleteVerts, haU]
    have hb_del : b ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := by
      simp [SimpleGraph.Subgraph.deleteVerts, hbU]
    refine Finset.mem_image.mpr ⟨s(⟨a, ha_del⟩, ⟨b, hb_del⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    simpa [delGraph, SimpleGraph.Subgraph.deleteVerts] using ⟨haU, hbU, hadj⟩
  have h2 : (C.filter (fun e => ∀ v ∈ e, v ∉ U)).card ≤
      (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  omega

end ClassicalBridge

end K4D10F
end
