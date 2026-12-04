module

public import K4D9F.MainC
public import K4D9M.LadSC
import K4D9S.SCCBridge

/-!
K4D9F.C07 — cell (0,7) at Δ = 9 (DESIGN_REST_NEON §4; native, Neon review pending). With U = ∅ and T = 7 every component
of the strong-clique graph H = edgeInducedGraph G C has ≤ 15 vertices; H has no cycle of length 8 (G is C8-free) or 9…15
(SCCyc, K4D9S.SCC.sc_no_cyc), so the extended ladder K4D9M.LadSC bounds each component by hDsc(⌊n/2⌋) with
hDsc 7 = 42, and superadditivity gives |C| ≤ e(H − ∅) ≤ hDsc 7 = 42. Private import of SCCBridge.
-/

@[expose] public section
namespace K4D9F.C07
open scoped Classical
open SimpleGraph KGen K4D10M K4D10F K4D10G.Cell43 K4D9M.LadSC

variable {V : Type*} [Fintype V]

theorem comp_bound_sc (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) (h15 : c.supp.ncard ≤ 15) :
    ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ hDsc (c.supp.ncard / 2) := by
  set J := (delGraph (edgeInducedGraph G C hC.1) U).induce c.supp with hJ
  have hcard : Fintype.card c.supp = c.supp.ncard := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  let f : c.supp → V := fun x => x.1.1
  have hf : Function.Injective f := fun x y h => Subtype.ext (Subtype.ext h)
  have hadjC : ∀ a b : c.supp, J.Adj a b → s(f a, f b) ∈ C := fun a b h =>
    (del_adj G C hC.1 U).1 (by simpa [hJ] using h)
  have hJH : J ⊑ edgeInducedGraph G C hC.1 := ⟨⟨⟨f, fun {a b} hab => hadjC a b hab⟩, hf⟩⟩
  have hfreeG := free_of G hC8
  have hnoc : ∀ L, 8 ≤ L → L ≤ 15 → ¬ cycleGraph L ⊑ J := by
    intro L h8 h15' h
    rcases Nat.lt_or_ge L 9 with hL | hL
    · have : L = 8 := by omega
      subst this
      exact hfreeG ((h.trans hJH).trans ⟨⟨⟨id, fun {a b} hab => edgeInducedGraph_le G C hC.1 hab⟩,
        Function.injective_id⟩⟩)
    · exact K4D9S.SCC.sc_no_cyc G _ (sc_of G C hC) hfreeG L hL h15' (h.trans hJH)
  have hd7 : ∀ T : Finset c.supp, T.card = 7 → (J.induce (T : Set c.supp)).edgeFinset.card ≤ 17 := by
    intro T hT
    have h1 := Lad.pc_induce J T
    have h2 := pc_map J (edgeInducedGraph G C hC.1) f hf (fun a b h => hadjC a b h) T
    have h3 := pc_le_two G C hC.1 (T.image f)
    have h4 := hsp (T.image f) (by rw [Finset.card_image_of_injective _ hf, hT])
    omega
  have := comp_edges_le_sc J (by rw [hcard]; exact h15) hnoc hd7
  rwa [hcard] at this

theorem sum_hDsc_le {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) (h : ∑ c ∈ s, g c ≤ 7) :
    ∑ c ∈ s, hDsc (g c) ≤ hDsc (∑ c ∈ s, g c) := by
  induction s using Finset.induction_on with
  | empty => simp [hDsc]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (hDsc_superadd h)

theorem ext_le_sc (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) :
    (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ hDsc (compHalfSum (edgeInducedGraph G C hC.1) U) := by
  have hTs : ∑ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 =
      compHalfSum (edgeInducedGraph G C hC.1) U := rfl
  have hcb : ∀ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent,
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ hDsc (c.supp.ncard / 2) := by
    intro c
    have hs := Finset.single_le_sum (f := fun c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent =>
      c'.supp.ncard / 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    have hs' : c.supp.ncard / 2 ≤ 7 := le_trans hs (hTs ▸ hT)
    exact comp_bound_sc G hC8 C hC U hsp c (by omega)
  have h1 := card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC.1) U
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun c _ => hcb c
  have h3 := sum_hDsc_le Finset.univ (fun c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent =>
    c.supp.ncard / 2) (hTs ▸ hT)
  rw [hTs] at h3
  omega

end K4D9F.C07

namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **cell (0,7) at Δ = 9** -/
theorem openCell9_07 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) : OpenCell9 G C hC 0 7 := by
  intro U hU hT hsp _
  have hU0 : U = ∅ := Finset.card_eq_zero.1 hU
  subst hU0
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 ∅ 9 (fun x hx => absurd hx (Finset.notMem_empty x))
  have h2 := K4D9F.C07.ext_le_sc G hC8 C hC ∅ (by omega) (fun K hK => by convert hsp K hK)
  rw [hT] at h2
  simp only [Finset.card_empty, zero_mul, zero_add] at h1
  have : K4D9M.LadSC.hDsc 7 = 42 := rfl
  omega

end K4D9F
end
