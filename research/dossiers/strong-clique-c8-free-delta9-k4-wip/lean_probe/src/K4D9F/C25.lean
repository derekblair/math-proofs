module

public import K4D9F.C25a
public import K4D9B.B379

/-!
K4D9F.C25 — cell (2,5) at Δ = 9, reduction to the one-component case (DESIGN_REST_NEON §10(b); native, Neon review
pending). With |U| = 2 and T = 5, `|C| ≥ 43` forces `e(H − U) ≥ 25`. Component profiles:
* `[4,1]`: `e_A ≤ 22` (`le22_8`, `B379.le22_9`) forces `e_A = 22` and B a triangle. |A| = 8: `dense8` gives a 7-set with ≥ 17 C-edges (K5 − e); |A| = 9: Bank9 rep
  379 contains K5 (K4D9B.B379). Either way `k5m_k3` kills it.
* `[3,2]`: `comp32` (K4D9F.C25a).
* all other profiles without a `t = 5` component: `arith25` gives `e ≤ 24`.
The single-component profile `[5]` is the hypothesis `h5` of `openCell9_25_of` (discharged in K4D9F.C25fin).
-/

@[expose] public section
namespace K4D9F.C25
open scoped Classical
open SimpleGraph KGen K4D10M K4D10F K4D9M.LadSC K4D9F.C16

variable {V : Type*} [Fintype V]

/-- an 8-set has ≤ 22 C-edges (7-sparsity + handshake: `6 e ≤ 8 · 17`) -/
theorem le22_8 (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC1 : ∀ e ∈ C, e ∈ G.edgeSet)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) (A : Finset V) (hA : A.card = 8) :
    (inK C A).card ≤ 22 := by
  have hpc := K4D10F.pc_le_two G C hC1 A
  rw [pc_sum] at hpc
  have hle : ∑ _v ∈ A, (inK C A).card ≤ ∑ v ∈ A, (17 + (A.filter ((edgeInducedGraph G C hC1).Adj v)).card) :=
    Finset.sum_le_sum fun v hv => by
      have := inK_le_erase' C (edgeInducedGraph G C hC1) (fun _ _ => Iff.rfl) A v
      have := hsp (A.erase v) (by rw [Finset.card_erase_of_mem hv, hA])
      omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hA] at hle
  omega

theorem comp41 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (c c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) (hne : c ≠ c')
    (h4 : c.supp.ncard / 2 = 4) (h1 : c'.supp.ncard / 2 = 1) :
    ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card +
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c'.supp).edgeFinset.card ≤ 24 := by
  by_contra hlt
  push Not at hlt
  have hb := K4D9F.C07.comp_bound_sc G hC8 C hC U hsp c (by omega)
  have hb' := K4D9F.C07.comp_bound_sc G hC8 C hC U hsp c' (by omega)
  rw [h4] at hb
  rw [h1] at hb'
  have hd4 : hDsc 4 = 23 := rfl
  have hd1 : hDsc 1 = 3 := rfl
  have hch' := comp_choose G C hC U c'
  have hS' := cset_card G C hC U c'
  have hS := cset_card G C hC U c
  have hin := comp_le_inK G C hC U c
  have h22 : ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ 22 := by
    rcases (by omega : c.supp.ncard = 8 ∨ c.supp.ncard = 9) with h | h
    · exact hin.trans (le22_8 G C hC.1 hsp _ (hS.trans h))
    · exact hin.trans (K4D9B.B379.le22_9 G hC8 C hC hsp _ (hS.trans h))
  have hK3 : K4D9R.K3Hyp (edgeInducedGraph G C hC.1) (cset G C hC U c') := by
    rcases (by omega : c'.supp.ncard = 2 ∨ c'.supp.ncard = 3) with h | h
    · rw [h] at hch'
      have : Nat.choose 2 2 = 1 := rfl
      omega
    · have := comp_eIn G C hC U c'
      exact Or.inl ⟨hS'.trans h, by omega⟩
  have hd := cset_disj G C hC U c c' hne
  rcases (by omega : c.supp.ncard = 8 ∨ c.supp.ncard = 9) with h | h
  · obtain ⟨v, hv, h17⟩ := dense8 G C hC.1 hsp _ (hS.trans h) (by omega)
    have hc7 : ((cset G C hC U c).erase v).card = 7 := by rw [Finset.card_erase_of_mem hv, hS, h]
    have := inK_le_eIn G C hC.1 ((cset G C hC U c).erase v)
    exact K4D9R.no_k5m_k3 (K4D10G.Cell43.sc_of G C hC) (K4D10G.Cell43.free_of G hC8) _ _
      (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd) (Or.inr (Or.inr ⟨hc7, by omega⟩)) hK3
  · exact K4D9B.B379.k5_9 G hC8 C hC hsp _ (hS.trans h) (by omega) _ hd hK3

theorem ext_le25 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 5)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) :
    (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ 24 ∨
      ∃ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 = 5 := by
  have hTs : ∑ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 =
      compHalfSum (edgeInducedGraph G C hC.1) U := rfl
  rw [hT] at hTs
  have hA : ∀ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 ≤ 4 →
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ hDsc (c.supp.ncard / 2) :=
    fun c h4 => K4D9F.C07.comp_bound_sc G hC8 C hC U hsp c (by omega)
  have hP : ∀ c c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c ≠ c' →
      c.supp.ncard / 2 = 4 → c'.supp.ncard / 2 = 1 →
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card +
        ((delGraph (edgeInducedGraph G C hC.1) U).induce c'.supp).edgeFinset.card ≤ 24 :=
    fun c c' hne h h' => comp41 G hC8 C hC U hsp c c' hne h h'
  have hQ : ∀ c c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c ≠ c' →
      c.supp.ncard / 2 = 3 → c'.supp.ncard / 2 = 2 →
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card +
        ((delGraph (edgeInducedGraph G C hC.1) U).induce c'.supp).edgeFinset.card ≤ 24 :=
    fun c c' hne h h' => comp32 G hC8 C hC U hsp c c' hne h h'
  have h2 := arith25 Finset.univ (fun c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent => c.supp.ncard / 2)
    (fun c => ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card) hTs
    (fun c _ h => hA c h) (fun c _ c' _ hne h h' => hP c c' hne h h') (fun c _ c' _ hne h h' => hQ c c' hne h h')
  have h1 := card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC.1) U
  rcases h2 with h2 | ⟨c, -, hc⟩
  · left; omega
  · exact Or.inr ⟨c, hc⟩

end K4D9F.C25

namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **cell (2,5) at Δ = 9**, given the single-component case `[5]` (`h5`; K4D9F.C25fin) -/
theorem openCell9_25_of (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (h5 : ∀ U : Finset V, U.card = 2 → compHalfSum (edgeInducedGraph G C hC.1) U = 5 →
      (∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) →
      ∀ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 = 5 → C.card ≤ 42) :
    OpenCell9 G C hC 2 5 := by
  intro U hU hT hsp _
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U 9 (fun x _ => hdeg x)
  rcases K4D9F.C25.ext_le25 G hC8 C hC U hT (fun K hK => by convert hsp K hK) with h2 | ⟨c, hc⟩
  · rw [hU] at h1
    omega
  · exact h5 U hU hT (fun K hK => by convert hsp K hK) c hc

end K4D9F
end
