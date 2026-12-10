module

public import K4D11.Acct
public import K4D11.LemmaQ
public import K4D11.Realize
public import K4D11.QExists

/-!
  `K4D11.Cell52`: the cell `|U| = 5`, `T ≤ 2` at `Δ = 11` (`PROOF_K4D11.md` §9). If `≤ 7` edges
  of `C` avoid `U`, Lemma W5. Otherwise `H - U` has a 5-vertex component `Q` with `≥ 8` edges of
  `C`, `|C avoiding U| ≤ 10`, so `Σ n_x ≥ 37 + |F|` with `n_x ≤ 7 + d_F(x)`; every `n_x ≥ 3`.
  If some `y ∈ U` has two `G`-neighbours in `U`, Lemma Q; else `G[U]` is a matching, at most one
  `n_x ≤ 5`, and four vertices with `n ≥ 6` span a 4-cycle of `F` closing a `C₈` through
  realizers. Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cell52_refute (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ 11) (hU : U.card = 5)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2) (hC_low : 57 ≤ C.card) : False := by
  have havoid := K4D12.card_filter_avoid_le_delGraph G C hC.1 U
  have hE := card_delGraph_edges_le_hD11 G hC8 C hC.1 U (by omega)
  have hh : h_D11 (compHalfSum (edgeInducedGraph G C hC.1) U) ≤ 10 := by
    rcases (by omega : compHalfSum (edgeInducedGraph G C hC.1) U = 0 ∨
        compHalfSum (edgeInducedGraph G C hC.1) U = 1 ∨
        compHalfSum (edgeInducedGraph G C hC.1) U = 2) with h | h | h <;> rw [h] <;> decide
  by_cases hout : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 7
  · exact w5_refute G hC8 C hC U hdeg hU hout hC_low
  push Not at hout
  obtain ⟨Q, hQ, hQU, hCQ⟩ := exists_Q G C hC.1 U hT (by omega)
  have hCQ' : 8 ≤ CinQ C Q := by convert hCQ
  -- accounting
  have hac := acct_raw G C hC.1 U
  have hIF := two_mul_inducedEdges_add_complEdges G U
  rw [hU] at hIF
  have hsumF := two_mul_complEdges_eq_sum_complDeg G U
  have hS : 37 + (complEdges G U).card ≤ ∑ x ∈ U, (extNbrs C U x).card := by omega
  have hrow : ∀ x ∈ U, (extNbrs C U x).card ≤ 7 + complDeg G U x := fun x hx => by
    have := n_eq G C hC.1 U hx (hdeg x hx); rw [hU] at this; omega
  have hG : ∑ x ∈ U, (7 + complDeg G U x) = 35 + 2 * (complEdges G U).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hU]
    omega
  have hF6 : ∀ x ∈ U, (complEdges G U).card ≤ complDeg G U x + 6 := fun x hx => by
    have hsplit := complEdges_le_complDeg_add G U hx
    have hIF' := two_mul_inducedEdges_add_complEdges G (U.erase x)
    rw [Finset.card_erase_of_mem hx, hU] at hIF'
    omega
  have hn3 : ∀ x ∈ U, 3 ≤ (extNbrs C U x).card := fun l hl => by
    by_contra hlt
    have hsp : ∑ x ∈ U, (extNbrs C U x).card + (7 + complDeg G U l) ≤
        ∑ x ∈ U, (7 + complDeg G U x) + (extNbrs C U l).card :=
      sum_le_special (fun x => (extNbrs C U x).card) (fun x => 7 + complDeg G U x) hrow hl
    have := hF6 l hl
    omega
  by_cases hA : ∃ y ∈ U, ∃ x ∈ U, ∃ z ∈ U, x ≠ z ∧ G.Adj y x ∧ G.Adj y z
  · obtain ⟨y, hy, x, hx, z, hz, hxz, hyx, hyz⟩ := hA
    exact lemmaQ hC8 hC hQ hQU hCQ' hx hy hz hxz hyx.symm hyz (hn3 x hx) (hn3 z hz)
  have hm : ∀ y ∈ U, ∀ x ∈ U, ∀ z ∈ U, G.Adj y x → G.Adj y z → x = z :=
    fun y hy x hx z hz h1 h2 => by
      by_contra hne; exact hA ⟨y, hy, x, hx, z, hz, hne, h1, h2⟩
  have hcd3 : ∀ x ∈ U, 3 ≤ complDeg G U x := fun x hx => by
    have h1 : degInU G U x ≤ 1 := by
      unfold degInU
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_inter.mp hb
      exact hm x hx a ha2 b hb2 ((G.mem_neighborFinset _ _).mp ha1)
        ((G.mem_neighborFinset _ _).mp hb1)
    have h2 := degInU_add_complDeg_eq G U hx
    rw [hU] at h2
    omega
  have hlow : (U.filter fun x => ¬ 6 ≤ (extNbrs C U x).card).card ≤ 1 :=
    Finset.card_le_one.mpr fun l1 h1 l2 h2 => by
      by_contra h12
      obtain ⟨h1U, h1n⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2U, h2n⟩ := Finset.mem_filter.mp h2
      have hsp : ∑ x ∈ U, (extNbrs C U x).card + (7 + complDeg G U l1) + (7 + complDeg G U l2) ≤
          ∑ x ∈ U, (7 + complDeg G U x) + (extNbrs C U l1).card + (extNbrs C U l2).card :=
        sum_le_special2 (fun x => (extNbrs C U x).card) (fun x => 7 + complDeg G U x) hrow
          h1U h2U h12
      have := hcd3 l1 h1U
      have := hcd3 l2 h2U
      omega
  have hhi : 4 ≤ (U.filter fun x => 6 ≤ (extNbrs C U x).card).card := by
    have : (U.filter fun x => 6 ≤ (extNbrs C U x).card).card +
        (U.filter fun x => ¬ 6 ≤ (extNbrs C U x).card).card = U.card :=
      Finset.card_filter_add_card_filter_not (s := U) (fun x => 6 ≤ (extNbrs C U x).card)
    omega
  obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega :
    0 < (U.filter fun x => 6 ≤ (extNbrs C U x).card).card)
  have h3 : 2 < ((U.filter fun x => 6 ≤ (extNbrs C U x).card).erase w1).card := by
    rw [Finset.card_erase_of_mem hw1]; omega
  obtain ⟨w2, hw2, w3, hw3, w4, hw4, h23, h24, h34⟩ := Finset.two_lt_card.mp h3
  obtain ⟨h21, hw2⟩ := Finset.mem_erase.mp hw2
  obtain ⟨h31, hw3⟩ := Finset.mem_erase.mp hw3
  obtain ⟨h41, hw4⟩ := Finset.mem_erase.mp hw4
  obtain ⟨hw1U, hn1⟩ := Finset.mem_filter.mp hw1
  obtain ⟨hw2U, hn2⟩ := Finset.mem_filter.mp hw2
  obtain ⟨hw3U, hn3'⟩ := Finset.mem_filter.mp hw3
  obtain ⟨hw4U, hn4⟩ := Finset.mem_filter.mp hw4
  exact c4_of_matching hC8 hC hm hw1U hw2U hw3U hw4U (Ne.symm h21) (Ne.symm h31) (Ne.symm h41)
    h23 h24 h34 hn1 hn2 hn3' hn4

end
end K4D11
