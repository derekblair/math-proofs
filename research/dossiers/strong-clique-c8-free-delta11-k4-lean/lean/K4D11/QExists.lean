module

public import K4D11.Wall1_D11

/-!
  `K4D11.QExists`: the 5-set `Q` of the cell `(5, T ≤ 2)` (`PROOF_K4D11.md` §9): `T ≤ 2` and
  `e(H - U) ≥ 8` force a component of `H - U` with `t = 2` carrying all `≥ 8` edges; it has
  `5` vertices (a 4-vertex component has `≤ 6` edges). Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

section ClassicalQ

open scoped Classical

theorem exists_Q {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hT : compHalfSum (edgeInducedGraph G C hC) U ≤ 2)
    (h8 : 8 ≤ (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card) :
    ∃ Q : Finset V, Q.card = 5 ∧ Disjoint Q U ∧
      8 ≤ (C.filter (p := fun e => ∀ v ∈ e, v ∈ Q)).card := by
  let H := edgeInducedGraph G C hC
  replace hT : compHalfSum H U ≤ 2 := hT
  replace h8 : 8 ≤ (delGraph H U).edgeFinset.card := h8
  have hc0_ex : ∃ c₀ : (delGraph H U).ConnectedComponent, 2 ≤ c₀.supp.ncard / 2 := by
    by_contra hnone
    simp only [not_exists] at hnone
    have hle : ∑ c : (delGraph H U).ConnectedComponent,
          ((delGraph H U).induce c.supp).edgeFinset.card ≤ 6 := by
      calc ∑ c : (delGraph H U).ConnectedComponent, ((delGraph H U).induce c.supp).edgeFinset.card
          ≤ ∑ c : (delGraph H U).ConnectedComponent, (c.supp.ncard / 2) * 3 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have ht1 : c.supp.ncard / 2 ≤ 1 := by have := hnone c; omega
            have htr := comp_triv H U c
            rcases (by omega : c.supp.ncard / 2 = 0 ∨ c.supp.ncard / 2 = 1) with h | h <;>
              · rw [h] at htr ⊢; omega
        _ = (∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard / 2) * 3 := by
            rw [← Finset.sum_mul]
        _ ≤ 6 := by change compHalfSum H U * 3 ≤ 6; omega
    rw [card_edgeFinset_delGraph_eq_sum_components] at h8
    omega
  obtain ⟨c₀, hc₀_ge⟩ := hc0_ex
  have hsplitT := Finset.add_sum_erase Finset.univ
    (fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2) (Finset.mem_univ c₀)
  change c₀.supp.ncard / 2 + ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 = compHalfSum H U
    at hsplitT
  have hsplitE : (delGraph H U).edgeFinset.card = ((delGraph H U).induce c₀.supp).edgeFinset.card +
      ∑ c ∈ Finset.univ.erase c₀, ((delGraph H U).induce c.supp).edgeFinset.card := by
    rw [card_edgeFinset_delGraph_eq_sum_components, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  have hrest : ∑ c ∈ Finset.univ.erase c₀, ((delGraph H U).induce c.supp).edgeFinset.card = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have hle1 : c.supp.ncard / 2 ≤ ∑ c' ∈ Finset.univ.erase c₀, c'.supp.ncard / 2 :=
      Finset.single_le_sum (f := fun c' : (delGraph H U).ConnectedComponent => c'.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) hc
    have ht0 : c.supp.ncard / 2 = 0 := by omega
    have htr := comp_triv H U c
    rw [ht0] at htr
    omega
  have he0 : 8 ≤ ((delGraph H U).induce c₀.supp).edgeFinset.card := by omega
  have hn5 : c₀.supp.ncard = 5 := by
    by_contra hne5
    have hnc4 : c₀.supp.ncard = 4 := by omega
    have hch := ((delGraph H U).induce c₀.supp).card_edgeFinset_le_card_choose_two
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hnc4] at hch
    have : Nat.choose 4 2 = 6 := by decide
    omega
  obtain ⟨Q, hQ, hdisj, hle⟩ := comp_finset G C hC U c₀
  exact ⟨Q, hQ.trans hn5, hdisj, le_trans he0 hle⟩

end ClassicalQ

end
end K4D11
