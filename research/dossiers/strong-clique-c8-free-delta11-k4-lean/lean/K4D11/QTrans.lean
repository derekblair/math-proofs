module

public import K4D11.QFin

/-!
  `K4D11.QTrans`: the Q-path facts of Lemma Q (`PROOF_K4D11.md` §9) transported from the `Fin 5`
  normal forms (`qp3_fin5`, `qp4_fin5`, `qh_fin5`) to any 5-vertex graph with `≥ 8` edges, and the
  independence fact (no 3 pairwise non-adjacent vertices). Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

set_option linter.unusedSectionVars false

lemma equiv_step5 {W : Type*} [DecidableEq W] (e : W ≃ Fin 5) (x : W) (k : Fin 5) :
    ∃ e' : W ≃ Fin 5, e' x = k ∧ ∀ y, e y ≠ k → e y ≠ e x → e' y = e y := by
  refine ⟨e.trans (Equiv.swap (e x) k), by simp, fun y h1 h2 => ?_⟩
  simp only [Equiv.trans_apply]
  exact Equiv.swap_apply_of_ne_of_ne h2 h1

abbrev pull5 {W : Type*} (J : SimpleGraph W) (e : W ≃ Fin 5) : SimpleGraph (Fin 5) :=
  J.comap e.symm

instance pull5Dec {W : Type*} (J : SimpleGraph W) [DecidableRel J.Adj] (e : W ≃ Fin 5) :
    DecidableRel (pull5 J e).Adj :=
  fun i j => inferInstanceAs (Decidable (J.Adj (e.symm i) (e.symm j)))

lemma pull5_card {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (e : W ≃ Fin 5) :
    (pull5 J e).edgeFinset.card = J.edgeFinset.card := by
  have := (SimpleGraph.Iso.comap e.symm J).card_edgeFinset_eq
  convert this

lemma pull5_path {W : Type*} (J : SimpleGraph W) (e : W ≃ Fin 5) {P : List (Fin 5)}
    {n : ℕ} {i j : Fin 5} (hlen : P.length = n) (hnd : P.Nodup) (hch : P.IsChain (pull5 J e).Adj)
    (hhd : P.head? = some i) (hlast : P.getLast? = some j) :
    (P.map e.symm).length = n ∧ (P.map e.symm).Nodup ∧ (P.map e.symm).IsChain J.Adj ∧
      (P.map e.symm).head? = some (e.symm i) ∧ (P.map e.symm).getLast? = some (e.symm j) := by
  refine ⟨by simp [hlen], hnd.map e.symm.injective, ?_, ?_, ?_⟩
  · rw [List.isChain_map]; exact hch
  · rw [List.head?_map, hhd]; rfl
  · rw [List.getLast?_map, hlast]; rfl

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- An equivalence `W ≃ Fin 5` sending `a ↦ 0`, `b ↦ 1`. -/
lemma equiv01 (hn : Fintype.card W = 5) {a b : W} (hab : a ≠ b) :
    ∃ e : W ≃ Fin 5, e a = 0 ∧ e b = 1 := by
  obtain ⟨e1, h1a, -⟩ := equiv_step5 (Fintype.equivFinOfCardEq hn) a 0
  obtain ⟨e, heb, h2⟩ := equiv_step5 e1 b 1
  exact ⟨e, by rw [h2 a (by rw [h1a]; decide) (fun h => hab (e1.injective h)), h1a], heb⟩

/-- An equivalence `W ≃ Fin 5` sending `a ↦ 0`, `b ↦ 1`, `c ↦ 2`. -/
lemma equiv012 (hn : Fintype.card W = 5) {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : W ≃ Fin 5, e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  obtain ⟨e2, h2a, h2b⟩ := equiv01 hn hab
  obtain ⟨e, hec, h3⟩ := equiv_step5 e2 c 2
  refine ⟨e, ?_, ?_, hec⟩
  · rw [h3 a (by rw [h2a]; decide) (fun h => hac (e2.injective h)), h2a]
  · rw [h3 b (by rw [h2b]; decide) (fun h => hbc (e2.injective h)), h2b]

/-- `(P3)`/`(P4)`: a path with `n ∈ {3, 4}` vertices between any two distinct vertices. -/
theorem qpath (J : SimpleGraph W) [DecidableRel J.Adj] (hn : Fintype.card W = 5)
    (hE : 8 ≤ J.edgeFinset.card) {a b : W} (hab : a ≠ b) (k : ℕ) (hk : k = 3 ∨ k = 4) :
    ∃ P : List W, P.length = k ∧ P.Nodup ∧ P.IsChain J.Adj ∧
      P.head? = some a ∧ P.getLast? = some b := by
  obtain ⟨e, hea, heb⟩ := equiv01 hn hab
  have hsa : e.symm 0 = a := by rw [← hea]; simp
  have hsb : e.symm 1 = b := by rw [← heb]; simp
  have hE' : 8 ≤ (pull5 J e).edgeFinset.card := by rw [pull5_card]; exact hE
  rcases hk with rfl | rfl
  · obtain ⟨P, hlen, hnd, hch, hhd, hlast⟩ := qp3_fin5 (pull5 J e) hE'
    obtain ⟨h1, h2, h3, h4, h5⟩ := pull5_path J e hlen hnd hch hhd hlast
    exact ⟨P.map e.symm, h1, h2, h3, hsa ▸ h4, hsb ▸ h5⟩
  · obtain ⟨P, hlen, hnd, hch, hhd, hlast⟩ := qp4_fin5 (pull5 J e) hE'
    obtain ⟨h1, h2, h3, h4, h5⟩ := pull5_path J e hlen hnd hch hhd hlast
    exact ⟨P.map e.symm, h1, h2, h3, hsa ▸ h4, hsb ▸ h5⟩

/-- `(PH)`: from `a`, a Hamilton path ends at `b1` or at `b2` (distinct `a, b1, b2`). -/
theorem qham (J : SimpleGraph W) [DecidableRel J.Adj] (hn : Fintype.card W = 5)
    (hE : 8 ≤ J.edgeFinset.card) {a b1 b2 : W} (h1 : a ≠ b1) (h2 : a ≠ b2) (h12 : b1 ≠ b2) :
    ∃ b, (b = b1 ∨ b = b2) ∧ ∃ P : List W, P.length = 5 ∧ P.Nodup ∧ P.IsChain J.Adj ∧
      P.head? = some a ∧ P.getLast? = some b := by
  obtain ⟨e, hea, heb1, heb2⟩ := equiv012 hn h1 h2 h12
  have hsa : e.symm 0 = a := by rw [← hea]; simp
  have hs1 : e.symm 1 = b1 := by rw [← heb1]; simp
  have hs2 : e.symm 2 = b2 := by rw [← heb2]; simp
  have hE' : 8 ≤ (pull5 J e).edgeFinset.card := by rw [pull5_card]; exact hE
  rcases qh_fin5 (pull5 J e) hE' with ⟨P, hlen, hnd, hch, hhd, hlast⟩ | ⟨P, hlen, hnd, hch, hhd, hlast⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := pull5_path J e hlen hnd hch hhd hlast
    exact ⟨b1, Or.inl rfl, P.map e.symm, g1, g2, g3, hsa ▸ g4, hs1 ▸ g5⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := pull5_path J e hlen hnd hch hhd hlast
    exact ⟨b2, Or.inr rfl, P.map e.symm, g1, g2, g3, hsa ▸ g4, hs2 ▸ g5⟩

/-- No three pairwise non-adjacent vertices in a 5-vertex graph with `≥ 8` edges. -/
theorem indep3 (J : SimpleGraph W) [DecidableRel J.Adj] (hn : Fintype.card W = 5)
    (hE : 8 ≤ J.edgeFinset.card) {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (n1 : ¬ J.Adj a b) (n2 : ¬ J.Adj a c) (n3 : ¬ J.Adj b c) : False := by
  obtain ⟨e, hea, heb, hec⟩ := equiv012 hn hab hac hbc
  have hsa : e.symm 0 = a := by rw [← hea]; simp
  have hsb : e.symm 1 = b := by rw [← heb]; simp
  have hsc : e.symm 2 = c := by rw [← hec]; simp
  have hE' : 8 ≤ (pull5 J e).edgeFinset.card := by rw [pull5_card]; exact hE
  refine miss3 (pull5 J e) 0 1 0 2 1 2 (by decide) ?_ ?_ ?_ hE'
  · change ¬ J.Adj (e.symm 0) (e.symm 1); rw [hsa, hsb]; exact n1
  · change ¬ J.Adj (e.symm 0) (e.symm 2); rw [hsa, hsc]; exact n2
  · change ¬ J.Adj (e.symm 1) (e.symm 2); rw [hsb, hsc]; exact n3

end
end K4D11
