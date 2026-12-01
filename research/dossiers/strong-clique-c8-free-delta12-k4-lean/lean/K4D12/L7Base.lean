module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FinCases

/-!
  `K4D12.L7Base`: leaf helpers for the generated Lemma 7A case trees on `Fin 7`
  (native, Neon review pending). `ch6`/`ch7` build explicit path chains, `miss6` closes a branch
  with six known non-edges against `16 ≤ |E(J)|`.
-/

namespace K4D12

open SimpleGraph

@[expose] public section

theorem ch6 {α : Type*} {R : α → α → Prop} {a b c d e f : α}
    (h1 : R a b) (h2 : R b c) (h3 : R c d) (h4 : R d e) (h5 : R e f) :
    List.IsChain R [a, b, c, d, e, f] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem ch7 {α : Type*} {R : α → α → Prop} {a b c d e f g : α}
    (h1 : R a b) (h2 : R b c) (h3 : R c d) (h4 : R d e) (h5 : R e f) (h6 : R f g) :
    List.IsChain R [a, b, c, d, e, f, g] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Six distinct known non-edges of a graph on `Fin 7` contradict `16 ≤ |E(J)|`. -/
theorem miss6 (J : SimpleGraph (Fin 7)) [DecidableRel J.Adj]
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Fin 7)
    (hd : [s(a1, b1), s(a2, b2), s(a3, b3), s(a4, b4), s(a5, b5), s(a6, b6)].Nodup ∧
      a1 ≠ b1 ∧ a2 ≠ b2 ∧ a3 ≠ b3 ∧ a4 ≠ b4 ∧ a5 ≠ b5 ∧ a6 ≠ b6)
    (h1 : ¬ J.Adj a1 b1) (h2 : ¬ J.Adj a2 b2) (h3 : ¬ J.Adj a3 b3)
    (h4 : ¬ J.Adj a4 b4) (h5 : ¬ J.Adj a5 b5) (h6 : ¬ J.Adj a6 b6) :
    ¬ 16 ≤ J.edgeFinset.card := by
  obtain ⟨hnd, d1, d2, d3, d4, d5, d6⟩ := hd
  let L : List (Sym2 (Fin 7)) := [s(a1, b1), s(a2, b2), s(a3, b3), s(a4, b4), s(a5, b5), s(a6, b6)]
  have hS : L.toFinset.card = 6 := List.toFinset_card_of_nodup hnd
  have hdisj : Disjoint J.edgeFinset L.toFinset := by
    rw [Finset.disjoint_left]
    intro e he hL
    rw [SimpleGraph.mem_edgeFinset] at he
    simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1 he
    · exact h2 he
    · exact h3 he
    · exact h4 he
    · exact h5 he
    · exact h6 he
  have hsub : J.edgeFinset ∪ L.toFinset ⊆ (⊤ : SimpleGraph (Fin 7)).edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono le_top he
    · simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [SimpleGraph.mem_edgeFinset]
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [SimpleGraph.mem_edgeSet] using ‹_›
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hS, SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hc
  simp only [Fintype.card_fin] at hc
  have : Nat.choose 7 2 = 21 := by decide
  omega

end
end K4D12
