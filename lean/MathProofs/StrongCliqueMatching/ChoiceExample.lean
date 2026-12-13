import MathProofs.StrongCliqueMatching.Transversals

/-!
# Why a single preselected maximum transversal does not suffice

The 12-vertex example in §3.2 of the corrected proof. At vertex 3, two maximum
transversals disagree on independence. The graph itself has a six-cycle.
-/

namespace CCKP43.ChoiceExample

open SimpleGraph

def M : Finset (Sym2 (Fin 12)) :=
  [s(0,1), s(2,3), s(4,5), s(6,7), s(8,9), s(10,11)].toFinset

def edges : Finset (Sym2 (Fin 12)) :=
  M ∪ [s(0,2), s(0,4), s(0,6), s(1,9), s(1,11), s(3,5), s(5,7), s(3,7), s(3,4),
       s(9,11), s(2,9), s(2,11), s(4,9), s(4,11), s(6,9), s(6,11)].toFinset

def graph : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ edges
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

local instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ edges))

private lemma matching : IsMatchingSet graph M := by
  constructor
  · intro e he
    simp only [M, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [SimpleGraph.mem_edgeSet] <;> decide
  · intro e he f hf
    simp only [M, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at he hf
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem strongMatching : M.card = 6 ∧ IsMatchingSet graph M ∧ IsStrongCliqueSet graph M := by
  refine ⟨by decide, matching, matching.1, ?_⟩
  intro e he f hf
  simp only [M, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at he hf
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold StrongAdj <;> decide

private lemma covered (u : Fin 12) : u ∈ MVerts M := by
  have h : ∀ u : Fin 12, ∃ v, s(u, v) ∈ M := by decide
  obtain ⟨v, hv⟩ := h u
  exact ((mate_eq_iff matching).mp hv).1

/-- A decidable characterization that avoids computing the choice of mate. -/
private theorem valid_iff (x : Fin 12) (W : Finset (Fin 12)) :
    IsTransversal graph M x W ↔
      (∀ u ∈ W, graph.Adj x u ∧ s(x, u) ∉ M) ∧ (∀ u ∈ W, ∀ v ∈ W, s(u, v) ∉ M) := by
  constructor
  · intro h
    constructor
    · intro u hu
      obtain ⟨hmem, hadj⟩ := h.1 u hu
      exact ⟨hadj, fun he => ((mem_MVerts_erase_iff matching (covered x)).mp hmem).2.2
        ((mate_eq_iff matching).mp he).2.symm⟩
    · intro u hu v hv he
      have hm := ((mate_eq_iff matching).mp he).2
      have heq := (same_edge_iff matching (covered v) (covered u)).mpr (.inr hm.symm)
      exact mate_ne matching (covered u) (hm.trans (h.2 v hv u hu heq))
  · rintro ⟨ha, hd⟩
    constructor
    · intro u hu
      obtain ⟨hadj, hne⟩ := ha u hu
      exact ⟨(mem_MVerts_erase_iff matching (covered x)).mpr
        ⟨covered u, hadj.ne.symm, fun h => hne ((mate_eq_iff matching).mpr ⟨covered x, h.symm⟩)⟩,
        hadj⟩
    · intro u hu v hv heq
      rcases (same_edge_iff matching (covered u) (covered v)).mp heq with h | h
      · exact h
      · exact (hd v hv u hu ((mate_eq_iff matching).mpr ⟨covered v, h.symm⟩)).elim

theorem atZero :
    IsTransversal graph M 0 {2, 4, 6} ∧
    (∀ W, IsTransversal graph M 0 W → W ⊆ {2, 4, 6}) ∧
    graph.Adj 3 5 ∧ graph.Adj 5 7 ∧ graph.Adj 7 3 := by
  refine ⟨(valid_iff _ _).mpr (by decide), ?_, by decide, by decide, by decide⟩
  have h : ∀ u : Fin 12, graph.Adj 0 u → s(0, u) ∉ M → u ∈ ({2, 4, 6} : Finset _) := by decide
  intro W hw u hu
  obtain ⟨ha, hn⟩ := ((valid_iff _ _).mp hw).1 u hu
  exact h u ha hn

theorem atThree :
    (∀ W, IsTransversal graph M 3 W → W.card ≤ 2) ∧
    IsTransversal graph M 3 {4, 7} ∧ IsTransversal graph M 3 {5, 7} ∧
    ({4, 7} : Finset (Fin 12)).card = 2 ∧ ({5, 7} : Finset (Fin 12)).card = 2 ∧
    ¬graph.Adj 4 7 ∧ graph.Adj 5 7 := by
  refine ⟨?_, (valid_iff _ _).mpr (by decide), (valid_iff _ _).mpr (by decide),
    by decide, by decide, by decide, by decide⟩
  intro W hw
  obtain ⟨ha, hd⟩ := (valid_iff _ _).mp hw
  have h : ∀ u : Fin 12, graph.Adj 3 u → s(3, u) ∉ M → u = 4 ∨ u = 5 ∨ u = 7 := by decide
  by_cases h4 : 4 ∈ W
  · have h5 : 5 ∉ W := fun h5 => hd 4 h4 5 h5 (by decide)
    have hs : W ⊆ {4, 7} := by
      intro u hu
      rcases h u (ha u hu).1 (ha u hu).2 with rfl | rfl | rfl
      · decide
      · contradiction
      · decide
    exact (Finset.card_le_card hs).trans (by decide)
  · have hs : W ⊆ {5, 7} := by
      intro u hu
      rcases h u (ha u hu).1 (ha u hu).2 with rfl | rfl | rfl
      · contradiction
      · decide
      · decide
    exact (Finset.card_le_card hs).trans (by decide)

end CCKP43.ChoiceExample
