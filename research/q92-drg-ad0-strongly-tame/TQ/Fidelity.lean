import TQ.Main

/-! Explicit fidelity lemmas requested in review (Peter, R-D board _10):
(1) `Γ⁰` (defined by witness membership, before any matching) is all-or-empty on both sides;
(2) in the zero case `B¹` lives on both full outward layers and is `a_{d+1}`-regular;
(3) at the diameter both outward layers are empty. -/

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace TQ

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {b c a : ℕ → ℕ}

/-- (1) All-or-empty: with `a_d = 0`, either `Γ⁰` is the whole outward layer on both sides
(when `c_{d+1} > c_d`), or it is empty on both sides (when `c_{d+1} ≤ c_d`; `≤` rather than `=` because `c_{diameter+1}` is unconstrained). -/
theorem L0_all_or_empty (hG : IsDRG G b c a) (x y : V) (h0 : a (G.dist x y) = 0) :
    (c (G.dist x y) < c (G.dist x y + 1) ∧ L0 G y x = plus G y x ∧ L0 G x y = plus G x y) ∨
    (c (G.dist x y + 1) ≤ c (G.dist x y) ∧ L0 G y x = ∅ ∧ L0 G x y = ∅) := by
  have hyx : G.dist y x = G.dist x y := dist_comm
  have hS1 : star G x y = ∅ := star_eq_empty hG x y h0
  have hS2 : star G y x = ∅ := star_eq_empty hG y x (by rw [hyx]; exact h0)
  have mL0 : ∀ u, u ∈ L0 G y x ↔ u ∈ plus G y x ∧ ∃ w ∈ plus G x y, G.dist u w = G.dist x y := by
    intro u; simp only [L0, mem_filter, hyx]
  have mR0 : ∀ w, w ∈ L0 G x y ↔ w ∈ plus G x y ∧ ∃ u ∈ plus G y x, G.dist u w = G.dist x y := by
    intro w; simp only [L0, mem_filter, dist_comm (u := w)]
  by_cases hlt : c (G.dist x y) < c (G.dist x y + 1)
  · left
    refine ⟨hlt, ?_, ?_⟩
    · ext u; rw [mL0]
      refine ⟨fun h => h.1, fun hu => ⟨hu, ?_⟩⟩
      have := key0 hG hS1 hu
      obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < #{w ∈ plus G x y | G.dist u w = G.dist x y})
      exact ⟨w, (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
    · ext w; rw [mR0]
      refine ⟨fun h => h.1, fun hw => ⟨hw, ?_⟩⟩
      have := key0' hG hS2 hw
      obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < #{u ∈ plus G y x | G.dist u w = G.dist x y})
      exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
  · right
    refine ⟨by omega, ?_, ?_⟩
    · rw [eq_empty_iff_forall_notMem]; intro u hu
      obtain ⟨hu, w, hw, h⟩ := (mL0 u).1 hu
      have := key0 hG hS1 hu
      have h' : #{w ∈ plus G x y | G.dist u w = G.dist x y} = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at h'
      exact h' hw h
    · rw [eq_empty_iff_forall_notMem]; intro w hw
      obtain ⟨hw, u, hu, h⟩ := (mR0 w).1 hw
      have := key0' hG hS2 hw
      have h' : #{u ∈ plus G y x | G.dist u w = G.dist x y} = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at h'
      exact h' hu h

/-- (2) Zero case: `B¹` is on both full outward layers, and is `a_{d+1}`-regular there. -/
theorem B1_full_regular (hG : IsDRG G b c a) (x y : V) (h0 : a (G.dist x y) = 0)
    (hz : c (G.dist x y + 1) ≤ c (G.dist x y)) :
    plus G y x \ L0 G y x = plus G y x ∧ plus G x y \ L0 G x y = plus G x y ∧
    (∀ u ∈ plus G y x, #{w ∈ plus G x y | G.dist u w = G.dist x y + 1} = a (G.dist x y + 1)) ∧
    (∀ w ∈ plus G x y, #{u ∈ plus G y x | G.dist u w = G.dist x y + 1} = a (G.dist x y + 1)) := by
  have hyx : G.dist y x = G.dist x y := dist_comm
  have hS1 : star G x y = ∅ := star_eq_empty hG x y h0
  have hS2 : star G y x = ∅ := star_eq_empty hG y x (by rw [hyx]; exact h0)
  rcases L0_all_or_empty hG x y h0 with ⟨hlt, -, -⟩ | ⟨-, e1, e2⟩
  · omega
  · exact ⟨by rw [e1, sdiff_empty], by rw [e2, sdiff_empty],
      fun u hu => key1 hG hS1 hu, fun w hw => key1' hG hS2 hw⟩

/-- (3) Diameter: if `d(x,y)` is the diameter, both outward layers are empty. -/
theorem plus_empty_of_diameter (x y : V) (hdiam : ∀ u v : V, G.dist u v ≤ G.dist x y) :
    plus G y x = ∅ ∧ plus G x y = ∅ := by
  constructor
  · rw [plus, filter_eq_empty_iff]; intro u _ h
    have := hdiam u y; rw [dist_comm (u := y) (v := x)] at h; omega
  · rw [plus, filter_eq_empty_iff]; intro w _ h
    have := hdiam w x; omega

end TQ
