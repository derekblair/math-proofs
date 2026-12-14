import MathProofs.EvenCycleStrongClique.Construction
import MathProofs.StrongCliqueMatching.Basic
import Mathlib.Tactic.Ring

/-! # Counterexamples to Conjecture 7 of Cames van Batenburg, Kang and Pirot

Strong adjacency is measured in the line graph of the entire host graph.
The edge count below is exact, including at the next degree 2k−1. -/

namespace OneChordFamily

open CCKP43

variable {k d : ℕ}

theorem maxDegree_eq (hk : 2 ≤ k) (hkd : k ≤ d) :
    (graph k d (hk.trans hkd)).maxDegree = d := by
  let G := graph k d (hk.trans hkd)
  refine le_antisymm (G.maxDegree_le_of_forall_degree_le _ (degree_cap hk hkd)) ?_
  let i : Fin (k - 1) := ⟨0, by omega⟩
  exact (degree_of_B (hk.trans hkd) i).symm.le.trans (G.degree_le_maxDegree (B i))

/-- All edges, viewed as unordered pairs, form one strong clique. -/
theorem strong (k : ℕ) (hd : 2 ≤ d) :
    IsStrongCliqueSet (graph k d hd) (graph k d hd).edgeFinset := by
  refine ⟨fun _ he => SimpleGraph.mem_edgeFinset.mp he, ?_⟩
  rintro ⟨a, b⟩ hab ⟨c, e⟩ hce
  have l : (graph k d hd).Adj a b := SimpleGraph.mem_edgeFinset.mp hab
  have r : (graph k d hd).Adj c e := SimpleGraph.mem_edgeFinset.mp hce
  rcases all_edges_strong hd l r with h | h | h | h | h | h | h | h
  · exact ⟨a, c, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, .inl h⟩
  · exact ⟨a, e, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, .inl h⟩
  · exact ⟨b, c, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, .inl h⟩
  · exact ⟨b, e, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _, .inl h⟩
  · exact ⟨a, c, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, .inr h⟩
  · exact ⟨a, e, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, .inr h⟩
  · exact ⟨b, c, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, .inr h⟩
  · exact ⟨b, e, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _, .inr h⟩

theorem line_distance (k : ℕ) (hd : 2 ≤ d) (a b : (graph k d hd).edgeSet) :
    (graph k d hd).lineGraph.edist a b ≤ 2 :=
  (strongAdj_iff_lineGraph_edist_le_two _ a b).mp
    ((strong k hd).2 _ (SimpleGraph.mem_edgeFinset.mpr a.property)
      _ (SimpleGraph.mem_edgeFinset.mpr b.property))

theorem boundary_size (k : ℕ) (hk : 3 ≤ k) :
    let d := 2 * k - 2
    (graph k d (by dsimp [d]; omega)).edgeFinset.card = k * d - 1 ∧
    (graph k d (by dsimp [d]; omega)).edgeFinset.card =
      (2 * k - 1) * (d - k + 1) + (k - 2) := by
  dsimp
  rw [card_edges]
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 3 := ⟨k - 3, by omega⟩
  rw [show 2 * (t + 3) - 1 = 2 * t + 5 by omega,
      show 2 * (t + 3) - 2 = 2 * t + 4 by omega,
      show 2 * t + 4 - (t + 3) = t + 1 by omega,
      show t + 3 - 1 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega]
  constructor
  · have h : (t + 3) * (2 * t + 4) =
        (2 * t + 4) * (t + 2) + 1 + 2 * (t + 1) + 1 := by ring
    omega
  · ring

/-- At maximum degree 2k−2, every k ≥ 3 has a graph with kΔ−1 strong edges.
The displayed excess over the conjectured bound is exactly k−2. -/
theorem boundary_counterexample (k : ℕ) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.maxDegree = 2 * k - 2 ∧
      (¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 2 * k) ∧
      IsStrongCliqueSet G G.edgeFinset ∧
      (∀ e f : G.edgeSet, G.lineGraph.edist e f ≤ 2) ∧
      G.edgeFinset.card = k * G.maxDegree - 1 ∧
      G.edgeFinset.card = (2 * k - 1) * (G.maxDegree - k + 1) + (k - 2) ∧
      (2 * k - 1) * (G.maxDegree - k + 1) < G.edgeFinset.card := by
  let d := 2 * k - 2
  have hk' : 2 ≤ k := by omega
  have hkd : k ≤ d := by dsimp [d]; omega
  have hd := hk'.trans hkd
  refine ⟨Vert k d, inferInstance, graph k d hd, inferInstance, maxDegree_eq hk' hkd,
    no_cycle_two_mul k d hk' hd, strong k hd, line_distance k hd, ?_⟩
  rw [maxDegree_eq hk' hkd]
  obtain ⟨h₁, h₂⟩ := boundary_size k hk
  refine ⟨h₁, h₂, ?_⟩
  rw [h₂]
  exact Nat.lt_add_of_pos_right (by omega)

/-- Comparison in the natural numbers, written additively to avoid truncated differences.
The excess of the construction over the target is (k−2)(2k−1−d) in integers. -/
theorem comparison (hk : 3 ≤ k) (hkd : k ≤ d) :
    (graph k d (by omega)).edgeFinset.card + (k - 2) * d =
      (2 * k - 1) * (d - k + 1) + (k - 2) * (2 * k - 1) := by
  rw [card_edges]
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 3 := ⟨k - 3, by omega⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkd
  rw [show 2 * (t + 3) - 1 = 2 * t + 5 by omega,
      show t + 3 - 2 = t + 1 by omega,
      show t + 3 - 1 = t + 2 by omega, Nat.add_sub_cancel_left]
  ring

theorem at_next_degree (k : ℕ) (hk : 3 ≤ k) :
    (graph k (2 * k - 1) (by omega)).edgeFinset.card =
      (2 * k - 1) * ((2 * k - 1) - k + 1) :=
  Nat.add_right_cancel (comparison hk (show k ≤ 2 * k - 1 by omega))

theorem below_target (hk : 3 ≤ k) (hd : 2 * k ≤ d) :
    (graph k d (by omega)).edgeFinset.card < (2 * k - 1) * (d - k + 1) := by
  have hs := comparison hk (show k ≤ d by omega)
  have h : (k - 2) * (2 * k - 1) < (k - 2) * d :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- The ten-cycle example uses eight vertices on the large side, four on the
small side, and three private leaves at each hub. -/
abbrev witness10 := graph 5 8 (by decide)

theorem witness10_free :
    ¬ ∃ x : Vert 5 8, ∃ p : witness10.Walk x x, p.IsCycle ∧ p.length = 10 :=
  no_cycle_two_mul 5 8 (by decide) (by decide)

theorem witness10_degree : witness10.maxDegree = 8 :=
  maxDegree_eq (k := 5) (d := 8) (by decide) (by decide)

theorem witness10_size : witness10.edgeFinset.card = 39 :=
  (boundary_size 5 (by decide)).1

theorem witness10_strong : IsStrongCliqueSet witness10 witness10.edgeFinset :=
  strong 5 (by decide)

theorem witness10_violates : (2 * 5 - 1) * (witness10.maxDegree - 5 + 1) <
    witness10.edgeFinset.card := by
  rw [witness10_degree, witness10_size]
  decide

end OneChordFamily
