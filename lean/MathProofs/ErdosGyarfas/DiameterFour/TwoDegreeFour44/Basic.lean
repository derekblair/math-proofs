import MathProofs.ErdosGyarfas.DiameterFour.Climb
import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts

/-!
# Two degree-four hubs at order 44: the setting (PR #140, `two-degree-four/N42-N44-PROOF.md`)

The order-44 case of `TwoDegreeFourResidualGap` is proved in `TwoDegreeFour44.CaseA` and
`TwoDegreeFour44.CaseB`. This file collects what both cases use beyond the layer facts of
`Climb`.

**The hypotheses** (`TwoDegreeFour44.Hyp`): diameter at most four, two nonadjacent hubs `h, k` of
degree four, all other vertices cubic, no `C₄`, no `C₈`, order 44. At a vertex `w` at distance at
least three from both hubs, the deficits add up to two plus the number `t(w)` of hubs at distance
three (`Hyp.identity`). A labelling of the graph by a chart of `TwoDegreeFour44.Charts`, with the
hubs at the labels of a refuted row, is a contradiction (`Hyp.false_of_chart_labels`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace TwoDegreeFour44

/-- The hypotheses of `TwoDegreeFourResidualGap` at order `44`, with the negation of `C₄` and
`C₈`. -/
structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V) : Prop where
  diam : DiamLE G 4
  ne : h ≠ k
  dh : G.degree h = 4
  dk : G.degree k = 4
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  nadj : ¬G.Adj h k
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  card : Fintype.card V = 44

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- The hypotheses are symmetric in the two hubs. -/
theorem symm : Hyp G k h :=
  ⟨H.diam, H.ne.symm, H.dk, H.dh, fun v hv hv' => H.cubic v hv' hv, fun e => H.nadj e.symm,
    H.no4, H.no8, H.card⟩

theorem conn : G.Connected := H.diam.1

/-- The degree excess `t(w)` at distance three is at most two. -/
theorem excess_le (w : V) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 2 := by
  have hx := sum_excess_two H.ne H.cubic
  have tx := (sum_excess_le (G := G) (layer G w 3)).trans (le_of_eq hx)
  rw [H.dh, H.dk] at tx
  omega

/-- At a W-root the deficits add up to two plus the degree excess at distance three. -/
theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 + 10 * surplus G w 2 +
        4 * surplus G w 3 + surplus G w 4 = 2 + ∑ u ∈ layer G w 3, (G.degree u - 3) := by
  have hmin := min_degree_of_two_hubs (by rw [H.dh]; omega) (by rw [H.dk]; omega) H.cubic
  have := wroot_identity H.diam hmin H.cubic hw hw'
  have := H.card
  omega

/-- If `h` is not at distance three from `w`, the excess at `w` is at most one. -/
theorem excess_le_one {w : V} (hw : G.dist w h ≠ 3) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 1 := by
  have := sum_excess_le_of_notMem H.ne H.cubic (S := layer G w 3) (fun hm => hw (mem_layer.mp hm))
  rw [H.dk] at this
  omega

/-- Excess two: both hubs are at distance three. -/
theorem both_of_excess {w : V} (ht : 2 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3)) :
    G.dist w h = 3 ∧ G.dist w k = 3 := by
  constructor
  · by_contra hne
    have := H.excess_le_one hne
    omega
  · by_contra hne
    have := H.symm.excess_le_one hne
    omega

/-- Seeing neither hub at distance three, the excess is zero. -/
theorem excess_eq_zero {w : V} (hw : G.dist w h = 4) (hw' : G.dist w k = 4) :
    ∑ u ∈ layer G w 3, (G.degree u - 3) = 0 :=
  sum_excess_eq_zero_of_notMem H.cubic (S := layer G w 3)
    (fun hm => by rw [mem_layer] at hm; omega) (fun hm => by rw [mem_layer] at hm; omega)

/-- A hub at distance three from `w` gives excess at least one at `w`. -/
theorem one_le_excess {w : V} (hw : G.dist w h = 3) :
    1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3) :=
  calc 1 = G.degree h - 3 := by rw [H.dh]
    _ ≤ _ := single_le_sum (f := fun u => G.degree u - 3) (fun _ _ => Nat.zero_le _)
      (mem_layer.mpr hw)

/-- **Refuting a chart row.** A labelling `g` of the graph by a chart of `Charts` (chart edges
are edges, the neighbours of closed labels are chart neighbours, labels outside `cl` are at
distance at least four from the root) with the hubs `h, k` at the labels `p, q` contradicts a
refutation of the row `(p, q)` of the chart: by `Completion.bijective_of_labelling` the
labelling is a bijection, so the graph is a completion of the chart. -/
theorem false_of_chart_labels (g : ℕ → V) {E : List (ℕ × ℕ)}
    (hErange : ∀ e ∈ E, e.1 < 44 ∧ e.2 < 44) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p q : ℕ} (hp : p < 44) (hq : q < 44)
    (hgp : g p = h) (hgq : g q = k)
    (href : Completion.Refuted 44 [(p, 4), (q, 4)] (Completion.init 44 E cl p q)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 44 → j < 44 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card hp hq
    (by rw [hgp, hgq]; exact H.nadj) (fun i hi => ?_) H.no4 H.no8 H.diam href
  rw [Completion.degOf_two]
  split_ifs with hiq
  · rcases hiq with rfl | rfl
    · rw [hgp, H.dh]
    · rw [hgq, H.dk]
  · rw [not_or] at hiq
    exact H.cubic _ (fun e => hiq.1 (inj hi hp (e.trans hgp.symm)))
      (fun e => hiq.2 (inj hi hq (e.trans hgq.symm)))

end Hyp

end TwoDegreeFour44

end MathProofs.ErdosGyarfas.DiameterFour
