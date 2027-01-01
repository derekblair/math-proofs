import MathProofs.Erdos151.RamseySixTight

/-! Exclude tight excess six at 126 edges for every row length.
The short test, the remaining sparse test and both endpoints are hypotheses. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def sixTightLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  highSixLimits A L m t p s ∧ (m = 252 → s+t = 54 → s+2*t+p ≠ 74)

def SparseAfterSixTight : Prop := SparseWithLayer sixTightLimits

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem SparseAfterSixTight.reduce (test : SparseAfterSixTight) :
    SparseAfterHighSix := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    let g := residual_of_layer ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro m tight six
    obtain ⟨p,ne⟩ := previous.2 m tight six
    have := inv.1.1.1.1.2.1
    have top := sum_le_sum (s := univ) fun a _ =>
      p.rows.thin.cap _ (subset_univ _) (p.rows.row_ind a)
    rw [sum_rows,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at top
    exact (HighSix.tight_of_layer ok g p (g.mass_eq.trans m) tight (by omega) (by omega)).impossible

end MarkSums
open MarkSums

theorem bound_from_six_tight_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterSixTight)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_high_six_limits G hk n h short (SparseAfterSixTight.reduce sparse) first second

end Erdos151
