import MathProofs.Erdos151.RamseyCutLimits
import MathProofs.Erdos151.RamseyRareSeven

/-! Close the seventh excess level across the full sparse interval.
Keep the degree restriction inside every tight degree-six deletion. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem sparse_six (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 126 130 X) (floor : 39 ≤ ∑ z, (L z).card) :
    (∑ z, (L z).card) + 2*(blank L).card + (once L).card ≤ 74 := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have lo : 252 ≤ mass g.graph univ := r.lower.trans g.mass_eq.ge
  have hi : mass g.graph univ ≤ 260 := g.mass_eq.le.trans r.upper
  have exc := not_extreme h
  unfold Extreme at exc
  by_cases low : mass g.graph univ = 252
  · have upper := rounded126 h low
    have ne : (∑ z, (L z).card) + 2*(blank L).card + (once L).card ≠ 75 :=
      no_seven126 ok (g.mass_eq.symm.trans low)
    omega
  obtain ⟨_,even⟩ := mass_even g.graph univ
  have top := quad_charge h (by omega)
  have ne : (∑ z, (L z).card) + 2*(blank L).card + (once L).card ≠ 75 :=
    rare_seven ok g (by omega) hi floor
  by_cases first : mass g.graph univ = 254
  · have eight : (∑ z, (L z).card) + 2*(blank L).card + (once L).card ≠ 76 :=
      no_eight127 h first floor
    omega
  omega

def rareLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  cutLimits A L m t p s ∧ s+2*t+p ≤ 74 ∧
  (∀ y : Point, (neighborsIn A univ y).card = 6 → mass A (dual A univ y) = 166 →
    (∀ z ∈ dual A univ y, 5 ≤ (neighborsIn A (dual A univ y) z).card) ∧
    ((dual A univ y).filter fun z => (neighborsIn A (dual A univ y) z).card = 5).card ≤ 1)

def SparseAfterRare : Prop := SparseWithLayer rareLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterRare.reduce (test : SparseAfterRare) : SparseAfterCuts := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,sparse_six ok r floor,?_⟩)
    intro y d m
    change (neighborsIn r.graph univ y).card = 6 at d
    have n := dual_size (G := r.graph) (mem_univ y)
    rw [card_univ,Fintype.card_fin] at n
    exact ((of_layer r ok).thin.away (mem_univ y)).rare83 (by omega) m

end MarkSums
open MarkSums

theorem bound_from_rare_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterRare)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_cut_limits G hk n h short (SparseAfterRare.reduce sparse) first second

end Erdos151
