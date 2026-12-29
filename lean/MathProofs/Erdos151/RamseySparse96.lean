import MathProofs.Erdos151.RamseySparse95
import MathProofs.Erdos151.RamseyNoFiveSix96

/-! Keep the five-six obstruction before testing labels.
At saturation it excludes the three profiles of excess five. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen WalkDeficit TripleBlocks

def Sparse96 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 130 130 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    leafFiveLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    Cuts76 r.graph → Cuts68 r.graph →
    JointLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    40 ≤ (∑ x, (L x).card) →
    ((∑ x, (L x).card) ≤ 41 → (blank L).card ≤ 5) →
    SixPairFloor r.graph L →
    (∀ x, 2 ≤ ∑ y ∈ neighborsIn r.graph univ x, loss r.graph y) →
    Cuts95 r.graph →
    11*(fiveSet95 r.graph).card + 2*(sixes r.graph).card ≤ 16 →
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≤
      68 + 2*(fiveSet95 r.graph).card + (sixes r.graph).card →
    ((blank L).card = 5 → Floors95 r.graph L) →
    ((∑ x, (L x).card) = 40 → (blank L).card ≤ 4) →
    (sixes r.graph).card ≠ 5 →
    ((∑ x, (L x).card) + (blank L).card = 46 →
      (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≠ 73) →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem Sparse96.reduce (test : Sparse96) : Sparse95 := by
  intro X r out L inv pass contacts previous seven cuts joint marks charge floor low
    many capped excess floors forty
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have m : mass r.graph univ = 260 := r.mass_eq.trans (le_antisymm r.upper r.lower)
    exact ok.symm.trans (test X r out L inv pass contacts previous seven cuts joint marks
      charge floor low many capped excess floors forty (FiveSix96.exclude r.thin34 m low)
      (FiveSix96.saturated (of_layer r ok) m low))

end MarkSums
open MarkSums

theorem bound_from_sparse96 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (copy : Copy67) (sparse : Sparse96)
    (first : Endpoint117 131 forty131) (second : Endpoint117 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_sparse95 G hk n h short copy sparse.reduce first second

end Erdos151
