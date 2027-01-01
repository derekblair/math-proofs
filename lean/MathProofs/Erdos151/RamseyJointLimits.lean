import MathProofs.Erdos151.RamseySpareSix
import MathProofs.Erdos151.RamseyEndpointGainTests
import MathProofs.Erdos151.RamseyPocketSum

/-! Combine the two cut improvements with the row estimates.
The four tests remain hypotheses. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen WalkDeficit TripleBlocks

structure JointLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop where
  pairs : PairFloors A L
  budget : RestorationBudget A L
  three : s = 39 → t ≤ 3
  cuts : ∀ x, ¬ refund A x ∧ ¬ tight A x
  at127 : m = 254 →
    (∀ x, 6 ≤ (neighborsIn A univ x).card) ∧ (sixes A).card ≤ 3 ∧
    40 ≤ s ∧ s+2*t+p = 68+(triples L).card ∧ (triples L).card ≤ 3 ∧
    (s = 40 → t ≤ 3 ∧ (t = 3 → (triples L).card = 0) ∧ 12*t+13*(triples L).card ≤ 55) ∧
    (s = 41 → 24*t+13*(triples L).card ≤ 213)

def SparseJoint : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 127 130 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    39 ≤ (∑ x, (L x).card) →
    ((∑ x, (L x).card) ≤ 39 →
      NinePass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card)) →
    leafFiveLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    (∀ x, (X x).card = 7 → 150 ≤ mass r.graph (dual r.graph univ x)) →
    JointLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem SparseJoint.reduce (test : SparseJoint) : SparseFrom127 := by
  intro X r out L inv pass contacts floor nine previous cuts
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    have h := of_layer r ok
    have p : PairFloors r.graph L := pair_floors ok (residual_of_layer ok)
    refine ok.symm.trans (test X r out L inv pass contacts floor nine previous cuts
      ⟨p,p.budget h,three_at_39 long ok,fun x => ⟨no_refund h.thin x,no_tight_cut h.thin x⟩,?_⟩)
    intro eq
    have m := r.mass_eq.trans eq
    have u := triple_limit127 h m
    refine ⟨no_fives127 h.thin m (no_refund h.thin),three_sixes127 h.thin m,
      floor40_127 long ok (residual_of_layer ok) m (no_refund h.thin),u.1,u.2,
      ?_,forty_one127 h p (covers_blanks ok) long m⟩
    intro s
    have high := joint_forty127 h p (covers_blanks ok) long m s
    have three := three_spare127 h p long m s
    have four := four_spare127 h p long m s
    refine ⟨?_,?_,high⟩
    · by_contra! many
      exact four (by omega) (by omega)
    intro t
    have := three t
    omega

end MarkSums
open MarkSums

theorem bound_from_joint_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketSumTest) (sparse : SparseJoint)
    (first : EndpointGainTest 131 gain131) (second : EndpointGainTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_floor127 G hk n h (PocketSumTest.reduce short) (SparseJoint.reduce sparse)
    (reduce_gain131 first) (EndpointGainTest.reduce second)

end Erdos151
