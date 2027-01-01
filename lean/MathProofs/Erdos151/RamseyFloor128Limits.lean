import MathProofs.Erdos151.RamseyJointLimits
import MathProofs.Erdos151.RamseyEndpoint128
import MathProofs.Erdos151.RamseyPocket91Test

/-! Both sparse tests start at 128 edges. At 128 and 129 the
long test needs at least forty incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def Sparse128 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 128 130 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    39 ≤ (∑ x, (L x).card) →
    ((∑ x, (L x).card) ≤ 39 →
      NinePass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card)) →
    leafFiveLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    Cuts76 r.graph →
    JointLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    Price39 r.graph L → ((∑ x, (X x).card) ≤ 258 → 40 ≤ ∑ x, (L x).card) →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem Sparse128.reduce (test : Sparse128) : SparseJoint := by
  intro X r out L inv pass contacts floor nine previous _ joint
  have low := r.thin34.floor128 (by simp)
  rw [r.mass_eq] at low
  let u : ResidualGraph 128 130 X := ⟨r.loopless,r.edge,low,r.upper,r.cap⟩
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have h := of_layer r ok
    have long (a) := (inv.1.1.1.1.1 a).1
    refine ok.symm.trans (test X u out L inv pass contacts floor nine previous (cuts76 h.thin)
      joint (price39 h joint.pairs long joint.three) ?_)
    intro small
    by_contra! few
    have s : (∑ x, (L x).card) = 39 := by omega
    exact forty_through129 h joint.pairs long (r.mass_eq.le.trans small) s (joint.three s)

end MarkSums
open MarkSums

theorem bound_from_floor128 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 256) (sparse : Sparse128)
    (first : Endpoint128 131 gain131) (second : Endpoint128 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_joint_limits G hk n h
    (PocketContactTest.reduce short fun _ p => p.floor128 (by simp)) (Sparse128.reduce sparse)
    (Endpoint128.reduce first) (reduce_only132 second)

end Erdos151
