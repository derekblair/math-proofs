import MathProofs.Erdos151.RamseyCopy67Bridge

/-! Alternative route through the unmarked 67-edge test. The
remaining sparse test then concerns exactly 130 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen WalkDeficit

def Sparse130 : Prop :=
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
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem Sparse130.reduce (copy : Copy67) (test : Sparse130) : Sparse94 := by
  intro X r out L inv pass contacts previous seven _ joint marks _ charge floor _ _
  have low := copy.lower r out
  let u : ResidualGraph 130 130 X := ⟨r.loopless,r.edge,low,r.upper,r.cap⟩
  have cuts := copy.cuts u out
  have eq : mass u.graph univ = 260 := u.mass_eq.trans (le_antisymm u.upper u.lower)
  exact test X u out L inv pass contacts previous seven cuts joint marks
    (fun s => by have := charge s; omega) floor (loss130 u.thin34 eq cuts)

end MarkSums
open MarkSums

theorem bound_from_copy67 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (copy : Copy67) (sparse : Sparse130)
    (first : Endpoint117 131 forty131) (second : Endpoint117 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_sparse94 G hk n h short (Sparse130.reduce copy sparse) first second

end Erdos151
