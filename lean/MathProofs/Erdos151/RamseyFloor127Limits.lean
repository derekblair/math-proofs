import MathProofs.Erdos151.RamseyPocket127
import MathProofs.Erdos151.RamseyEndpointDegrees
import MathProofs.Erdos151.RamseyLeafFiveLimits

/-! The sparse tests start at 127. Keep the condition at every
seven, including when there are more than 127 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def SparseFrom127 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 127 130 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    39 ≤ (∑ x, (L x).card) →
    ((∑ x, (L x).card) ≤ 39 →
      NinePass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card)) →
    leafFiveLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    (∀ x, (X x).card = 7 → 150 ≤ mass r.graph (dual r.graph univ x)) →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem SparseFrom127.reduce (test : SparseFrom127) : SparseAfterLeafFive := by
  intro X r out L inv pass contacts floor nine previous
  have low := r.thin34.bound127 (by simp)
  rw [r.mass_eq] at low
  let u : ResidualGraph 127 130 X := ⟨r.loopless,r.edge,low,r.upper,r.cap⟩
  refine test X u out L inv pass contacts floor nine previous ?_
  intro x d
  have eq : neighborsIn u.graph univ x = X x := by
    ext y
    rw [mem_neighbors]
    exact ⟨And.right,fun i => ⟨mem_univ _,i⟩⟩
  have seven : (neighborsIn u.graph univ x).card = 7 := (congrArg Finset.card eq).trans d
  have := dual_size (G := u.graph) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at this
  exact u.thin34.cut26_at_six (mem_univ x) (by omega) (by omega)

end MarkSums
open MarkSums

theorem bound_from_floor127 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketTest127) (sparse : SparseFrom127)
    (first : EndpointDegrees 131 reach131) (second : EndpointDegrees 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  refine bound_from_leaf_five_limits G hk n h (PocketTest127.reduce short)
    (SparseFrom127.reduce sparse) ?_ (EndpointDegrees.reduce second)
  intro X r out L inv listed _
  exact EndpointDegrees.reduce first X r out L inv listed

end Erdos151
