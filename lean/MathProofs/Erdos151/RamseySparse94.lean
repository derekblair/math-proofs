import MathProofs.Erdos151.RamseyCuts129
import MathProofs.Erdos151.RamseyWindow94
import MathProofs.Erdos151.RamseyShared94
import MathProofs.Erdos151.RamseyForty94

/-! Keep the census of degree-eight cuts and the loss on each
such neighborhood. At excess six also retain the contacts of
the two sevens. The 131 list uses the unrestricted incidence floor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks WalkDeficit ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide

def Cuts94 (A : SimpleGraph Point) : Prop :=
  4 + 7*(univ.filter fun x => (neighborsIn A univ x).card = 5).card +
      2*(sixes A).card ≤ (univ.filter (cut67 A univ)).card ∧
  ∀ x, cut67 A univ x →
    Window94.Minimum A (dual A univ x) 6 Window94.outer ∧
    (∑ y ∈ neighborsIn A univ x, loss A y) = 2 ∧
      6 ≤ ((neighborsIn A univ x).filter fun y => (neighborsIn A univ y).card = 8).card

theorem cuts94 {A : SimpleGraph Point} (h : Thin A univ 8) (m : mass A univ = 258)
    (cuts : Cuts67 A) : Cuts94 A := by
  refine ⟨h.many_cuts67 (by simp) m (fun x _ => cuts x),?_⟩
  intro x p
  obtain ⟨d,c⟩ := p
  have eq := around h x
  have split := h.mass_split (mem_univ x)
  have total : (∑ y ∈ neighborsIn A univ x, loss A y) = 2 := by omega
  have size := dual_size (G := A) (S := univ) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at size
  refine ⟨Window94.at67 (h.away (mem_univ x)) (by omega) c,total,?_⟩
  have upper := sum_le_sum (s := neighborsIn A univ x) fun y _ =>
    (show 1 ≤ loss A y + (if (neighborsIn A univ y).card = 8 then 1 else 0) by
      have := h.deg (mem_univ y)
      unfold loss
      split <;> omega)
  rw [sum_const,smul_eq_mul,d,sum_add_distrib,total,← card_filter] at upper
  omega

def Sparse94 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 129 130 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    leafFiveLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    Cuts76 r.graph → Cuts67 r.graph →
    JointLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    40 ≤ (∑ x, (L x).card) →
    ((∑ x, (X x).card) = 258 → (∑ x, (L x).card) = 40 →
      (blank L).card ≤ 6 ∧ ((blank L).card = 6 → (once L).card ≤ 18)) →
    ((∑ x, (L x).card) ≤ 41 → (∑ x, (X x).card) + 2*(blank L).card ≤ 270) →
    SixPairFloor r.graph L → ExcessSixLimits r.graph L →
    ((∑ x, (X x).card) = 258 → Cuts94 r.graph ∧
      ((∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74 →
        Excess93.Shared r.graph L)) →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem Sparse94.reduce (test : Sparse94) : Sparse117 := by
  intro X r out L inv pass contacts previous seven cuts joint marks six charge floor excess
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts previous seven cuts joint marks six
      charge floor excess ?_)
    intro m
    have eq := r.mass_eq.trans m
    exact ⟨cuts94 r.thin34 eq cuts,fun e => Excess93.shared (of_layer r ok) eq cuts e marks⟩

end MarkSums
open MarkSums

theorem bound_from_sparse94 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (sparse : Sparse94)
    (first : Endpoint117 131 forty131) (second : Endpoint117 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_floor117 G hk n h short (Sparse94.reduce sparse)
    (reduce_forty131 first) second

end Erdos151
