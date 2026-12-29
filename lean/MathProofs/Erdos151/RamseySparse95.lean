import MathProofs.Erdos151.RamseySparse130
import MathProofs.Erdos151.RamseyCuts130
import MathProofs.Erdos151.RamseyLoss95
import MathProofs.Erdos151.RamseyNo17
import MathProofs.Erdos151.RamseyNet95

/-! The remaining 130-edge test after Copy67. A counterexample
has many 68-edge cuts and cannot have five blanks at forty entries. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks WalkDeficit

def Cuts95 (A : SimpleGraph Point) : Prop :=
  6 + 9*(univ.filter fun x => (neighborsIn A univ x).card = 5).card +
      3*(sixes A).card ≤ (univ.filter (cut68 A univ)).card ∧
  ∀ x, cut68 A univ x →
    Window94.Minimum A (dual A univ x) 10 Window95.outer12 ∧
    (∑ y ∈ neighborsIn A univ x, loss A y) = 2 ∧
      6 ≤ ((neighborsIn A univ x).filter fun y => (neighborsIn A univ y).card = 8).card

theorem cuts95 {A : SimpleGraph Point} (h : Thin A univ 8) (m : mass A univ = 260)
    (cuts : Cuts68 A) : Cuts95 A := by
  refine ⟨h.many_cuts68 (by simp) m (fun x _ => cuts x),?_⟩
  intro x p
  obtain ⟨d,c⟩ := p
  have eq := around h x
  have split := h.mass_split (mem_univ x)
  have total : (∑ y ∈ neighborsIn A univ x, loss A y) = 2 := by omega
  have size := dual_size (G := A) (S := univ) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at size
  refine ⟨Window95.at68_reduced (h.away (mem_univ x)) (by omega) c,total,?_⟩
  have upper := sum_le_sum (s := neighborsIn A univ x) fun y _ =>
    (show 1 ≤ loss A y + (if (neighborsIn A univ y).card = 8 then 1 else 0) by
      have := h.deg (mem_univ y)
      unfold loss
      split <;> omega)
  rw [sum_const,smul_eq_mul,d,sum_add_distrib,total,← card_filter] at upper
  omega

def Sparse95 : Prop :=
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
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem Sparse95.reduce (test : Sparse95) : Sparse130 := by
  intro X r out L inv pass contacts previous seven cuts joint marks charge floor low
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have eq : (∑ x, (X x).card) = 260 := le_antisymm r.upper r.lower
    have m := r.mass_eq.trans eq
    have bound (t : (blank L).card = 5) : Floors95 r.graph L :=
      floors95 ok (residual_of_layer ok) (by omega)
    refine ok.symm.trans (test X r out L inv pass contacts previous seven cuts joint marks
      charge floor low (cuts95 r.thin34 m cuts) (capped130 r.thin34 m low)
      (excess130 (of_layer r ok)) bound ?_)
    intro s
    by_contra! large
    have t : (blank L).card = 5 := by have := charge (by omega); omega
    exact no_five130 (of_layer r ok) joint.pairs (bound t) (fun a => (inv.1.1.1.1.1 a).1)
      m low s t

end MarkSums
open MarkSums

theorem bound_from_sparse95 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (copy : Copy67) (sparse : Sparse95)
    (first : Endpoint117 131 forty131) (second : Endpoint117 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_copy67 G hk n h short copy sparse.reduce first second

end Erdos151
