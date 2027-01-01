import MathProofs.Erdos151.RamseyPairWalks

/-! A pair of disjoint double labels has just one possible common
double label. With distinct labels, count either an edge or a walk. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.DoubleLabels
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

private theorem unique_middle (h : Rows A L) (two : ∀ z ∈ D, (L z).card = 2)
    (inj : Set.InjOn L ↑D) (i : x ∈ D) (j : y ∈ D) (dis : Disjoint (L x) (L y)) :
    (label A D x y).card ≤ 1 := by
  have eq (z) (u : z ∈ label A D x y) : L z = other (L x ∪ L y) := by
    obtain ⟨k,e,f⟩ := mem_label.mp u
    apply eq_of_subset_of_card_le
    · intro a m
      exact mem_other.mpr fun p => (mem_union.mp p).elim
        (fun b => disjoint_left.mp (h.apart _ _ e) b m)
        (fun b => disjoint_left.mp (h.apart _ _ f) b m)
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint dis,two x i,two y j,two z k] <;> omega
  exact card_le_one_iff.mpr fun {v w} a b =>
    inj (mem_label.mp a).1 (mem_label.mp b).1 ((eq v a).trans (eq w b).symm)

private theorem walks (A : SimpleGraph Point) (L : Point → Label) (D : Finset Point) :
    (∑ z ∈ D, available L (neighborsIn A D z)) =
      ∑ x ∈ D, ∑ y ∈ D, (label A D x y).card * apart L x y := by
  let f := fun x z => ∑ y ∈ neighborsIn A D z, apart L x y
  have flip : (∑ z ∈ D, ∑ x ∈ neighborsIn A D z, f x z) =
      ∑ x ∈ D, ∑ z ∈ neighborsIn A D x, f x z := by
    simp only [neighborsIn,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [A.adj_comm z x]
  change (∑ z ∈ D, ∑ x ∈ neighborsIn A D z, f x z) = _
  rw [flip]
  apply sum_congr rfl
  intro x _
  have row (z : Point) : f x z = ∑ y ∈ D, if A.Adj z y then apart L x y else 0 := by
    rw [show f x z = ∑ y ∈ neighborsIn A D z, apart L x y from rfl,neighborsIn,sum_filter]
  rw [sum_congr rfl (fun z _ => row z),sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ z, A.Adj z y ↔ A.Adj y z from fun z => A.adj_comm z y]
  rw [← sum_filter,sum_const,smul_eq_mul] <;> rfl

theorem walk_mass (h : Rows A L) (two : ∀ z ∈ D, (L z).card = 2)
    (inj : Set.InjOn L ↑D) : 3 * mass A D ≤ available L D + 6*D.card := by
  have each (u) (i : u ∈ D) (v) (j : v ∈ D) :
      (if A.Adj u v then 1 else 0) + (label A D u v).card * apart L u v ≤ apart L u v := by
    by_cases e : A.Adj u v
    · have empty : label A D u v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z m
        exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ z) e
          (mem_label.mp m).2.1 (mem_label.mp m).2.2
      simp only [if_pos e,empty,card_empty,zero_mul,add_zero,apart,if_pos (h.apart _ _ e),le_refl]
    by_cases dis : Disjoint (L u) (L v)
    · simpa only [if_neg e,zero_add,apart,if_pos dis,mul_one] using
        unique_middle h two inj i j dis
    simp only [if_neg e,apart,if_neg dis,mul_zero,add_zero,le_refl]
  have cap := sum_le_sum fun u i => sum_le_sum (each u i)
  simp only [sum_add_distrib,← card_filter] at cap
  have need := sum_le_sum (s := D) fun z m => neighborhood h two inj m
  rw [← mul_sum,sum_add_distrib,walks,sum_const,smul_eq_mul] at need
  unfold mass available
  unfold neighborsIn at need ⊢
  omega

theorem distinct_mass (h : Rows A L) (two : ∀ z ∈ D, (L z).card = 2)
    (inj : Set.InjOn L ↑D) :
    3 * mass A D + 7*D.card ≤ D.card*D.card + 72 := by
  have := walk_mass h two inj
  have := available_bound two inj
  omega

end Erdos151.MarkSums.DoubleLabels
