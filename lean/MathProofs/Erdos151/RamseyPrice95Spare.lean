import MathProofs.Erdos151.RamseyPrice95Equality

/-! The double using the spare degree has three blank neighbors.
At each of them it accounts for all the loss in the neighborhood. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Price95
open Frozen WalkDeficit Loss129

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem One.spare (f : One A L) :
    ∃ x, loss A x = 2 ∧
      ∀ y, loss A y = extra (L y).card + if y = x then 1 else 0 := by
  have account := sum_congr (s₁ := univ) rfl fun x i =>
    (show loss A x + (neighborsIn A univ x).card = 8 from Nat.sub_add_cancel (f.rows.thin.deg i))
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at account
  have m := f.edges
  unfold mass at m
  have full : (∑ x, loss A x) = 12 := by omega
  obtain ⟨x,i⟩ : ∃ x, extra (L x).card < loss A x := by
    by_contra! no
    have bound := sum_le_sum (s := univ) fun x _ => no x
    rw [f.weight,full] at bound
    omega
  have deg := ((f.equality.2 x).2 i).2.1
  have le (y) (_ : y ∈ univ) :
      extra (L y).card + (if y = x then 1 else 0) ≤ loss A y := by
    by_cases same : y = x
    · subst y
      rw [if_pos rfl]
      omega
    rw [if_neg same]
    have := f.rows.degree y
    unfold extra loss
    omega
  refine ⟨x,by rw [loss,deg],fun y => ((sum_eq_sum_iff_of_le le).mp ?_ y (mem_univ y)).symm⟩
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ x),f.weight,full]

theorem One.witness (f : One A L) :
    ∃ x, (neighborsIn A (blank L) x).card = 3 ∧
      ∀ b ∈ neighborsIn A (blank L) x, ∀ y ∈ positives L, A.Adj b y → y = x := by
  obtain ⟨x,two,eq⟩ := f.spare
  have few : (neighborsIn A (blank L) x).card ≤ 3 :=
    f.rows.blanks.cap _ (filter_subset _ _)
      ((neighbors_independent f.rows.thin.tf (mem_univ x)).subset
        (filter_subset_filter _ (subset_univ _)))
  have total : (∑ b ∈ blank L, ∑ y ∈ neighborsIn A univ b, loss A y) =
      7 + (neighborsIn A (blank L) x).card := by
    have each (y) (_ : y ∈ univ) :
        (neighborsIn A (blank L) y).card * loss A y =
          (neighborsIn A (blank L) y).card * extra (L y).card +
            if y = x then (neighborsIn A (blank L) y).card else 0 := by
      rw [eq y,mul_add]
      by_cases same : y = x <;> simp [same]
    have sum := sum_congr rfl each
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ x)] at sum
    rw [TripleWalks.by_middle,sum]
    exact congrArg (fun n => n + (neighborsIn A (blank L) x).card) f.equality.1
  have low (b) (_ : b ∈ blank L) := f.low b
  have many := sum_le_sum low
  rw [sum_const,smul_eq_mul,f.five] at many
  refine ⟨x,by omega,?_⟩
  intro b i y j edge
  have exactLoss := (sum_eq_sum_iff_of_le low).mp
    (by rw [sum_const,smul_eq_mul,f.five]; omega) b (mem_neighbors.mp i).1
  have hit : x ∈ neighborsIn A univ b := mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp i).2.symm⟩
  have tail := sum_erase_add (neighborsIn A univ b) (loss A) hit
  by_contra ne
  have pos : 0 < extra (L y).card := (mem_filter.mp j).2
  have := single_le_sum (s := (neighborsIn A univ b).erase x) (f := loss A)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_neighbors.mpr ⟨mem_univ _,edge⟩⟩)
  have := eq y
  omega

end Erdos151.MarkSums.Price95
