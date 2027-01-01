import MathProofs.Erdos151.RamseyMarkWeights

/-! Count ordered pairs of disjoint double labels from the six
mark frequencies. A label meets itself in two marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.DoubleLabels

variable {L : Point → Label} {D : Finset Point}

def apart (L : Point → Label) (x y : Point) : ℕ :=
  if Disjoint (L x) (L y) then 1 else 0

def available (L : Point → Label) (D : Finset Point) :=
  ∑ x ∈ D, ∑ y ∈ D, apart L x y

private def hit (L : Point → Label) (a : Fin 6) (x : Point) : ℕ :=
  if a ∈ L x then 1 else 0

private theorem intersection_sum (L : Point → Label) (D : Finset Point) :
    (∑ x ∈ D, ∑ y ∈ D, (L x ∩ L y).card) =
      ∑ a, (∑ x ∈ D, hit L a x) * (∑ y ∈ D, hit L a y) := by
  have eq (x y : Point) :
      (L x ∩ L y).card = ∑ a, hit L a x * hit L a y := by
    have f : L x ∩ L y = univ.filter (fun a => a ∈ L x ∧ a ∈ L y) := by ext; simp
    rw [f,card_filter]
    apply sum_congr rfl
    intro a _
    by_cases i : a ∈ L x <;> by_cases j : a ∈ L y <;> simp [hit,i,j]
  have row (x : Point) : (∑ y ∈ D, (L x ∩ L y).card) =
      ∑ a, ∑ y ∈ D, hit L a x * hit L a y := by
    rw [sum_congr rfl (fun y _ => eq x y),sum_comm]
  rw [sum_congr rfl (fun x _ => row x),sum_comm]
  simp only [← mul_sum,← sum_mul]

private theorem mark_square (f : ℕ) : 7*f ≤ f*f+12 := by
  rcases (show f ≤ 3 ∨ 4 ≤ f by omega) with low|high
  · interval_cases f <;> norm_num
  nlinarith

theorem available_line (two : ∀ x ∈ D, (L x).card = 2) (inj : Set.InjOn L ↑D)
    {k c : ℕ} (line : ∀ f : ℕ, k*f ≤ f*f+c) :
    available L D + k*(D.card*2) ≤ D.card*D.card + D.card + 6*c := by
  have each (x) (i : x ∈ D) (y) (j : y ∈ D) :
      apart L x y + (L x ∩ L y).card ≤ 1 + if y = x then 1 else 0 := by
    unfold apart
    by_cases dis : Disjoint (L x) (L y)
    · rw [if_pos dis,disjoint_iff_inter_eq_empty.mp dis,card_empty]
      omega
    rw [if_neg dis,zero_add]
    by_cases e : y = x
    · subst y
      simp [two x i]
    rw [if_neg e]
    by_contra! large
    have left : L x ∩ L y = L x :=
      eq_of_subset_of_card_le inter_subset_left (by rw [two x i]; omega)
    have right : L x ∩ L y = L y :=
      eq_of_subset_of_card_le inter_subset_right (by rw [two y j]; omega)
    exact e (inj j i (right.symm.trans left))
  have row (x) (i : x ∈ D) : (∑ y ∈ D, apart L x y) +
      (∑ y ∈ D, (L x ∩ L y).card) ≤ D.card + 1 := by
    have t := sum_le_sum (each x i)
    simpa only [sum_add_distrib,sum_ite_eq',if_pos i,sum_const,smul_eq_mul,mul_one] using t
  have count := sum_le_sum row
  rw [sum_add_distrib,intersection_sum,sum_const,smul_eq_mul,mul_add,mul_one] at count
  have total : (∑ a, ∑ x ∈ D, hit L a x) = D.card * 2 := by
    rw [sum_comm]
    simp only [hit,← card_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_congr rfl two,sum_const,smul_eq_mul]
  have bound := sum_le_sum (s := univ) fun a _ => line (∑ x ∈ D, hit L a x)
  rw [← mul_sum,total,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at bound
  unfold available
  omega

theorem available_bound (two : ∀ x ∈ D, (L x).card = 2) (inj : Set.InjOn L ↑D) :
    available L D + 13*D.card ≤ D.card*D.card + 72 := by
  have := available_line two inj mark_square
  omega

end Erdos151.MarkSums.DoubleLabels
