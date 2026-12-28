import MathProofs.Erdos151.RamseyWalkBudget

/-! If k doubles miss the triples, their remaining neighbors
have weight at least 4k in total. Discount internal edges once.
With a sixth six, even one miss forces weight at least twelve. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point} {C : Finset Point}

def Miss (A : SimpleGraph Point) (L : Point → Label) (y : Point) : Prop :=
  (L y).card = 2 ∧ (neighborsIn A (triples L) y).card = 0

theorem positive (p : Five A L) (i : Miss A L x) : 1 ≤ weight A L x ∧ 4 ≤ rest A L x := by
  have t := p.row x
  rw [p.distribute,i.2] at t
  have d := p.rows.degree x
  rw [i.1] at d
  rw [weight,if_neg (show x ∉ triples L by rw [mem_triple,i.1]; decide),loss]
  constructor <;> omega

theorem missed_cost (p : Five A L) (all : ∀ y ∈ C, Miss A L y) :
    8*C.card ≤ (∑ y, weight A L y * rest A L y) + mass A C := by
  have le (y : Point) : (neighborsIn A C y).card ≤ rest A L y := by
    have t := sum_le_sum (s := neighborsIn A C y) fun _ j =>
      (p.positive (all _ (mem_neighbors.mp j).1)).1
    rw [sum_const,smul_eq_mul,mul_one] at t
    exact t.trans (sum_le_sum_of_subset (filter_subset_filter _ (subset_univ C)))
  have big := sum_le_sum (s := C) fun _ i => (p.positive (all _ i)).2
  rw [sum_const,smul_eq_mul] at big
  have flip : (∑ y ∈ C, rest A L y) = ∑ y, (neighborsIn A C y).card * weight A L y :=
    TripleWalks.by_middle A univ C (weight A L)
  have each (y : Point) (_ : y ∈ univ) :
      (neighborsIn A C y).card * weight A L y + (if y ∈ C then rest A L y else 0) ≤
      weight A L y * rest A L y + (if y ∈ C then (neighborsIn A C y).card else 0) := by
    have := le y
    rw [Nat.mul_comm (neighborsIn A C y).card]
    by_cases j : y ∈ C
    · rw [if_pos j,if_pos j]
      obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (p.positive (all y j)).1
      rw [eq,add_mul,add_mul,one_mul,one_mul]
      have := Nat.mul_le_mul_left n (le y)
      omega
    rw [if_neg j,if_neg j,add_zero,add_zero]
    exact Nat.mul_le_mul_left _ (le y)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at total
  unfold mass
  omega

theorem balanced_miss (p : Five A L) (b : Balance A) (i : Miss A L x) :
    12 ≤ ∑ y, weight A L y * rest A L y := by
  obtain ⟨w,u⟩ := p.positive i
  have each (y) (j : y ∈ neighborsIn A univ x) :
      2*weight A L y ≤ weight A L y * rest A L y := by
    by_cases z : weight A L y = 0
    · simp [z]
    have hit : x ∈ neighborsIn A univ y :=
      mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp j).2.symm⟩
    have pos : 1 ≤ rest A L y :=
      w.trans (single_le_sum (f := weight A L) (fun _ _ => Nat.zero_le _) hit)
    have t := p.exact_load b y
    rw [p.distribute] at t
    have d := p.floor y
    simp only [mem_sixes] at t
    unfold weight loss at z
    rw [Nat.mul_comm 2]
    apply Nat.mul_le_mul_left
    split at z <;> split at t <;> omega
  have total := sum_le_sum each
  rw [← mul_sum] at total
  have sub := sum_le_sum_of_subset (f := fun y => weight A L y * rest A L y)
    (subset_univ (insert x (neighborsIn A univ x)))
  have out : x ∉ neighborsIn A univ x := fun j => (mem_neighbors.mp j).2.ne rfl
  rw [sum_insert out] at sub
  have := Nat.mul_le_mul w u
  change 2 * rest A L x ≤ _ at total
  omega

end Erdos151.MarkSums.WalkDeficit.Five
