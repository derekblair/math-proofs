import MathProofs.Erdos151.RamseyOppositeRepeats

/-! Every double with a single triple neighbor spends two units.
If these doubles are independent their neighbors pay again. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix

def singles (A : SimpleGraph Point) (L : Point → Label) :=
  (twice L).filter fun x => (neighborsIn A (triples L) x).card = 1

theorem single_price (p : Five A L) {x} (i : x ∈ singles A L) :
    1 ≤ weight A L x ∧ 2 ≤ rest A L x := by
  obtain ⟨d,n⟩ := mem_filter.mp i
  have t := p.row x
  rw [p.distribute,n] at t
  have degree := p.rows.degree x
  rw [mem_two.mp d] at degree
  rw [weight,if_neg (show x ∉ triples L by rw [mem_triple,mem_two.mp d]; decide),loss]
  constructor <;> omega

theorem single_limit (p : Five A L) :
    2*(singles A L).card ≤ 2 + (sixes A).card ∧ (singles A L).card ≤ 4 := by
  have each (x) (i : x ∈ singles A L) : 2 ≤ weight A L x * rest A L x := by
    obtain ⟨a,b⟩ := p.single_price i
    have := Nat.mul_le_mul a b
    omega
  have t := (sum_le_sum each).trans (sum_le_sum_of_subset
    (f := fun x => weight A L x * rest A L x) (subset_univ _))
  rw [sum_const,smul_eq_mul] at t
  have := p.three_edges
  have := p.budget
  rcases p.six_mass with h|h <;> constructor <;> omega

theorem single_subset (p : Five A L) {C : Finset Point} (sub : C ⊆ singles A L) :
    4*C.card ≤ 2 + (sixes A).card + mass A C := by
  have le (y : Point) : (neighborsIn A C y).card ≤ rest A L y := by
    have t := sum_le_sum (s := neighborsIn A C y) fun _ j =>
      (p.single_price (sub (mem_neighbors.mp j).1)).1
    rw [sum_const,smul_eq_mul,mul_one] at t
    exact t.trans (sum_le_sum_of_subset (filter_subset_filter _ (subset_univ C)))
  have big := sum_le_sum (s := C) fun _ i => (p.single_price (sub i)).2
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
      obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (p.single_price (sub j)).1
      rw [eq,add_mul,add_mul,one_mul,one_mul]
      have := Nat.mul_le_mul_left n (le y)
      omega
    rw [if_neg j,if_neg j,add_zero,add_zero]
    exact Nat.mul_le_mul_left _ (le y)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at total
  have budget := p.budget
  rw [p.three_edges] at budget
  unfold mass
  omega

theorem few_independent (p : Five A L) {C : Finset Point} (sub : C ⊆ singles A L)
    (ind : Independent A C) :
    C.card ≤ 2 ∧ (C.card = 2 → (sixes A).card = 6) := by
  have t := p.single_subset sub
  rw [← links_self,links_independent ind] at t
  rcases p.six_mass with h|h <;> constructor <;> omega

end Erdos151.MarkSums.WalkDeficit.Five
