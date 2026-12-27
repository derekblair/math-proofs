import MathProofs.Erdos151.RamseyTripleWalks

/-! Count walks whose first two vertices are triples, allowing a single
additional vertex when measuring the degree of a triple in U. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleWalks

variable {A : SimpleGraph Point} {T U : Finset Point} {k : ℕ}

private theorem local_line {n d : ℕ} (lo : n ≤ d) (hi : d ≤ n+1)
    (a : 2 ≤ k) (b : k ≤ 4) : 2*d + k*n ≤ 2*(n*d) + k := by
  by_cases zero : n = 0
  · subst n
    omega
  have twice : k ≤ 2*d ∨ n = 1 := by omega
  rcases twice with le|one
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    have prod := Nat.mul_le_mul_left u le
    rw [mul_comm u k,Nat.mul_left_comm u 2] at prod
    simp only [mul_add,add_mul,mul_one,one_mul]
    omega
  rw [one,mul_one,one_mul]
  omega

theorem degree_sum (sub : T ⊆ U) (single : (U \ T).card ≤ 1)
    (a : 2 ≤ k) (b : k ≤ 4)
    (edge : ∀ x ∈ T, ∀ y ∈ T, A.Adj x y →
      (neighborsIn A U x).card + (neighborsIn A U y).card ≤ k) :
    2 * links A T U ≤ T.card * k := by
  let d := fun x => (neighborsIn A U x).card
  have per (x) (i : x ∈ T) :
      (neighborsIn A T x).card * d x + (∑ y ∈ neighborsIn A T x, d y) ≤
        (neighborsIn A T x).card * k := by
    have t := sum_le_sum (s := neighborsIn A T x) fun y j =>
      edge x i y (mem_neighbors.mp j).1 (mem_neighbors.mp j).2
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at t
    exact t
  have pairs := sum_le_sum per
  rw [sum_add_distrib,by_middle,← sum_mul] at pairs
  have each (x) (_ : x ∈ T) :
      2*d x + k*(neighborsIn A T x).card ≤ 2*((neighborsIn A T x).card * d x) + k := by
    have split := links_split (G := A) (U := {x}) (show Disjoint (U \ T) T from sdiff_disjoint)
    rw [sdiff_union_of_subset sub] at split
    simp only [links,sum_singleton] at split
    have cap : (neighborsIn A (U \ T) x).card ≤ (U \ T).card := card_le_card (filter_subset _ _)
    unfold d
    exact local_line (by omega) (by omega) a b
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at total
  rw [mul_comm k] at total
  change 2 * (∑ x ∈ T, d x) ≤ _
  omega

end Erdos151.MarkSums.TripleWalks
