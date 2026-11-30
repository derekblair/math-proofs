import Mathlib

open scoped BigOperators
namespace ClosedDeficit

theorem odd_arc_extra (distance gaps : ℕ) (hodd : Odd distance)
    (hspace : 2*gaps ≤ distance) : 2*gaps+1 ≤ distance := by
  rcases hodd with ⟨k,hk⟩
  omega

/-- Each arc between prescribed opposite red parities contributes at least
one unit beyond the spacing of 2 per selected-vertex gap. -/
theorem window_budget {ι : Type*} [Fintype ι] (distance gaps : ι → ℕ)
    (hodd : ∀ i, Odd (distance i)) (hspace : ∀ i, 2*gaps i ≤ distance i) :
    2*(∑ i, gaps i) + Fintype.card ι ≤ ∑ i, distance i := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ =>
    odd_arc_extra (distance i) (gaps i) (hodd i) (hspace i))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ] using h

theorem rate (n s g w : ℕ) (hn : n = 3*g*w) (hb : 2*s+w ≤ n) :
    6*g*s ≤ (3*g-1)*n := by
  by_cases hg : g=0
  · simp [hg]
  have hpos : 1 ≤ 3*g := by omega
  have hs : (3*g-1)*n+n = 3*g*n := by
    calc
      (3*g-1)*n+n = (3*g-1)*n+1*n := by simp
      _ = 3*g*n := by rw [← Nat.add_mul, Nat.sub_add_cancel hpos]
  have hp : 6*g*s+n ≤ 3*g*n := by
    calc
      6*g*s+n = 3*g*(2*s+w) := by rw [hn]; ring
      _ ≤ 3*g*n := Nat.mul_le_mul_left (3*g) hb
  omega

#print axioms odd_arc_extra
#print axioms window_budget
#print axioms rate
end ClosedDeficit
