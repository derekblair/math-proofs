import MathProofs.Erdos151.RamseyDoubleWalk

/-! Use the actual degrees at the ends of edges from outside U.
The second moment on U pays for the difference from degree six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

private theorem crossing_cost (d n e : ℕ) (lo : 5 ≤ d) (hi : d ≤ 7) (split : d = e+n) :
    let q := d-5
    12*e + 9*n + 14*q ≤ 2*(e*d) + 26 + n*n + 2*(n*q) := by
  have cap : n ≤ 7 := by omega
  interval_cases d <;> interval_cases n <;> norm_num <;> omega

theorem exterior_walk {A : SimpleGraph Point} {U : Finset Point}
    (h : Thin A univ 8) (m : mass A univ = 252)
    (low : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 7) :
    6 * mass A U ≤ 18 + 8*U.card + U.card * ∑ x ∈ U, aboveFive A x := by
  let D := univ \ U
  have whole : D ∪ U = univ := sdiff_union_of_subset (subset_univ U)
  have sep : Disjoint D U := sdiff_disjoint
  have each (x) (i : x ∈ U) :
      let n := (neighborsIn A U x).card
      let e := (neighborsIn A D x).card
      let q := aboveFive A x
      12*e + 9*n + 14*q ≤ 2*(e*(neighborsIn A univ x).card) + 26 + n*n + 2*(n*q) := by
    have split := links_split (G := A) (U := {x}) sep
    rw [whole] at split
    simp only [links,sum_singleton] at split
    exact crossing_cost _ _ _ (min_five h x) (low x i) split
  have charge := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at charge
  have deg (x) (_ : x ∈ U) : (neighborsIn A univ x).card ≤ 5 + aboveFive A x := by
    unfold aboveFive
    omega
  have walk := TripleWalks.edge_moment (q := aboveFive A) h U deg
  have exterior := exterior_sum h m U
  have split := links_split (G := A) (U := U) sep
  rw [whole] at split
  have sum := (low_walk h low).1
  dsimp only at exterior
  unfold D at charge split
  unfold links at exterior walk split sum
  unfold mass
  omega

end Erdos151.MarkSums
