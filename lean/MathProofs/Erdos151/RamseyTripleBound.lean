import MathProofs.Erdos151.RamseyTripleWalks

/-! The ordered weight on doubles and triples of total weight twelve
is strictly below sixty plus four per degree-six triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleWalks
open Heavy

variable {A : SimpleGraph Point} {U T : Finset Point} {w q : Point → ℕ}

theorem load_eq (A : SimpleGraph Point) (sub : T ⊆ U)
    (shape : ∀ x ∈ U, w x = 1 + if x ∈ T then 1 else 0) (x : Point) :
    load A w U x = (neighborsIn A U x).card + (neighborsIn A T x).card := by
  have eq : (neighborsIn A U x).filter (· ∈ T) = neighborsIn A T x := by
    ext y
    rw [mem_filter,mem_neighbors,mem_neighbors]
    exact ⟨fun ⟨⟨_,e⟩,i⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨⟨sub i,e⟩,i⟩⟩
  rw [load,sum_congr rfl (fun y (i : y ∈ neighborsIn A U x) => shape y (mem_neighbors.mp i).1),
    sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,eq]

/-- Expand the two copies of 1 + 1_T in the weighted sum. -/
theorem expand (A : SimpleGraph Point) (sub : T ⊆ U)
    (shape : ∀ x ∈ U, w x = 1 + if x ∈ T then 1 else 0) :
    total A w U U = mass A U + 2 * links A T U + mass A T := by
  have each (x) (i : x ∈ U) :
      w x * load A w U x = (neighborsIn A U x).card + (neighborsIn A T x).card +
        if x ∈ T then (neighborsIn A U x).card + (neighborsIn A T x).card else 0 := by
    rw [load_eq A sub shape,shape x i]
    split <;> simp <;> omega
  unfold total
  rw [sum_congr rfl each,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,sum_add_distrib,sum_add_distrib]
  change mass A U + links A U T + (links A T U + mass A T) = _
  rw [links_flip A U T]
  omega

private theorem local_bounds : ∀ n ≤ 7, ∀ d ≤ 7,
    3*n ≤ n*n + 2 ∧ 5*n ≤ n*n + 6 ∧
    2*d + 21*n ≤ 2*(n*d) + 14 + 7*(n*n) := by decide +kernel

set_option maxHeartbeats 1200000 in
private theorem counts {u r b m l k s p : ℕ} (size : u+r = 12) (sub : r ≤ u)
    (budget : b ≤ 3) (ambient : l ≤ r*5 + b) (low : 7*m ≤ u*(u+19))
    (tf : 2*k ≤ r*r) (pairs : s + 2*b ≤ l + 2*(r*b))
    (paths : p + l + 2*r + b ≤ r*(2*u) + u*b)
    (first : 3*l ≤ s + u*2) (second : 5*l ≤ s + u*6)
    (mixed : 2*m + 21*l ≤ 2*p + u*14 + 7*s) :
    m + 2*l + k < 60 + 4*b := by
  have limit : r ≤ 6 := by omega
  have eq : u = 12-r := by omega
  subst u
  interval_cases r <;> norm_num at * <;> omega

set_option maxHeartbeats 1200000 in
theorem bound (h : Thin A univ 8) (sub : T ⊆ U)
    (low : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 7)
    (deg : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + q x)
    (size : U.card + T.card = 12) (budget : (∑ x ∈ T, q x) ≤ 3) :
    mass A U + 2 * links A T U + mass A T < 60 + 4 * (∑ x ∈ T, q x) := by
  have ambient := sum_le_sum (s := T) fun x i =>
    (card_le_card (filter_subset_filter (A.Adj x) (subset_univ U))).trans (deg x i)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at ambient
  have tf := LowPairs.mass_bound h.tf T
  rw [pow_two] at tf
  have step (y) (i : y ∈ U) :=
    local_bounds (neighborsIn A T y).card
      ((card_le_card (filter_subset_filter (A.Adj y) (subset_univ T))).trans (low y i))
      (neighborsIn A U y).card
      ((card_le_card (filter_subset_filter (A.Adj y) (subset_univ U))).trans (low y i))
  have first := sum_le_sum fun y i => (step y i).1
  have second := sum_le_sum fun y i => (step y i).2.1
  have mixed := sum_le_sum fun y i => (step y i).2.2
  have flip : (∑ y ∈ U, (neighborsIn A T y).card) = links A T U := links_flip A U T
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,flip] at first second mixed
  exact counts size (card_le_card sub) budget ambient (h.low_mass (by simp) (subset_univ U) low)
    tf (second_moment h U deg) (mixed_moment h sub low deg) first second mixed

end Erdos151.MarkSums.TripleWalks
