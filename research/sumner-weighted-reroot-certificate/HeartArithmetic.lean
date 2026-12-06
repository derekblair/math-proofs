import Mathlib

namespace TournamentHeart

/-- Separate root minima improve the pointwise budget by two on a directed
two-edge path, whenever each downward reroot step costs at least one. -/
theorem directed_two_path_sum
    (S d₀ d₁ d₂ u₂ dmin umin : ℤ)
    (hd : dmin ≤ d₀) (hu : umin ≤ u₂)
    (ha : d₀ + 1 ≤ d₁) (hb : d₁ + 1 ≤ d₂)
    (hc : d₂ + u₂ ≤ S) :
    dmin + umin ≤ S - 2 := by omega

/-- Integer interpolation of the improved few-leaf and two-cluster caps. -/
theorem two_cluster (n h m : ℤ)
    (many : m ≤ 2*n + 2*h - 6)
    (few : 2*m ≤ 6*n - 3*h - 6) :
    m ≤ (18*n - 30)/7 := by omega

theorem one_cluster (n h m : ℤ) (hn : 8 ≤ n)
    (many : m ≤ 2*n + h - 3)
    (few : 2*m ≤ 6*n - 3*h - 6) :
    m ≤ (18*n - 30)/7 := by omega

theorem small_one_cluster (n h m : ℤ) (hn : n = 6 ∨ n = 7)
    (many : m ≤ 2*n + h - 3)
    (few : 2*m ≤ 6*n - 3*h - 6) :
    m ≤ (18*n - 30)/7 := by omega

theorem tiny_heart (n m : ℤ) (hn : 6 ≤ n)
    (many : m ≤ 2*n - 1) :
    m ≤ (18*n - 30)/7 := by omega

theorem bi_arborescence (n m : ℤ) (hn : 4 ≤ n)
    (many : m ≤ 2*n - 2) :
    m ≤ (18*n - 30)/7 := by omega

theorem two_cluster_residue (k h m : ℤ)
    (many : m ≤ 2*(7*k+6) + 2*h - 6)
    (few : 2*m ≤ 6*(7*k+6) - 3*h - 6) :
    m ≤ 18*k + 10 := by omega

theorem one_cluster_residue (k h m : ℤ) (hk : 1 ≤ k)
    (many : m ≤ 2*(7*k+6) + h - 3)
    (few : 2*m ≤ 6*(7*k+6) - 3*h - 6) :
    m ≤ 18*k + 10 := by omega

theorem tiny_heart_residue (k m : ℤ) (hk : 1 ≤ k)
    (many : m ≤ 2*(7*k+6) - 1) :
    m ≤ 18*k + 10 := by omega

#print axioms directed_two_path_sum
#print axioms two_cluster
#print axioms one_cluster
#print axioms small_one_cluster
#print axioms tiny_heart
#print axioms bi_arborescence
#print axioms two_cluster_residue
#print axioms one_cluster_residue
#print axioms tiny_heart_residue

end TournamentHeart
