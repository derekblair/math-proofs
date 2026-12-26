import MathProofs.Erdos151.RamseyTripleBound

/-! Separate the weight on the doubles from the incidences at triples.
With just two doubles, their adjacency determines which count to use. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleWalks
open Heavy

variable {A : SimpleGraph Point} {U T : Finset Point} {w : Point → ℕ}

theorem split_weight (A : SimpleGraph Point) (sub : T ⊆ U)
    (shape : ∀ x ∈ U, w x = 1 + if x ∈ T then 1 else 0) :
    total A w U U = 4 * links A T U + mass A (U \ T) := by
  have dis : Disjoint (U \ T) T := sdiff_disjoint
  have a := links_join (G := A) dis
  have b := links_split (G := A) (U := T) dis
  rw [sdiff_union_of_subset sub,links_flip A (U \ T) T] at a
  rw [sdiff_union_of_subset sub,links_self] at b
  rw [expand A sub shape]
  omega

private theorem joined (tf : TriangleFreeOn A univ) (sub : T ⊆ U)
    (two : (U \ T).card = 2) (edge : mass A (U \ T) ≠ 0)
    (small : ∀ x ∈ T, (neighborsIn A U x).card + (neighborsIn A T x).card ≤ 4) :
    links A T U ≤ T.card * 2 := by
  have each (x) (i : x ∈ T) : (neighborsIn A U x).card ≤ 2 := by
    have few : (neighborsIn A (U \ T) x).card ≤ 1 := by
      by_contra! many
      have eq : neighborsIn A (U \ T) x = U \ T :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have ind : Independent A (neighborsIn A (U \ T) x) :=
        (neighbors_independent tf (mem_univ x)).subset (filter_subset_filter _ (subset_univ _))
      rw [eq] at ind
      exact edge (links_independent ind)
    have count := links_split (G := A) (U := {x}) (show Disjoint (U \ T) T from sdiff_disjoint)
    rw [sdiff_union_of_subset sub] at count
    simp only [links,sum_singleton] at count
    have := small x i
    omega
  simpa only [links,sum_const,smul_eq_mul] using sum_le_sum each

/-- With four triples and two doubles, the weighted lower bound would
require too many contacts even if the two doubles are adjacent. -/
theorem two_doubles (tf : TriangleFreeOn A univ) (sub : T ⊆ U)
    (four : T.card = 4) (two : (U \ T).card = 2)
    (small : ∀ x ∈ T, (neighborsIn A U x).card + (neighborsIn A T x).card ≤ 4)
    {b : ℕ} (walk : links A T U ≤ 6 + 2*b) :
    4 * links A T U + mass A (U \ T) < 33 + 4*b := by
  by_contra! high
  have cap := LowPairs.mass_bound tf (U \ T)
  rw [two] at cap
  by_cases edge : mass A (U \ T) = 0
  · have loads := sum_le_sum small
    rw [sum_add_distrib,sum_const,smul_eq_mul,four] at loads
    change links A T U + mass A T ≤ 4 * 4 at loads
    obtain ⟨k,hk⟩ := mass_even A T
    have each (x) (_ : x ∈ U \ T) :
        2 * (neighborsIn A T x).card + mass A T ≤ 10 := by
      have := LowPairs.four_cost tf four x
      omega
    have total := sum_le_sum each
    rw [sum_add_distrib,← mul_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul,two] at total
    change 2 * links A (U \ T) T + 2 * mass A T ≤ 2 * 10 at total
    have split := links_split (G := A) (U := T) (show Disjoint (U \ T) T from sdiff_disjoint)
    rw [sdiff_union_of_subset sub,links_self,links_flip A T (U \ T)] at split
    omega
  have := joined tf sub two edge small
  omega

end Erdos151.MarkSums.TripleWalks
