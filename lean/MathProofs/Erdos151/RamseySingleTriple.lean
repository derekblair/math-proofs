import MathProofs.Erdos151.RamseyRestorationGain

/-! A walk estimate on all positive vertices. At the unique triple
we retain a linear term in its internal degree, which pays for
counting its edges with weight two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen Heavy

variable {A : SimpleGraph Point} {L : Point → Label} {U T : Finset Point}

theorem low_walk_table : ∀ d ≤ 7, 5 ≤ d → ∀ n ≤ d,
    let q := d-5
    (9*n + 7*q ≤ n*n + 2*(n*q) + 20) ∧
    (d ≤ 6 → 9*n + 7*q + 7*n ≤ n*n + 2*(n*q) + 20 + 35) := by decide +kernel

private theorem positive_walk (h : Thin A univ 8) (sub : T ⊆ U) (single : T.card = 1)
    (low : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 7)
    (top : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 6) :
    8*(mass A U + 2*links A T U + mass A T) + 9*(∑ x ∈ U, aboveFive A x) ≤
      20*U.card + 2*(U.card * ∑ x ∈ U, aboveFive A x) + 89 := by
  have inside (x : Point) : (neighborsIn A U x).card ≤ (neighborsIn A univ x).card :=
    card_le_card (filter_subset_filter _ (subset_univ U))
  have each (x) (i : x ∈ U) :
      let n := (neighborsIn A U x).card
      let q := aboveFive A x
      9*n + 7*q + (if x ∈ T then 7*n else 0) ≤
        n*n + 2*(n*q) + 20 + (if x ∈ T then 35 else 0) := by
    have test := low_walk_table _ (low x i) (min_five h x) _ (inside x)
    by_cases j : x ∈ T
    · simp only [if_pos j]
      exact test.2 (top x j)
    simp only [if_neg j,add_zero]
    exact test.1
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,smul_eq_mul,single] at total
  have deg (x) (_ : x ∈ U) : (neighborsIn A univ x).card ≤ 5 + aboveFive A x := by
    unfold aboveFive
    omega
  have walk := TripleWalks.edge_moment (q := aboveFive A) h U deg
  have few := sum_le_sum (s := T) fun x i => (inside x).trans (top x i)
  rw [sum_const,smul_eq_mul,single] at few
  have no := LowPairs.mass_bound h.tf T
  rw [single] at no
  rw [links_self] at walk
  unfold mass at walk no ⊢
  unfold links
  omega

theorem single_triple_walk (h : Rows A L)
    (one : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 69) :
    let w := fun x => extra (L x).card
    let U := supportOf w
    let Q := ∑ x ∈ U, aboveFive A x
    8*weighted A w + 9*Q ≤ 20*U.card + 2*(U.card*Q) + 89 := by
  have small (x) : (L x).card ≤ 3 := by have := label_limit L x; omega
  obtain ⟨T,sub,shape,size,low,_,_,three⟩ := TripleWalks.support_profile h small (extra_weight L)
  have count := LowPairs.extra_support L
  have cap := h.singleton_count.2
  have few := h.blanks.excludes (ramsey_four _)
  have single : T.card = 1 := by omega
  have top (x) (i : x ∈ T) : (neighborsIn A univ x).card ≤ 6 := by
    have := h.degree x
    have := three x i
    omega
  dsimp only
  rw [← restrict_total,TripleWalks.expand A sub shape]
  exact positive_walk h.thin sub single low top

end Erdos151.MarkSums
