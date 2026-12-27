import MathProofs.Erdos151.RamseyOutsideDoubles

/-! When all positive weights are one the internal walk count
has no exceptional vertex. Keep the degree sum of the support
in both the walk bound and the gain from restoration. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {U : Finset Point}

theorem low_walk (h : Thin A univ 8) (low : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 7) :
    let Q := ∑ x ∈ U, aboveFive A x
    links A U univ = 5 * U.card + Q ∧
      8 * mass A U + 9 * Q ≤ 20 * U.card + 2 * (U.card * Q) := by
  have deg (x) (_ : x ∈ U) : (neighborsIn A univ x).card = 5 + aboveFive A x := by
    have := min_five h x
    unfold aboveFive
    omega
  have total := sum_congr rfl deg
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm U.card] at total
  refine ⟨total,?_⟩
  have each (x) (i : x ∈ U) :
      let n := (neighborsIn A U x).card
      let q := aboveFive A x
      9*n + 7*q ≤ n*n + 2*(n*q) + 20 :=
    (low_walk_table _ (low x i) (min_five h x) _
      (card_le_card (filter_subset_filter (A.Adj x) (subset_univ U)))).1
  have bound := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at bound
  have walk := TripleWalks.edge_moment (T := U) (q := aboveFive A) h U
    (fun x i => (deg x i).le)
  rw [links_self] at walk
  unfold mass at walk ⊢
  omega

/-- Every missing degree off the support contributes at least three
to the gain. On the support it suffices to use nonnegativity. -/
theorem exterior_gain (h : Rows A L) (m : mass A univ = 252)
    (U : Finset Point) (out : ∀ x ∉ U, (L x).card ≤ 1) :
    60 + 3 * links A U univ ≤ gains A L + 24 * U.card := by
  let D := univ \ U
  have each (x) (i : x ∈ D) :
      24 ≤ gain (L x).card (neighborsIn A univ x).card + 3*(neighborsIn A univ x).card := by
    have := out x (mem_sdiff.mp i).2
    have high := h.thin.deg (mem_univ x)
    have line (j d : ℕ) (one : j ≤ 1) (cap : d ≤ 8) : 24 ≤ gain j d + 3*d := by
      interval_cases j <;> interval_cases d <;> decide
    exact line _ _ this high
  have cost := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at cost
  have le : (∑ x ∈ D, gain (L x).card (neighborsIn A univ x).card) ≤ gains A L :=
    sum_le_sum_of_subset (subset_univ D)
  have size : D.card + U.card = 34 := by
    unfold D
    rw [card_sdiff_add_card_eq_card (subset_univ U),
      card_univ,Fintype.card_fin]
  have split : links A D univ + links A U univ = 252 :=
    (sum_sdiff (f := fun x => (neighborsIn A univ x).card) (subset_univ U)).trans m
  unfold links at split ⊢
  omega

private theorem spend {t u g M Q : ℕ} (lo : 3 ≤ t) (hi : t ≤ 6) (size : u = 5+t)
    (lower : 16*t + 2*g ≤ M + 52) (blanks : 36*t + 4*g ≤ 2*M + 104 + t^2)
    (gain_bound : 60 + 3*(5*u + Q) ≤ g + 24*u)
    (walk : 8*M + 9*Q ≤ 20*u + 2*(u*Q)) : 5*u + Q + 8 ≤ 7*u := by
  subst u
  interval_cases t <;> norm_num at * <;> omega

theorem doubles_impossible (h : Rows A L) (m : mass A univ = 252)
    (lo : 3 ≤ (blank L).card) (hi : (blank L).card ≤ 6)
    (size : U.card = 5 + (blank L).card)
    (low : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 7)
    (out : ∀ x ∉ U, (L x).card ≤ 1)
    (lower : 16*(blank L).card + 2*gains A L ≤ mass A U + 52)
    (blanks : 36*(blank L).card + 4*gains A L ≤ 2*mass A U + 104 + (blank L).card^2) :
    False := by
  obtain ⟨eq,walk⟩ := low_walk h.thin low
  have gain_bound := exterior_gain h m U out
  have spent : links A U univ + 8 ≤ 7*U.card := by
    rw [eq] at gain_bound ⊢
    exact spend lo hi size lower blanks gain_bound walk
  obtain ⟨cap,six⟩ := no_five_of_cost h m U spent
  have bound := outside_doubles h.thin m six U
  have deg := sum_le_sum (s := U) fun x _ => six x
  rw [sum_const,smul_eq_mul] at deg
  change U.card * 6 ≤ links A U univ at deg
  by_cases three : (blank L).card = 3
  · norm_num [three] at blanks
    omega
  omega

end Erdos151.MarkSums
