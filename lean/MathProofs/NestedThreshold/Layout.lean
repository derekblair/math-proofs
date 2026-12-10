import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathProofs.NestedThreshold.Envelope

/-!
# Layouts of four nested threshold domains

Four domains `0, 1, 2, 3` each split their outer share with a local threshold scheme whose
positions sit on physical sites, at most one position per domain per site. A site is
described by its *type*, the set `T ⊆ {0, 1, 2, 3}` of domains holding a position there, so a
layout is a threshold vector `k` together with the number `w T` of sites of each type.

* `Layout.n i`: positions of domain `i` (sites whose type contains `i`);
* `Layout.s i j`: sites holding positions of both `i` and `j`;
* `Layout.sites`: physical sites; `Layout.capsules`: capsule positions, `∑ i, n i`;
* `Layout.Admissible C f`: positive thresholds, availability `k i + f ≤ n i`, and pairwise
  privacy `C ≤ k i + k j - min (s i j) (min (k i) (k j))` for `i ≠ j`.

`C = c + 1` where `c` is the number of sites the adversary may disclose in addition to one
full domain, and `f` is the number of site outages tolerated in addition to one domain
outage. `k i + k j - min (s i j) (min (k i) (k j))` is the least number of sites that hold
`k i` positions of `i` and `k j` positions of `j` (given `k i ≤ n i` and `k j ≤ n j`).
That these two conditions are exactly privacy and recovery for nested perfect threshold
sharing is the modelling step of the preprint; this file starts from the conditions.

The section `Expansion` writes every count as an explicit sum over the sixteen site types,
and `occupancy_sum` sums the per-site `occupancy` inequality of `Envelope` over all sites.
-/

open Finset

namespace NestedThreshold

section Expansion

theorem sum_powerset_singleton (a : Fin 4) (g : Finset (Fin 4) → ℕ) :
    ∑ t ∈ ({a} : Finset (Fin 4)).powerset, g t = g ∅ + g {a} := by
  rw [← Finset.insert_empty, Finset.sum_powerset_insert (Finset.notMem_empty a),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton, Finset.insert_empty]

/-- A sum over all sixteen site types, written out. -/
theorem sum_site_types (g : Finset (Fin 4) → ℕ) :
    ∑ T, g T = g ∅ + g {0} + g {1} + g {2} + g {3} + g {0, 1} + g {0, 2} + g {0, 3} +
      g {1, 2} + g {1, 3} + g {2, 3} + g {0, 1, 2} + g {0, 1, 3} + g {0, 2, 3} + g {1, 2, 3} +
      g {0, 1, 2, 3} := by
  rw [← Finset.powerset_univ]
  have hu : (Finset.univ : Finset (Fin 4)) = insert 0 (insert 1 (insert 2 (insert 3 ∅))) := by
    decide
  rw [hu]
  simp [Finset.sum_powerset_insert, sum_powerset_singleton]
  omega

end Expansion

/-- A layout: local thresholds and the number of physical sites of each type. -/
structure Layout where
  /-- The local threshold of each domain. -/
  k : Fin 4 → ℕ
  /-- `w T` is the number of sites holding a position of exactly the domains in `T`. -/
  w : Finset (Fin 4) → ℕ

namespace Layout

variable (L : Layout)

/-- The number of positions of domain `i`. -/
def n (i : Fin 4) : ℕ := ∑ T ∈ univ.filter (fun T => i ∈ T), L.w T

/-- The number of sites holding positions of both `i` and `j`. -/
def s (i j : Fin 4) : ℕ := ∑ T ∈ univ.filter (fun T => i ∈ T ∧ j ∈ T), L.w T

/-- The number of physical sites. -/
def sites : ℕ := ∑ T, L.w T

/-- The number of capsule positions. -/
def capsules : ℕ := ∑ i, L.n i

/-- Admissibility: positive thresholds, availability (`f` site outages on top of one domain
outage) and pairwise privacy (`C - 1` disclosed sites on top of one disclosed domain), the
last two in min form. -/
def Admissible (C f : ℕ) : Prop :=
  (∀ i, 0 < L.k i) ∧ (∀ i, L.k i + f ≤ L.n i) ∧
    ∀ i j, i ≠ j → C ≤ L.k i + L.k j - min (L.s i j) (min (L.k i) (L.k j))

theorem s_comm (i j : Fin 4) : L.s i j = L.s j i := by
  simp only [s, and_comm]

theorem n_zero : L.n 0 = L.w {0} + L.w {0, 1} + L.w {0, 2} + L.w {0, 3} + L.w {0, 1, 2} +
    L.w {0, 1, 3} + L.w {0, 2, 3} + L.w {0, 1, 2, 3} := by
  simp [n, Finset.sum_filter, sum_site_types]

theorem n_one : L.n 1 = L.w {1} + L.w {0, 1} + L.w {1, 2} + L.w {1, 3} + L.w {0, 1, 2} +
    L.w {0, 1, 3} + L.w {1, 2, 3} + L.w {0, 1, 2, 3} := by
  simp [n, Finset.sum_filter, sum_site_types]

theorem n_two : L.n 2 = L.w {2} + L.w {0, 2} + L.w {1, 2} + L.w {2, 3} + L.w {0, 1, 2} +
    L.w {0, 2, 3} + L.w {1, 2, 3} + L.w {0, 1, 2, 3} := by
  simp [n, Finset.sum_filter, sum_site_types]

theorem n_three : L.n 3 = L.w {3} + L.w {0, 3} + L.w {1, 3} + L.w {2, 3} + L.w {0, 1, 3} +
    L.w {0, 2, 3} + L.w {1, 2, 3} + L.w {0, 1, 2, 3} := by
  simp [n, Finset.sum_filter, sum_site_types]

theorem s_zero_one : L.s 0 1 = L.w {0, 1} + L.w {0, 1, 2} + L.w {0, 1, 3} +
    L.w {0, 1, 2, 3} := by
  simp [s, Finset.sum_filter, sum_site_types]

theorem s_zero_two : L.s 0 2 = L.w {0, 2} + L.w {0, 1, 2} + L.w {0, 2, 3} +
    L.w {0, 1, 2, 3} := by
  simp [s, Finset.sum_filter, sum_site_types]

theorem s_zero_three : L.s 0 3 = L.w {0, 3} + L.w {0, 1, 3} + L.w {0, 2, 3} +
    L.w {0, 1, 2, 3} := by
  simp [s, Finset.sum_filter, sum_site_types]

theorem s_one_two : L.s 1 2 = L.w {1, 2} + L.w {0, 1, 2} + L.w {1, 2, 3} +
    L.w {0, 1, 2, 3} := by
  simp [s, Finset.sum_filter, sum_site_types]

theorem s_one_three : L.s 1 3 = L.w {1, 3} + L.w {0, 1, 3} + L.w {1, 2, 3} +
    L.w {0, 1, 2, 3} := by
  simp [s, Finset.sum_filter, sum_site_types]

theorem s_two_three : L.s 2 3 = L.w {2, 3} + L.w {0, 2, 3} + L.w {1, 2, 3} +
    L.w {0, 1, 2, 3} := by
  simp [s, Finset.sum_filter, sum_site_types]

theorem sites_eq : L.sites = L.w ∅ + L.w {0} + L.w {1} + L.w {2} + L.w {3} + L.w {0, 1} +
    L.w {0, 2} + L.w {0, 3} + L.w {1, 2} + L.w {1, 3} + L.w {2, 3} + L.w {0, 1, 2} +
    L.w {0, 1, 3} + L.w {0, 2, 3} + L.w {1, 2, 3} + L.w {0, 1, 2, 3} :=
  sum_site_types L.w

theorem capsules_eq : L.capsules = L.n 0 + L.n 1 + L.n 2 + L.n 3 :=
  Fin.sum_univ_four L.n

/-- Capsule positions counted site by site. -/
theorem capsules_eq_sum_card : L.capsules = ∑ T, T.card * L.w T := by
  rw [capsules_eq, n_zero, n_one, n_two, n_three, sum_site_types]
  simp +decide
  omega

/-- Pair incidences counted site by site: a site of type `T` lies in `|T|(|T|-1)/2` of the
six pair counts. -/
theorem pairs_eq_sum_choose :
    L.s 0 1 + L.s 0 2 + L.s 0 3 + L.s 1 2 + L.s 1 3 + L.s 2 3 =
      ∑ T, T.card * (T.card - 1) / 2 * L.w T := by
  rw [s_zero_one, s_zero_two, s_zero_three, s_one_two, s_one_three, s_two_three,
    sum_site_types]
  simp +decide
  omega

/-- The per-site `occupancy` inequalities, summed over all sites. -/
theorem occupancy_sum :
    L.capsules ≤ (L.s 0 1 + L.s 0 2 + L.s 0 3 + L.s 1 2 + L.s 1 3 + L.s 2 3) + L.sites ∧
    2 * L.capsules ≤ (L.s 0 1 + L.s 0 2 + L.s 0 3 + L.s 1 2 + L.s 1 3 + L.s 2 3) +
      3 * L.sites ∧
    3 * L.capsules ≤ (L.s 0 1 + L.s 0 2 + L.s 0 3 + L.s 1 2 + L.s 1 3 + L.s 2 3) +
      6 * L.sites := by
  have site (T : Finset (Fin 4)) :
      T.card * L.w T ≤ T.card * (T.card - 1) / 2 * L.w T + L.w T ∧
      2 * (T.card * L.w T) ≤ T.card * (T.card - 1) / 2 * L.w T + 3 * L.w T ∧
      3 * (T.card * L.w T) ≤ T.card * (T.card - 1) / 2 * L.w T + 6 * L.w T := by
    rcases Nat.eq_zero_or_pos T.card with h | h
    · simp [h]
    · have four : T.card ≤ 4 := by simpa using Finset.card_le_univ T
      obtain ⟨o1, o2, o3⟩ := occupancy T.card h four
      refine ⟨?_, ?_, ?_⟩
      · calc T.card * L.w T ≤ (T.card * (T.card - 1) / 2 + 1) * L.w T :=
              Nat.mul_le_mul_right _ o1
          _ = _ := by ring
      · calc 2 * (T.card * L.w T) = (2 * T.card) * L.w T := by ring
          _ ≤ (T.card * (T.card - 1) / 2 + 3) * L.w T := Nat.mul_le_mul_right _ o2
          _ = _ := by ring
      · calc 3 * (T.card * L.w T) = (3 * T.card) * L.w T := by ring
          _ ≤ (T.card * (T.card - 1) / 2 + 6) * L.w T := Nat.mul_le_mul_right _ o3
          _ = _ := by ring
  rw [pairs_eq_sum_choose, capsules_eq_sum_card, sites]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T _ => (site T).1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T _ => (site T).2.1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T _ => (site T).2.2

/-- Privacy is symmetric in the pair. -/
theorem privacy_symm {C : ℕ} {i j : Fin 4}
    (h : C ≤ L.k i + L.k j - min (L.s i j) (min (L.k i) (L.k j))) :
    C ≤ L.k j + L.k i - min (L.s j i) (min (L.k j) (L.k i)) := by
  rw [L.s_comm j i, min_comm (L.k j) (L.k i), Nat.add_comm (L.k j)]
  exact h

/-- Admissibility from the four positivity, four availability and six unordered privacy
conditions. -/
theorem admissible_of {C f : ℕ}
    (k0 : 0 < L.k 0) (k1 : 0 < L.k 1) (k2 : 0 < L.k 2) (k3 : 0 < L.k 3)
    (a0 : L.k 0 + f ≤ L.n 0) (a1 : L.k 1 + f ≤ L.n 1) (a2 : L.k 2 + f ≤ L.n 2)
    (a3 : L.k 3 + f ≤ L.n 3)
    (p01 : C ≤ L.k 0 + L.k 1 - min (L.s 0 1) (min (L.k 0) (L.k 1)))
    (p02 : C ≤ L.k 0 + L.k 2 - min (L.s 0 2) (min (L.k 0) (L.k 2)))
    (p03 : C ≤ L.k 0 + L.k 3 - min (L.s 0 3) (min (L.k 0) (L.k 3)))
    (p12 : C ≤ L.k 1 + L.k 2 - min (L.s 1 2) (min (L.k 1) (L.k 2)))
    (p13 : C ≤ L.k 1 + L.k 3 - min (L.s 1 3) (min (L.k 1) (L.k 3)))
    (p23 : C ≤ L.k 2 + L.k 3 - min (L.s 2 3) (min (L.k 2) (L.k 3))) :
    L.Admissible C f := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> assumption
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | assumption
    | exact L.privacy_symm p01
    | exact L.privacy_symm p02
    | exact L.privacy_symm p03
    | exact L.privacy_symm p12
    | exact L.privacy_symm p13
    | exact L.privacy_symm p23

end Layout

end NestedThreshold
