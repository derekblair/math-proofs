import MathProofs.NestedThreshold.Constructions
import MathProofs.NestedThreshold.Placement
import Mathlib.Order.Bounds.Defs

/-!
# Exact capsule and site frontier for four nested threshold domains

The headline of PR #137 (`research/dossiers/nested-threshold-site-frontier/`), with `c`
disclosed sites, `f` site outages, `C = c + 1` and `B = 6C + 12f`:

* `frontier` (`GENERIC.md`): for `c ≥ 11` and `2f ≤ c + 1`, no valid placement fits on fewer
  than `C + f` sites, and on at most `U ≥ C + f` sites the least number of capsule positions
  is `optimum C f U`. That is `3C + 1 + 4f` below `C + 2f` sites, and
  `min (3C + 4f) (max (2C + C % 2 + 4f) (max ⌈(B - U)/2⌉ (B - 3U)))` from there on.
* `frontier_63_6` (`FRONTIER.md`, the title result, `c = 63` and `f = 6`): fewer than 70
  sites are infeasible, and from 70 on the least count is `table U`. `frontier_63_6_at_130`,
  `unrestricted_63_6` and `unrestricted_63_6_sites` are the PR body's two sentences: 130
  sites need exactly 163 capsules; 152 is the unrestricted minimum and requires 152 sites.

A placement (`Placement`) puts each domain's positions on actual sites. It is valid when its
thresholds are positive, one disclosed domain plus `c` disclosed sites never reach three
domains, and one domain outage plus `f` site outages leave the other three recoverable.
`placements_eq` identifies the capsule counts of valid placements with those of admissible
layouts (`feasible`, with `C = c + 1`). The frontier holds for every `C ≥ 3`, for layouts
(`layout_frontier`) and for placements (`frontier_of_two_le`); `frontier` keeps the hypothesis
`C ≥ 12` of `GENERIC.md`.
-/

namespace NestedThreshold

/-! ### Layouts -/

/-- The capsule counts of admissible layouts on at most `U` sites. -/
def feasible (C f U : ℕ) : Set ℕ :=
  {M | ∃ L : Layout, L.Admissible C f ∧ L.sites ≤ U ∧ L.capsules = M}

/-- The frontier for layouts, for every `C ≥ 3` and `2f ≤ C`. -/
theorem layout_frontier {C f U : ℕ} (hC : 3 ≤ C) (hf : 2 * f ≤ C) :
    (U < C + f → feasible C f U = ∅) ∧
      (C + f ≤ U → IsLeast (feasible C f U) (optimum C f U)) := by
  refine ⟨fun hU => ?_, fun hU => ⟨?_, ?_⟩⟩
  · ext M
    simp only [feasible, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨L, hL, hs, -⟩
    have := (Layout.lower_bound (by omega) hf hL hs).1
    omega
  · obtain ⟨L, hL, hs, hc⟩ := attain hC hf hU
    exact ⟨L, hL, hs, hc⟩
  · rintro M ⟨L, hL, hs, rfl⟩
    exact (Layout.lower_bound (by omega) hf hL hs).2

/-! ### Placements -/

/-- The capsule counts of valid placements on at most `U` sites. -/
def placements (c f U : ℕ) : Set ℕ :=
  {M | ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (A : Placement S),
    A.Valid c f ∧ Fintype.card S ≤ U ∧ A.capsules = M}

/-- Valid placements and admissible layouts have the same capsule counts on `U` sites. -/
theorem placements_eq (c f U : ℕ) : placements c f U = feasible (c + 1) f U := by
  ext M
  constructor
  · rintro ⟨S, _, _, A, hA, hS, rfl⟩
    exact ⟨A.layout, A.layout_admissible.2 hA, by rw [A.layout_sites]; exact hS,
      A.layout_capsules⟩
  · rintro ⟨L, hL, hs, rfl⟩
    refine ⟨_, inferInstance, inferInstance, L.placement, ?_, ?_, ?_⟩
    · rw [← Placement.layout_admissible, L.placement_layout]; exact hL
    · rw [← Placement.layout_sites, L.placement_layout]; exact hs
    · rw [← Placement.layout_capsules, L.placement_layout]

/-- **Lower bound for placements**, on sites of any type: a valid placement on at most `U`
sites needs `C + f ≤ U` and has at least `optimum C f U` capsule positions, `C = c + 1`. -/
theorem Placement.lower_bound {S : Type*} [Fintype S] [DecidableEq S] {c f U : ℕ}
    (hf : 2 * f ≤ c + 1) (A : Placement S) (hA : A.Valid c f) (hU : Fintype.card S ≤ U) :
    c + 1 + f ≤ U ∧ optimum (c + 1) f U ≤ A.capsules := by
  have h := Layout.lower_bound (C := c + 1) (U := U) (by omega) hf (A.layout_admissible.2 hA)
    (by rw [A.layout_sites]; exact hU)
  rwa [A.layout_capsules] at h

/-- The frontier for placements, for every `c ≥ 2` (`C = c + 1 ≥ 3`) and `2f ≤ c + 1`. -/
theorem frontier_of_two_le {c f U : ℕ} (hc : 2 ≤ c) (hf : 2 * f ≤ c + 1) :
    (U < c + 1 + f → placements c f U = ∅) ∧
      (c + 1 + f ≤ U → IsLeast (placements c f U) (optimum (c + 1) f U)) := by
  rw [placements_eq]
  exact layout_frontier (by omega) hf

/-- **Generic frontier** (`GENERIC.md`). For `c ≥ 11` disclosed sites (`C = c + 1 ≥ 12`) and
`f` site outages with `2f ≤ C`: no valid placement fits on fewer than `C + f` sites, and on at
most `U ≥ C + f` sites the least number of capsule positions is `optimum C f U`. -/
theorem frontier {c f U : ℕ} (hc : 11 ≤ c) (hf : 2 * f ≤ c + 1) :
    (U < c + 1 + f → placements c f U = ∅) ∧
      (c + 1 + f ≤ U → IsLeast (placements c f U) (optimum (c + 1) f U)) :=
  frontier_of_two_le (by omega) hf

/-! ### The title instance: `c = 63`, `f = 6` -/

/-- The table of `FRONTIER.md`, verbatim from the dossier's `PhysicalFrontier.optimum`:
217 up to 75 sites, 216 for 76–80, `456 - 3U` for 81–91, `⌈(456 - U)/2⌉` for 92–151, and 152
from 152 sites on. -/
def table (u : ℕ) : ℕ :=
  if u < 76 then 217 else
  if u ≤ 80 then 216 else
  if u ≤ 91 then 456 - 3*u else
  if u ≤ 151 then (457-u)/2 else 152

theorem optimum_64_6 (u : ℕ) : optimum 64 6 u = table u := by
  unfold optimum low table
  split_ifs <;> omega

/-- **Title result** (`FRONTIER.md`): `c = 63` disclosed sites and `f = 6` site outages.
Fewer than 70 sites are infeasible; on at most `U ≥ 70` sites the least number of capsule
positions is `table U`. -/
theorem frontier_63_6 (U : ℕ) :
    (U < 70 → placements 63 6 U = ∅) ∧ (70 ≤ U → IsLeast (placements 63 6 U) (table U)) := by
  obtain ⟨h1, h2⟩ := frontier (c := 63) (f := 6) (U := U) (by norm_num) (by norm_num)
  exact ⟨h1, fun hU => optimum_64_6 U ▸ h2 hU⟩

/-- 130 sites need exactly 163 capsule positions. -/
theorem frontier_63_6_at_130 : IsLeast (placements 63 6 130) 163 :=
  (frontier_63_6 130).2 (by norm_num)

theorem table_le_capsules {S : Type*} [Fintype S] [DecidableEq S] (A : Placement S)
    (hA : A.Valid 63 6) : table (Fintype.card S) ≤ A.capsules := by
  rw [← optimum_64_6]
  exact (A.lower_bound (by norm_num) hA le_rfl).2

/-- 152 capsule positions is the minimum over all site counts. -/
theorem unrestricted_63_6 :
    IsLeast {M | ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (A : Placement S),
      A.Valid 63 6 ∧ A.capsules = M} 152 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, i1, i2, A, hA, -, hc⟩ := ((frontier_63_6 152).2 (by norm_num)).1
    exact ⟨S, i1, i2, A, hA, hc⟩
  · rintro M ⟨S, _, _, A, hA, rfl⟩
    have := table_le_capsules A hA
    unfold table at this
    split_ifs at this <;> omega

/-- 152 capsule positions require 152 sites. -/
theorem unrestricted_63_6_sites {S : Type*} [Fintype S] [DecidableEq S] (A : Placement S)
    (hA : A.Valid 63 6) (hc : A.capsules ≤ 152) : 152 ≤ Fintype.card S := by
  have := table_le_capsules A hA
  unfold table at this
  split_ifs at this <;> omega

end NestedThreshold
