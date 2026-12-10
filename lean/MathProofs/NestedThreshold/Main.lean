import MathProofs.NestedThreshold.Constructions
import Mathlib.Order.Bounds.Defs

/-!
# Exact capsule and site frontier for four nested threshold domains

The headline of PR #137 (`research/dossiers/nested-threshold-site-frontier/`):

* `frontier` (`GENERIC.md`): for `C ≥ 12` and `2f ≤ C`, fewer than `C + f` sites carry no
  admissible layout, and for `U ≥ C + f` the least number of capsule positions on at most `U`
  sites is `optimum C f U`: `3C + 1 + 4f` below `C + 2f` sites and
  `min (3C + 4f) (max (2C + C % 2 + 4f) (max ⌈(B - U)/2⌉ (B - 3U)))` from there on, where
  `B = 6C + 12f`. `frontier_of_three_le` proves the same for every `C ≥ 3`.
* `frontier_64_6` (`FRONTIER.md`, the title result: `c = 63` disclosed sites, so `C = 64`,
  and `f = 6`): no layout on fewer than 70 sites, and the table `table` from 70 on.
  `frontier_64_6_at_130` and `unrestricted_64_6` are the two sentences of the PR body: 130
  sites need exactly 163 capsules; 152 is the unrestricted minimum and requires 152 sites.

`Layout.Admissible` is the min-form statement of privacy against one full domain plus
`C - 1` sites and recovery after one domain outage plus `f` site outages (see `Layout`).
-/

namespace NestedThreshold

/-- The capsule counts of admissible layouts on at most `U` sites. -/
def feasible (C f U : ℕ) : Set ℕ :=
  {M | ∃ L : Layout, L.Admissible C f ∧ L.sites ≤ U ∧ L.capsules = M}

/-- The generic frontier, for every `C ≥ 3`. -/
theorem frontier_of_three_le {C f U : ℕ} (hC : 3 ≤ C) (hf : 2 * f ≤ C) :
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

/-- **Generic frontier** (`GENERIC.md`). For `C ≥ 12` (`C - 1` disclosed sites) and
`2f ≤ C` (`f` site outages): no admissible layout fits on fewer than `C + f` sites, and on at
most `U ≥ C + f` sites the least capsule count is `optimum C f U`. -/
theorem frontier {C f U : ℕ} (hC : 12 ≤ C) (hf : 2 * f ≤ C) :
    (U < C + f → feasible C f U = ∅) ∧
      (C + f ≤ U → IsLeast (feasible C f U) (optimum C f U)) :=
  frontier_of_three_le (by omega) hf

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

/-- **Title result** (`FRONTIER.md`): `c = 63` disclosed sites (`C = 64`) and `f = 6` site
outages. Fewer than 70 sites are infeasible; from 70 sites on, the least capsule count is
`table U`. -/
theorem frontier_64_6 (U : ℕ) :
    (U < 70 → feasible 64 6 U = ∅) ∧ (70 ≤ U → IsLeast (feasible 64 6 U) (table U)) := by
  obtain ⟨h1, h2⟩ := frontier (C := 64) (f := 6) (U := U) (by norm_num) (by norm_num)
  exact ⟨h1, fun hU => optimum_64_6 U ▸ h2 hU⟩

/-- 130 sites need exactly 163 capsules. -/
theorem frontier_64_6_at_130 : IsLeast (feasible 64 6 130) 163 :=
  (frontier_64_6 130).2 (by norm_num)

/-- 152 capsules is the minimum over all site counts, and it requires 152 sites. -/
theorem unrestricted_64_6 :
    IsLeast {M | ∃ L : Layout, L.Admissible 64 6 ∧ L.capsules = M} 152 ∧
      ∀ L : Layout, L.Admissible 64 6 → L.capsules ≤ 152 → 152 ≤ L.sites := by
  have low (L : Layout) (hL : L.Admissible 64 6) : table L.sites ≤ L.capsules := by
    rw [← optimum_64_6]
    exact (Layout.lower_bound (by norm_num) (by norm_num) hL le_rfl).2
  refine ⟨⟨?_, ?_⟩, fun L hL hc => ?_⟩
  · obtain ⟨L, hL, -, hc⟩ := ((frontier_64_6 152).2 (by norm_num)).1
    exact ⟨L, hL, hc⟩
  · rintro M ⟨L, hL, rfl⟩
    have := low L hL
    unfold table at this
    split_ifs at this <;> omega
  · have := low L hL
    unfold table at this
    split_ifs at this <;> omega

end NestedThreshold
