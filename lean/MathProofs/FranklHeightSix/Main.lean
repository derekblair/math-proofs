import MathProofs.FranklHeightSix.ThirdBand

/-!
# Main results for PR #138

PR #138 claims (`Headline`) that every minimum counterexample of height at most six on `n`
points has `|F| ≥ 4n + 10`. Writing `|F| = 2t`, it excludes six size bands above Tian's floor
`t ≥ 2n - 1`. This development proves:

* `tian_bound`: `|F| ≥ 4n - 2` (Tian, Proposition 2.5), unconditionally;
* `floor_bound`: `|F| ≥ 4n + 2` (bands `t = 2n - 1, 2n`, `EXCLUDE-FLOOR.md`), assuming the
  height-five theorem `HeightFive`, as the PR does;
* `third_band_bound`: `|F| ≥ 4n + 4` (band `t = 2n + 1`, `EXCLUDE-NEXT.md`), assuming
  `HeightFive`;
* `headline_of_remainingBandsExcluded`: `Headline` follows from `HeightFive` together with
  `RemainingBandsExcluded`, the exclusion of the three remaining bands `t = 2n + 2, 2n + 3, 2n + 4`.

`RemainingBandsExcluded` is the exact remaining gap. The PR argues it on paper in
`EXCLUDE-S3.md`, `s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md`, with the Vučković–Živković
12-element theorem, Vaughan's three-sets theorem and exact C++ censuses as further inputs. None
of that is formalized here.
-/

namespace FranklHeightSix

/-- Tian's floor: a minimum counterexample of height at most six on `n` points has
`|F| ≥ 4n - 2` (`t ≥ 2n - 1`). -/
theorem tian_bound {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F) :
    4 * (ground F).card ≤ F.card + 2 :=
  hF.tian_bound

/-- **The first two size bands** (`EXCLUDE-FLOOR.md`): assuming the height-five theorem, a minimum
counterexample of height at most six on `n` points has `|F| ≥ 4n + 2`. -/
theorem floor_bound (H5 : HeightFive) {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F) :
    4 * (ground F).card + 2 ≤ F.card :=
  hF.four_mul_add_two_le H5

/-- **The third size band** (`EXCLUDE-NEXT.md`): assuming the height-five theorem, a minimum
counterexample of height at most six on `n` points has `|F| ≥ 4n + 4`. -/
theorem third_band_bound (H5 : HeightFive) {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F) :
    4 * (ground F).card + 4 ≤ F.card :=
  hF.four_mul_add_four_le H5

/-- The three size bands `|F| = 4n + 4, 4n + 6, 4n + 8` (`t = 2n + 2, 2n + 3, 2n + 4`) that
PR #138 excludes in `EXCLUDE-S3.md`, `s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md`. This is the part
of the headline not formalized here. -/
def RemainingBandsExcluded : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F →
    F.card ≠ 4 * (ground F).card + 4 ∧ F.card ≠ 4 * (ground F).card + 6 ∧
      F.card ≠ 4 * (ground F).card + 8

/-- The headline reduces to the three remaining bands: with the height-five theorem, excluding
`t = 2n + 2, 2n + 3, 2n + 4` gives `|F| ≥ 4n + 10`. -/
theorem headline_of_remainingBandsExcluded (H5 : HeightFive) (hR : RemainingBandsExcluded) :
    Headline := by
  intro F hF
  have h1 := third_band_bound H5 hF
  have heven := hF.even_card
  obtain ⟨h4, h6, h8⟩ := hR F hF
  omega

end FranklHeightSix
