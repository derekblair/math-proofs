import MathProofs.FranklHeightSix.FourthBand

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
* `fourth_band_bound`: `|F| ≥ 4n + 6` (band `t = 2n + 2`, `EXCLUDE-S3.md`), assuming
  `HeightFive` only. The PR's argument for this band also uses the Vučković–Živković 12-element
  theorem and Vaughan's three-sets theorem; the proof here needs neither;
* `headline_of_lastTwoBandsExcluded`: `Headline` follows from `HeightFive` together with
  `LastTwoBandsExcluded`, the exclusion of the two remaining bands `t = 2n + 3, 2n + 4`.

`LastTwoBandsExcluded` is the exact remaining gap. The PR argues it on paper in
`s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md`, with the Vučković–Živković theorem, Vaughan's
theorem and exact C++ censuses as further inputs. None of that is formalized here.
`remainingBandsExcluded_iff` records that, given `HeightFive`, this gap is equivalent to the
three-band gap `RemainingBandsExcluded` of the first tranche.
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

/-- **The fourth size band** (`EXCLUDE-S3.md`): assuming the height-five theorem, a minimum
counterexample of height at most six on `n` points has `|F| ≥ 4n + 6`. -/
theorem fourth_band_bound (H5 : HeightFive) {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F) :
    4 * (ground F).card + 6 ≤ F.card :=
  hF.four_mul_add_six_le H5

/-- The three size bands `|F| = 4n + 4, 4n + 6, 4n + 8` (`t = 2n + 2, 2n + 3, 2n + 4`) that
PR #138 excludes in `EXCLUDE-S3.md`, `s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md`: the gap left by the
first tranche. -/
def RemainingBandsExcluded : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F →
    F.card ≠ 4 * (ground F).card + 4 ∧ F.card ≠ 4 * (ground F).card + 6 ∧
      F.card ≠ 4 * (ground F).card + 8

/-- The two size bands `|F| = 4n + 6, 4n + 8` (`t = 2n + 3, 2n + 4`) that PR #138 excludes in
`s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md`. This is the part of the headline not formalized
here. -/
def LastTwoBandsExcluded : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F →
    F.card ≠ 4 * (ground F).card + 6 ∧ F.card ≠ 4 * (ground F).card + 8

/-- The headline reduces to the two remaining bands: with the height-five theorem, excluding
`t = 2n + 3, 2n + 4` gives `|F| ≥ 4n + 10`. -/
theorem headline_of_lastTwoBandsExcluded (H5 : HeightFive) (hR : LastTwoBandsExcluded) :
    Headline := by
  intro F hF
  have h1 := fourth_band_bound H5 hF
  have heven := hF.even_card
  obtain ⟨h6, h8⟩ := hR F hF
  omega

/-- Given the height-five theorem, the first tranche's gap `RemainingBandsExcluded` is equivalent
to `LastTwoBandsExcluded`: the band `t = 2n + 2` is now proved. -/
theorem remainingBandsExcluded_iff (H5 : HeightFive) :
    RemainingBandsExcluded ↔ LastTwoBandsExcluded := by
  refine ⟨fun h F hF => (h F hF).2, fun h F hF => ⟨?_, (h F hF).1, (h F hF).2⟩⟩
  have := fourth_band_bound H5 hF
  omega

/-- The first tranche's reduction: with the height-five theorem, excluding
`t = 2n + 2, 2n + 3, 2n + 4` gives `|F| ≥ 4n + 10`. -/
theorem headline_of_remainingBandsExcluded (H5 : HeightFive) (hR : RemainingBandsExcluded) :
    Headline :=
  headline_of_lastTwoBandsExcluded H5 ((remainingBandsExcluded_iff H5).1 hR)

end FranklHeightSix
