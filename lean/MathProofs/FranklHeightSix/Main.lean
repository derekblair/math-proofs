import MathProofs.FranklHeightSix.SixthBand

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
* `fifth_band_bound`: `|F| ≥ 4n + 8` (band `t = 2n + 3`, `s4/EXCLUDE-S4.md`), assuming
  `HeightFive`, the Vučković–Živković theorem `FranklTwelve` (for `n ≥ 13`, as in the PR) and
  `FifthBandRest`, the two cases of that band not formalized here;
* `headline_of_bandRests`: `Headline` follows from `HeightFive`, `FranklTwelve`, `FifthBandRest`
  and `SixthBandRest`, the four cases of the band `t = 2n + 4` not formalized here.

`FifthBandRest` and `SixthBandRest` are the exact remaining gap. Both are stated for the critical
pairs of the proof (`CriticalPair`): `x` critical and `y` in more than half of the members
avoiding `x`. They bound how many members contain both or neither of `x` and `y`. The PR argues
the excluded cases on paper in `s4/` and `s5/`, with Vaughan's theorem and exact C++ censuses as
further inputs. None of that is formalized here. `bandRests_of_lastTwoBandsExcluded` shows the
gap is implied by `LastTwoBandsExcluded`, the gap after the fourth band, which in turn is
equivalent, given `HeightFive`, to the first tranche's gap `RemainingBandsExcluded`
(`remainingBandsExcluded_iff`).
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
`s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md`: the gap after the fourth band. Parts of both bands are
formalized below, and `bandRests_of_lastTwoBandsExcluded` shows that what remains of them is
implied by this. -/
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

/-- The part of the fifth band (`|F| = 4n + 6`, `t = 2n + 3`) not formalized here: every critical
pair has `N11 + N00 ≤ 2n`. Writing `N11 = n - 1 + p` and `N00 = n - 1 + p + q`, this excludes the
cases `(p, q) = (1, 1)` (`s4/ONE-EXCEPTION.md`, `q = 1`) and `(2, 0)` (`s4/ONE-LARGE-REALIZED.md`,
`INCOMPARABLE.md`, `NESTED-BOTH.md`). -/
def FifthBandRest : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F → ∀ x y, CriticalPair F x y 3 →
    (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card ≤
      2 * (ground F).card

/-- The part of the sixth band (`|F| = 4n + 8`, `t = 2n + 4`) not formalized here: every critical
pair has `N11 + N00 < 2n`. This excludes the cases `(p, q) = (0, 2)`, `(1, 0)`, `(1, 1)` and
`(2, 0)` (`s5/S5-NESTED-AND-ONE.md`, `S5-ONE-EXCEPTION.md`, `S5-INCOMPARABLE.md`). -/
def SixthBandRest : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F → ∀ x y, CriticalPair F x y 4 →
    (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card <
      2 * (ground F).card

/-- **The fifth size band, except two cases** (`s4/EXCLUDE-S4.md`): assuming the height-five and
Vučković–Živković theorems and `FifthBandRest`, a minimum counterexample of height at most six on
`n` points has `|F| ≥ 4n + 8`. -/
theorem fifth_band_bound (H5 : HeightFive) (VZ : FranklTwelve) (h5 : FifthBandRest)
    {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F) : 4 * (ground F).card + 8 ≤ F.card := by
  have h4 := fourth_band_bound H5 hF
  have h := hF.card_ne_four_mul_add_six (hF.counterexample.thirteen_le_ground VZ) (h5 F hF)
  have heven := hF.even_card
  omega

/-- **The headline from the remaining cases**: with the height-five and Vučković–Živković
theorems, `FifthBandRest` and `SixthBandRest` give `|F| ≥ 4n + 10`. -/
theorem headline_of_bandRests (H5 : HeightFive) (VZ : FranklTwelve) (h5 : FifthBandRest)
    (h6 : SixthBandRest) : Headline := by
  intro F hF
  have h1 := fifth_band_bound H5 VZ h5 hF
  have h13 := hF.counterexample.thirteen_le_ground VZ
  have h := hF.card_ne_four_mul_add_eight (by omega) (h6 F hF)
  have heven := hF.even_card
  omega

/-- The remaining cases are implied by the gap after the fourth band: a critical pair of the band
`k` has `|F| = 4n + 2k`, which `LastTwoBandsExcluded` rules out for `k = 3, 4`. -/
theorem bandRests_of_lastTwoBandsExcluded (h : LastTwoBandsExcluded) :
    FifthBandRest ∧ SixthBandRest := by
  refine ⟨fun F hF x y hc => ?_, fun F hF x y hc => ?_⟩
  · exact ((h F hF).1 (by have := hc.card; omega)).elim
  · exact ((h F hF).2 (by have := hc.card; omega)).elim

end FranklHeightSix
