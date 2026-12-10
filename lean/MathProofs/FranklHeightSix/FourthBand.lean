import MathProofs.FranklHeightSix.ThirdBand
import MathProofs.FranklHeightSix.FourthBand.Scalar

/-!
# The fourth size band (`EXCLUDE-S3.md`)

A minimum counterexample `F` of height at most six on `n ≥ 8` points does not have `4n + 4`
members (`t = 2n + 2`, the band `k = 2`). Take `x` critical and `y` its partner
(`IsMinimum.exists_bandPair`). The cell counts leave three cases:

* `(N11, N10, N01, N00) = (n - 1, n + 3, n + 3, n - 1)`: `BandPair.not_caseA`;
* `(n - 1, n + 3, n + 2, n)`: `BandPair.not_caseB`;
* `(n, n + 2, n + 2, n)`: the members containing `x` and `y` are the staircase and one more member
  `E`. If `E` misses at most two points this is `BandPair.not_caseC`; otherwise it is the
  exceptional case, whose integer facts (`Exceptional.bounds`) `fourth_case_absurd` refutes.

As in the third band, the bound `n ≥ 8` is the only use of the height-five theorem. Unlike
`EXCLUDE-S3.md`, the proof uses neither the Vučković–Živković twelve-element theorem nor
Vaughan's three-sets theorem (see `FourthBand/Scalar.lean`).
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-- **The fourth band** (`EXCLUDE-S3.md`): a minimum counterexample of height at most six on
`n ≥ 8` points does not have `4n + 4` members. -/
theorem IsMinimum.card_ne_four_mul_add_four (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card) :
    F.card ≠ 4 * (ground F).card + 4 := by
  intro hcard
  obtain ⟨x, y, hp, h1, h2, h3, h4, h5⟩ := hF.exists_bandPair (k := 2) (by omega)
  rcases Nat.lt_or_ge (F.filter (fun A => x ∈ A ∧ y ∈ A)).card (ground F).card with hlt | hge
  · have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card := by omega
    rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 3)
      with h01 | h01
    · exact hp.not_caseB hF (by omega) h11 (by omega) (by omega) (by omega)
    · exact hp.not_caseA hF h8 (by omega) h11 (by omega) (by omega) (by omega)
  · have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card = (ground F).card := by omega
    obtain ⟨E, hEn, hboth⟩ := hp.exists_both_eq_insert hF h11
    rcases Nat.lt_or_ge (ground F \ E).card 3 with hb | hb
    · exact hp.not_caseC hF h8 hEn hboth (by omega) (by omega) (by omega)
        (R := (ground F).card + 1) (c := 2) rfl le_rfl (by omega) (by omega)
    · obtain ⟨d, u, v, W, Wt, T, hB⟩ :=
        Exceptional.bounds ⟨⟨hp, hboth, hEn, hb, h8⟩, by omega, by omega, by omega⟩ hF
          (by norm_num) (R := (ground F).card + 1) rfl
      exact fourth_case_absurd hB.eight_le hB.three_le hB.d_le hB.avg_total hB.weight_gt
        hB.avg_inside hB.quota_two hB.quota_one hB.sq_le (by have := hB.outside; omega)
        hB.incidence hB.trace hB.split

/-- **The first four size bands**: assuming the height-five theorem, a minimum counterexample of
height at most six on `n` points has at least `4n + 6` members. -/
theorem IsMinimum.four_mul_add_six_le (H5 : HeightFive) {F : Finset (Finset ℕ)}
    (hF : IsMinimum 6 F) : 4 * (ground F).card + 6 ≤ F.card := by
  have h4 := hF.four_mul_add_four_le H5
  have h6 := hF.card_ne_four_mul_add_four (hF.counterexample.eight_le_ground H5)
  have heven := hF.even_card
  omega

end FranklHeightSix
