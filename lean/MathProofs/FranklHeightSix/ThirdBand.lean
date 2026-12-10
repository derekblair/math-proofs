import MathProofs.FranklHeightSix.Band.Regular
import MathProofs.FranklHeightSix.Band.Exceptional
import MathProofs.FranklHeightSix.ThirdBand.Scalar

/-!
# The third size band (`EXCLUDE-NEXT.md`)

A minimum counterexample `F` of height at most six on `n ≥ 8` points does not have `4n + 2`
members (`t = 2n + 1`, the band `k = 1`). Take `x` critical and `y` its partner
(`IsMinimum.exists_bandPair`). The cell counts leave three cases:

* `(N11, N10, N01, N00) = (n - 1, n + 2, n + 2, n - 1)`: `BandPair.not_caseA`;
* `(n - 1, n + 2, n + 1, n)`: `BandPair.not_caseB`;
* `(n, n + 1, n + 1, n)`: the members containing `x` and `y` are the staircase and one more member
  `E` (`BandPair.exists_both_eq_insert`). If `E` misses at most three points this is
  `BandPair.not_caseC`; otherwise it is the exceptional case, whose integer facts
  (`Exceptional.bounds`) `hard_case_absurd` refutes.

The bound `n ≥ 8` is where the height-five theorem enters (`Counterexample.eight_le_ground`); the
case analysis itself uses only height at most six.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-- **The third band** (`EXCLUDE-NEXT.md`): a minimum counterexample of height at most six on
`n ≥ 8` points does not have `4n + 2` members. -/
theorem IsMinimum.card_ne_four_mul_add_two (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card) :
    F.card ≠ 4 * (ground F).card + 2 := by
  intro hcard
  obtain ⟨x, y, hp, h1, h2, h3, h4, h5⟩ := hF.exists_bandPair (k := 1) (by omega)
  rcases Nat.lt_or_ge (F.filter (fun A => x ∈ A ∧ y ∈ A)).card (ground F).card with hlt | hge
  · have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card := by omega
    rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 2)
      with h01 | h01
    · exact hp.not_caseB hF h8 (by norm_num) h11 (by omega) (by omega) (by omega)
    · exact hp.not_caseA hF h8 (by omega) h11 (by omega) (by omega) (by omega)
  · have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card = (ground F).card := by omega
    obtain ⟨E, hEn, hboth⟩ := hp.exists_both_eq_insert hF h11
    rcases Nat.lt_or_ge (ground F \ E).card 4 with hb | hb
    · exact hp.not_caseC hF h8 hEn hboth (by omega) (by omega) (by omega) (R := (ground F).card)
        (c := 3) rfl (by norm_num) (by omega) (by omega)
    · obtain ⟨d, u, v, W, Wt, T, hB⟩ :=
        Exceptional.bounds ⟨hp, by omega, by omega, by omega, hboth, hEn, by omega, h8⟩ hF
          (by norm_num) (R := (ground F).card) rfl
      exact hard_case_absurd hB.eight_le hb hB.d_le hB.u_le hB.v_le hB.avg_total hB.weight_gt
        hB.avg_inside hB.quota_two hB.quota_one hB.sq_le (by have := hB.outside; omega)
        hB.incidence (hB.split.imp id And.left)

/-- **The first three size bands**: assuming the height-five theorem, a minimum counterexample of
height at most six on `n` points has at least `4n + 4` members. -/
theorem IsMinimum.four_mul_add_four_le (H5 : HeightFive) {F : Finset (Finset ℕ)}
    (hF : IsMinimum 6 F) : 4 * (ground F).card + 4 ≤ F.card := by
  have h2 := hF.four_mul_add_two_le H5
  have h3 := hF.card_ne_four_mul_add_two (hF.counterexample.eight_le_ground H5)
  have heven := hF.even_card
  omega

end FranklHeightSix
