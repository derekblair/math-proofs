import MathProofs.FranklHeightSix.ThirdBand.Regular
import MathProofs.FranklHeightSix.ThirdBand.Exceptional

/-!
# The third size band (`EXCLUDE-NEXT.md`)

A minimum counterexample `F` of height at most six on `n ≥ 8` points does not have `4n + 2`
members (`t = 2n + 1`). Take `x` critical and `y` its partner (`IsMinimum.exists_thirdPair`).
The cell counts leave three cases:

* `(N11, N10, N01, N00) = (n - 1, n + 2, n + 2, n - 1)`: `ThirdPair.not_caseA`;
* `(n - 1, n + 2, n + 1, n)`: `ThirdPair.not_caseB`;
* `(n, n + 1, n + 1, n)`: the members containing `x` and `y` are the staircase and one more member
  `E` (`ThirdPair.exists_both_eq_insert`). If `E` misses at most three points this is
  `ThirdPair.not_caseC`; otherwise it is the exceptional case, `Exceptional.false`.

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
  obtain ⟨x, y, hp, h1, h2, h3, h4, h5⟩ := hF.exists_thirdPair hcard
  rcases Nat.lt_or_ge (F.filter (fun A => x ∈ A ∧ y ∈ A)).card (ground F).card with hlt | hge
  · have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card := by omega
    rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 2)
      with h01 | h01
    · exact hp.not_caseB hF h8 h11 (by omega) (by omega) (by omega)
    · exact hp.not_caseA hF h8 h11 (by omega) (by omega) (by omega)
  · have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card = (ground F).card := by omega
    obtain ⟨E, hEn, hboth⟩ := hp.exists_both_eq_insert hF h11
    rcases Nat.lt_or_ge (ground F \ E).card 4 with hb | hb
    · exact hp.not_caseC hF h8 hEn hboth (by omega) (by omega) (by omega) (by omega)
    · exact Exceptional.false ⟨hp, by omega, by omega, by omega, hboth, hEn, hb, h8⟩ hF

/-- **The first three size bands**: assuming the height-five theorem, a minimum counterexample of
height at most six on `n` points has at least `4n + 4` members. -/
theorem IsMinimum.four_mul_add_four_le (H5 : HeightFive) {F : Finset (Finset ℕ)}
    (hF : IsMinimum 6 F) : 4 * (ground F).card + 4 ≤ F.card := by
  have h2 := hF.four_mul_add_two_le H5
  have h3 := hF.card_ne_four_mul_add_two (hF.counterexample.eight_le_ground H5)
  have heven := hF.even_card
  omega

end FranklHeightSix
