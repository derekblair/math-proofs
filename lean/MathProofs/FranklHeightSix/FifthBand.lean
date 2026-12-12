import MathProofs.FranklHeightSix.FourthBand
import MathProofs.FranklHeightSix.FifthBand.Scalar

/-!
# The fifth size band, except two cases (`s4/EXCLUDE-S4.md`)

The band `|F| = 4n + 6` (`t = 2n + 3`, `k = 3`). Take `x` critical and `y` its partner
(`IsMinimum.exists_bandPair`), and write `N11 = n - 1 + p`, `N00 = n - 1 + p + q`, so `p + q ≤ 2`.

* `p = 0` (`F11` is the staircase, `BandPair.fifth_stair_absurd`): `q = 0` is
  `BandPair.not_caseA`, `q = 1` is `BandPair.not_caseB` (`2k + 4 = 10 ≤ n`) and `q = 2` is
  `BandPair.not_caseD`.
* `p = 1`, `q = 0` (`BandPair.fifth_one_absurd`): the members containing `x` and `y` are the
  staircase and one more member `E`. If `E` misses at most two points this is
  `BandPair.not_caseC`. Otherwise it is the exceptional case, whose integer facts
  (`Exceptional.bounds`) `fifth_case_absurd` refutes for `n ≥ 13`.
* `(p, q) = (1, 1)` and `(2, 0)`, that is `N11 + N00 > 2n`: not treated here. The case `(1, 1)`
  (`s4/ONE-EXCEPTION.md`, `q = 1`) is proved in `Band/OneOne.lean`, given at most two
  three-element members through each point (`CriticalPair.card_add_le_of_le`). In the case
  `(2, 0)` the configurations with at most one large cross union are proved impossible in
  `Band/TwoZero.lean` and `LastBands.lean` (`CriticalPair.two_large_crosses`); those with two are
  not formalized. The PR treats the case in `s4/ONE-LARGE-REALIZED.md`, `INCOMPARABLE.md`,
  `NESTED-BOTH.md`, `ASYMPTOTIC.md` and `FINITE-METHOD.md` (`p = 2`), using Vaughan's theorem and
  exact C++ censuses.

`IsMinimum.card_ne_four_mul_add_six` therefore assumes `n ≥ 13`, which the PR takes from the
Vučković–Živković theorem (`Counterexample.thirteen_le_ground`), and `N11 + N00 ≤ 2n` for every
critical pair.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace BandPair

variable {x y : α}

/-- **The three staircase cases** (`p = 0`) of the fifth band, on `n ≥ 13` points. -/
theorem fifth_stair_absurd (hp : BandPair F x y 3) (hF : IsMinimum 6 F)
    (h13 : 13 ≤ (ground F).card)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card)
    (h1 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∈ A ∧ y ∉ A)).card =
      2 * (ground F).card + 3)
    (h2 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card =
      2 * (ground F).card + 3)
    (h3 : 2 * (ground F).card + 3 < 2 * (F.filter (fun A => x ∉ A ∧ y ∈ A)).card)
    (h4 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ≤
      2 * (ground F).card + 3) : False := by
  have h8 : 8 ≤ (ground F).card := by omega
  rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 3)
    with h01 | h01
  · exact hp.not_caseD hF h8 (by norm_num) (by norm_num; omega) h11 (by omega) (by omega)
      (by omega)
  · rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 4)
      with h01' | h01'
    · exact hp.not_caseB hF (by omega) h11 (by omega) (by omega) (by omega)
    · exact hp.not_caseA hF h8 (by omega) h11 (by omega) (by omega) (by omega)

/-- **The case `(p, q) = (1, 0)`** of the fifth band (`s4/EXCLUDE-S4.md`), on `n ≥ 13` points. -/
theorem fifth_one_absurd (hp : BandPair F x y 3) (hF : IsMinimum 6 F)
    (h13 : 13 ≤ (ground F).card)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + 3)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + 3)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card) : False := by
  have h8 : 8 ≤ (ground F).card := by omega
  obtain ⟨E, hEn, hboth⟩ := hp.exists_both_eq_insert hF h11
  rcases Nat.lt_or_ge (ground F \ E).card 3 with hb | hb
  · exact hp.not_caseC hF h8 hEn hboth h10 h01 h00 (R := (ground F).card + 2) (c := 2) rfl le_rfl
      (by omega) (by omega)
  · obtain ⟨d, u, v, W, Wt, T, hB⟩ :=
      Exceptional.bounds ⟨⟨hp, hboth, hEn, hb, h8⟩, h10, h01, h00⟩ hF le_rfl
        (R := (ground F).card + 2) rfl
    exact fifth_case_absurd h13 hB.three_le hB.d_le hB.avg_total hB.weight_gt hB.avg_inside
      hB.quota_two hB.quota_one hB.sq_le (by have := hB.outside; omega) hB.incidence hB.trace
      hB.split

end BandPair

/-- **The fifth band, except two cases** (`s4/EXCLUDE-S4.md`): a minimum counterexample of
height at most six on `n ≥ 13` points, all of whose critical pairs have `N11 + N00 ≤ 2n`, does not
have `4n + 6` members. -/
theorem IsMinimum.card_ne_four_mul_add_six (hF : IsMinimum 6 F) (h13 : 13 ≤ (ground F).card)
    (hrest : ∀ x y, CriticalPair F x y 3 →
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card ≤
        2 * (ground F).card) :
    F.card ≠ 4 * (ground F).card + 6 := by
  intro hcard
  obtain ⟨x, y, hp, h1, h2, h3, h4, h5⟩ := hF.exists_bandPair (k := 3) (by omega)
  have h6 := hrest x y ⟨hp, h1, h3⟩
  rcases Nat.lt_or_ge (F.filter (fun A => x ∈ A ∧ y ∈ A)).card (ground F).card with hlt | hge
  · exact hp.fifth_stair_absurd hF h13 (by omega) h1 h2 h3 h4
  · exact hp.fifth_one_absurd hF h13 (by omega) (by omega) (by omega) (by omega)

end FranklHeightSix
