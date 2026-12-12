import MathProofs.FranklHeightSix.FifthBand
import MathProofs.FranklHeightSix.SixthBand.Scalar

/-!
# The sixth size band, four cases (`s5/EXCLUDE-S5.md`)

The band `|F| = 4n + 8` (`t = 2n + 4`, `k = 4`). With `x` critical, `y` its partner,
`N11 = n - 1 + p` and `N00 = n - 1 + p + q` (`p + q ≤ 2`):

* `p = 0` (`F11` is the staircase), closing as in the fifth band (`BandPair.sixth_stair_absurd`):
  `q = 0` is `BandPair.not_caseA`, `q = 1` is `BandPair.not_caseB` (`2k + 4 = 12 ≤ n`) and `q = 2`
  is `BandPair.not_caseD` (`2^(2k - 4) = 16 < n + 4`, so `n ≥ 13`). The last needs no Vaughan
  theorem, unlike `s5/EXCLUDE-S5.md`.
* `(p, q) = (1, 0)` (`s5/S5-ONE-EXCEPTION.md`, `BandPair.sixth_one_absurd`): the members
  containing `x` and `y` are the staircase and one more member `E`. If `E` misses at most two
  points this is `BandPair.not_caseC`. Otherwise it is the exceptional case. There the low weight
  `W_t ≥ 3n + 4` is too weak: with it the integer facts `ExceptionalBounds` (`R = n + 3`) are
  consistent at `n = 13`, for example with `b = 4`, `d = 5`, `u = 8`, `v = 9`, `W = 16`,
  `W_t = 44`, `T = 25`. This case uses Vaughan's theorem, as the PR does: each point lies in at
  most two three-element members, so `W_t ≥ 4n - 2` (`IsMinimum.cell00_triple_weight_four`).
  Then some member of `F10` lies inside `E` (`Exceptional.exists_inside_of_weight`), and
  `sixth_case_absurd` refutes the integer facts for `n ≥ 13`.
* `(p, q) = (1, 1)` and `(2, 0)`, that is `N11 + N00 > 2n`: not treated here. The case `(1, 1)`
  (`s5/S5-ONE-EXCEPTION.md`, `q = 1`) is proved in `Band/OneOne.lean`, with Vaughan's theorem
  (`CriticalPair.card_add_le_of_le`). In the case `(2, 0)` the configurations with at most one
  large cross union are proved impossible in `Band/TwoZero.lean` and `LastBands.lean`
  (`CriticalPair.two_large_crosses`); those with two are not formalized. The PR treats the case in
  `S5-NESTED-AND-ONE.md` and `S5-INCOMPARABLE.md` (`p = 2`), using exact C++ censuses.

`IsMinimum.card_ne_four_mul_add_eight` closes the band from the staircase cases alone, assuming
`N11 < n` for every critical pair. `IsMinimum.card_ne_four_mul_add_eight_of_triples` also closes
`(1, 0)`, assuming each point lies in at most two three-element members and `N11 + N00 ≤ 2n` for
every critical pair.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace BandPair

variable {x y : α}

/-- **The three staircase cases** (`p = 0`) of the sixth band, on `n ≥ 13` points. -/
theorem sixth_stair_absurd (hp : BandPair F x y 4) (hF : IsMinimum 6 F)
    (h13 : 13 ≤ (ground F).card)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card)
    (h1 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∈ A ∧ y ∉ A)).card =
      2 * (ground F).card + 4)
    (h2 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card =
      2 * (ground F).card + 4)
    (h3 : 2 * (ground F).card + 4 < 2 * (F.filter (fun A => x ∉ A ∧ y ∈ A)).card)
    (h4 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ≤
      2 * (ground F).card + 4) : False := by
  rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 4)
    with h01 | h01
  · exact hp.not_caseD hF (by omega) le_rfl (by norm_num; omega) h11 (by omega) (by omega)
      (by omega)
  · rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 5)
      with h01' | h01'
    · exact hp.not_caseB hF (by omega) h11 (by omega) (by omega) (by omega)
    · exact hp.not_caseA hF (by omega) (by omega) h11 (by omega) (by omega) (by omega)

/-- **The case `(p, q) = (1, 0)`** of the sixth band (`s5/S5-ONE-EXCEPTION.md`), on `n ≥ 13`
points, when each point lies in at most two three-element members (Vaughan's theorem). -/
theorem sixth_one_absurd (hp : BandPair F x y 4) (hF : IsMinimum 6 F)
    (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + 4)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + 4)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card) : False := by
  obtain ⟨E, hEn, hboth⟩ := hp.exists_both_eq_insert hF h11
  rcases Nat.lt_or_ge (ground F \ E).card 3 with hb | hb
  · exact hp.not_caseC hF (by omega) hEn hboth h10 h01 h00 (R := (ground F).card + 3) (c := 2) rfl
      le_rfl (by omega) (by omega)
  · have he : Exceptional F x y E 4 := ⟨⟨hp, hboth, hEn, hb, by omega⟩, h10, h01, h00⟩
    -- Vaughan's weight bound `W_t ≥ 4n - 2`
    have hV := hF.cell00_triple_weight_four (x := x) (y := y) htri (by omega)
    rw [h00] at hV
    obtain ⟨X₀, hX₀, hX₀E⟩ := he.exists_inside_of_weight hF
      (by have := he.card_E; have := he.two_le_card_E; omega)
    have hB := he.bounds_of_inside hF hX₀ hX₀E (R := (ground F).card + 3) rfl
    exact sixth_case_absurd h13 hB.three_le hB.d_le hB.avg_total (by omega) hB.avg_inside
      hB.quota_two hB.quota_one hB.sq_le (by have := hB.outside; omega) hB.incidence hB.split

end BandPair

/-- **The sixth band, three cases** (`s5/EXCLUDE-S5.md`): a minimum counterexample of height at
most six on `n ≥ 13` points, all of whose critical pairs have `N11 < n`, does not have `4n + 8`
members. -/
theorem IsMinimum.card_ne_four_mul_add_eight (hF : IsMinimum 6 F) (h13 : 13 ≤ (ground F).card)
    (hrest : ∀ x y, CriticalPair F x y 4 →
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card < (ground F).card) :
    F.card ≠ 4 * (ground F).card + 8 := by
  intro hcard
  obtain ⟨x, y, hp, h1, h2, h3, h4, h5⟩ := hF.exists_bandPair (k := 4) (by omega)
  have h6 := hrest x y ⟨hp, h1, h3⟩
  exact hp.sixth_stair_absurd hF h13 (by omega) h1 h2 h3 h4

/-- **The sixth band, four cases** (`s5/EXCLUDE-S5.md`, `S5-ONE-EXCEPTION.md`): a minimum
counterexample of height at most six on `n ≥ 13` points, in which each point lies in at most two
three-element members and all of whose critical pairs have `N11 + N00 ≤ 2n`, does not have
`4n + 8` members. -/
theorem IsMinimum.card_ne_four_mul_add_eight_of_triples (hF : IsMinimum 6 F)
    (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hrest : ∀ x y, CriticalPair F x y 4 →
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card ≤
        2 * (ground F).card) :
    F.card ≠ 4 * (ground F).card + 8 := by
  intro hcard
  obtain ⟨x, y, hp, h1, h2, h3, h4, h5⟩ := hF.exists_bandPair (k := 4) (by omega)
  have h6 := hrest x y ⟨hp, h1, h3⟩
  rcases Nat.lt_or_ge (F.filter (fun A => x ∈ A ∧ y ∈ A)).card (ground F).card with hlt | hge
  · exact hp.sixth_stair_absurd hF h13 (by omega) h1 h2 h3 h4
  · exact hp.sixth_one_absurd hF h13 htri (by omega) (by omega) (by omega) (by omega)

end FranklHeightSix
