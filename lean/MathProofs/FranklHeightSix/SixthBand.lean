import MathProofs.FranklHeightSix.FifthBand

/-!
# The sixth size band, two cases (`s5/EXCLUDE-S5.md`)

The band `|F| = 4n + 8` (`t = 2n + 4`, `k = 4`). With `x` critical, `y` its partner,
`N11 = n - 1 + p` and `N00 = n - 1 + p + q` (`p + q ≤ 2`), the cases with `F11` the staircase and
`q ≤ 1` close as before: `q = 0` is `BandPair.not_caseA` and `q = 1` is `BandPair.not_caseB`
(`2k + 4 = 12 ≤ n`). They are exactly the critical pairs with `N11 + N00 < 2n`.

The other four cases, `(p, q) = (0, 2)`, `(1, 0)`, `(1, 1)` and `(2, 0)`, are not formalized. The
case-D argument needs `k ≤ 3`, and so does the member of `F10` inside `E` in the exceptional case
(`Exceptional.exists_inside`). The PR treats these cases in `s5/S5-NESTED-AND-ONE.md`,
`S5-ONE-EXCEPTION.md` and `S5-INCOMPARABLE.md`, using Vaughan's theorem and exact C++ censuses.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-- **The sixth band, two cases** (`s5/EXCLUDE-S5.md`): a minimum counterexample of height at
most six on `n ≥ 12` points, all of whose critical pairs have `N11 + N00 < 2n`, does not have
`4n + 8` members. -/
theorem IsMinimum.card_ne_four_mul_add_eight (hF : IsMinimum 6 F) (h12 : 12 ≤ (ground F).card)
    (hrest : ∀ x y, CriticalPair F x y 4 →
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card <
        2 * (ground F).card) :
    F.card ≠ 4 * (ground F).card + 8 := by
  intro hcard
  obtain ⟨x, y, hp, h1, h2, h3, h4, h5⟩ := hF.exists_bandPair (k := 4) (by omega)
  have h6 := hrest x y ⟨hp, h1, h3⟩
  have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card := by omega
  rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 5)
    with h01 | h01
  · exact hp.not_caseB hF (by omega) h11 (by omega) (by omega) (by omega)
  · exact hp.not_caseA hF (by omega) (by omega) h11 (by omega) (by omega) (by omega)

end FranklHeightSix
