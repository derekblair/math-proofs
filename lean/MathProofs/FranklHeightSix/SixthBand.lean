import MathProofs.FranklHeightSix.FifthBand

/-!
# The sixth size band, three cases (`s5/EXCLUDE-S5.md`)

The band `|F| = 4n + 8` (`t = 2n + 4`, `k = 4`). With `x` critical, `y` its partner,
`N11 = n - 1 + p` and `N00 = n - 1 + p + q` (`p + q ≤ 2`), the three cases with `F11` the
staircase (`p = 0`) close as in the fifth band: `q = 0` is `BandPair.not_caseA`, `q = 1` is
`BandPair.not_caseB` (`2k + 4 = 12 ≤ n`) and `q = 2` is `BandPair.not_caseD`
(`2^(2k - 4) = 16 < n + 4`, so `n ≥ 13`). The last needs no Vaughan theorem, unlike
`s5/EXCLUDE-S5.md`.

The cases with `p ≥ 1`, `(p, q) = (1, 0)`, `(1, 1)` and `(2, 0)`, are not formalized. The PR
treats them in `s5/S5-ONE-EXCEPTION.md`, `S5-NESTED-AND-ONE.md` and `S5-INCOMPARABLE.md`, using
Vaughan's theorem and exact C++ censuses. In the case `(1, 0)` the integer facts that close the
fifth band's exceptional case (`ExceptionalBounds`, here with `R = n + 3`) are consistent at
`n = 13`, for example with `b = 4`, `d = 5`, `u = 8`, `v = 9`, `W = 16`, `W_t = 44`, `T = 25`.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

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
  have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card := by omega
  rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 4)
    with h01 | h01
  · exact hp.not_caseD hF (by omega) le_rfl (by norm_num; omega) h11 (by omega) (by omega)
      (by omega)
  · rcases Nat.lt_or_ge (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ((ground F).card + 5)
      with h01' | h01'
    · exact hp.not_caseB hF (by omega) h11 (by omega) (by omega) (by omega)
    · exact hp.not_caseA hF (by omega) (by omega) h11 (by omega) (by omega) (by omega)

end FranklHeightSix
