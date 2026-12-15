import Mathproofs.Combinatorics.TernaryFourBallCheck

/-!
# Where the four-ball criterion stops

`FourBall.no_cover_of_fine_bound` rules out a burning sequence of length `L` in `H(n,3)`
when *every* profile of finest columns leaves more than `Σ_{r < L-4} |B_r|` words outside
the first four balls. It settles `n = 20` and `n = 23` (`TernaryFourBallRows20`,
`TernaryFourBallRows23`).

For the other four dimensions claimed by PR #296 (`n = 15, 18, 21, 24`, with
`L = b - 1 = 11, 13, 15, 17`), one profile breaks that hypothesis. This file checks one such
profile per dimension in the kernel. A lower bound in those dimensions therefore needs more
than four balls, or a different argument.
-/

namespace FourBall
open TernaryCover PackedBox

/-- The hypothesis of `no_cover_of_fine_bound` fails for `(n, L)`: some profile of `n`
finest columns leaves at most `Σ_{r < L-4} |B_r|` words outside the first four balls. -/
def FineBoundFails (n L : Nat) : Prop :=
  ∃ p : Profile, p.total = n ∧
    mass fineStep (inBox (caps n L)) (blocks p) (fun _ => 0) ≤ (ballSlice n 0 (L-4)).sum

theorem not_fine_bound_of_fails {n L : Nat} (h : FineBoundFails n L) :
    ¬ ∀ p : Profile, p.total = n →
      (ballSlice n 0 (L-4)).sum < mass fineStep (inBox (caps n L)) (blocks p) (fun _ => 0) := by
  intro hall
  obtain ⟨p, hp, hle⟩ := h
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hall p hp) hle)

/-- `n = 15`, `L = 11`: the profile `(0,0,0,3,6,6)` leaves 560790 ≤ 594879 words. -/
theorem fineBoundFails_15 : FineBoundFails 15 11 :=
  ⟨(0, 0, 0, 3, 6, 6), rfl, by
    rw [← evalSix_mass (β := 24) (n := 15) (L := 11) (by decide) (by decide +kernel)
      (by decide +kernel) 0 0 0 3 6 6 rfl, ← fastBallRow_eq_slice]
    decide +kernel⟩

/-- `n = 18`, `L = 13`: the profile `(0,0,0,4,7,7)` leaves 12830769 ≤ 24298533 words. -/
theorem fineBoundFails_18 : FineBoundFails 18 13 :=
  ⟨(0, 0, 0, 4, 7, 7), rfl, by
    rw [← evalSix_mass (β := 29) (n := 18) (L := 13) (by decide) (by decide +kernel)
      (by decide +kernel) 0 0 0 4 7 7 rfl, ← fastBallRow_eq_slice]
    decide +kernel⟩

/-- `n = 21`, `L = 15`: the profile `(0,0,0,5,8,8)` leaves 299535796 ≤ 900016103 words. -/
theorem fineBoundFails_21 : FineBoundFails 21 15 :=
  ⟨(0, 0, 0, 5, 8, 8), rfl, by
    rw [← evalSix_mass (β := 34) (n := 21) (L := 15) (by decide) (by decide +kernel)
      (by decide +kernel) 0 0 0 5 8 8 rfl, ← fastBallRow_eq_slice]
    decide +kernel⟩

/-- `n = 24`, `L = 17`: the profile `(0,0,0,6,9,9)` leaves 7104973680 ≤ 31283271005
words. -/
theorem fineBoundFails_24 : FineBoundFails 24 17 :=
  ⟨(0, 0, 0, 6, 9, 9), rfl, by
    rw [← evalSix_mass (β := 39) (n := 24) (L := 17) (by decide) (by decide +kernel)
      (by decide +kernel) 0 0 0 6 9 9 rfl, ← fastBallRow_eq_slice]
    decide +kernel⟩

end FourBall

#print axioms FourBall.fineBoundFails_15
#print axioms FourBall.fineBoundFails_24
