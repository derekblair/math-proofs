import MathProofs.FranklHeightSix.Band.TwoZero.Scalar

/-!
# Nested exceptional members: the gap-five arithmetic

Let `Q = E \ E'` have `K ≥ 5` points, and let the three cells have `A`, `B` and `C` active
members. Each active member covers all but at most two points of `Q`. If every point of `Q` has
three-cell frequency at most `r + 3`, double counting gives `(K - 2)(A + B + C) ≤ K(r + 3)`.
The height bounds for the smaller nested member give `d ≤ 1` and `u + v + l ≤ n`, where `l` is
its complement size. These inequalities are inconsistent when `r = n + k - 1`, `n ≥ 13` and
`k = 3, 4`.
-/

namespace FranklHeightSix

/-- The arithmetic behind `TwoZero.nested_gap_five_absurd`. Here `A`, `B`, `C` are the active
members of the three cells, `d` counts the `00` members inside the smaller member, `u`, `v` its
rectangle sides, `l` its complement size, and `K` the nested gap. -/
theorem nested_gap_arith {n k K r d l A B C u v : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hr : r = n + k - 1)
    (hK : 5 ≤ K) (hd : d ≤ 1) (hl : 3 ≤ l) (hS : u + v + l ≤ n)
    (hA : A + d = n + 1) (hB : B + u = r) (hC : C + v = r)
    (hinc : (K - 2) * (A + B + C) ≤ K * (r + 3)) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 5 := ⟨K - 5, by omega⟩
  have hactive : 2 * r + 1 + l - d ≤ A + B + C := by omega
  have hlow : 2 * r + 3 ≤ 2 * r + 1 + l - d := by omega
  rw [show j + 5 - 2 = j + 3 by omega] at hinc
  have hle : (j + 3) * (2 * r + 3) ≤ (j + 5) * (r + 3) := by
    calc
      (j + 3) * (2 * r + 3) ≤ (j + 3) * (2 * r + 1 + l - d) :=
        Nat.mul_le_mul_left _ hlow
      _ ≤ (j + 3) * (A + B + C) := Nat.mul_le_mul_left _ hactive
      _ ≤ (j + 5) * (r + 3) := hinc
  have hr' : 15 ≤ r := by omega
  have hgt : (j + 5) * (r + 3) < (j + 3) * (2 * r + 3) := by
    nlinarith [Nat.zero_le (j * r), Nat.zero_le j]
  exact (Nat.not_le_of_lt hgt) hle

end FranklHeightSix
