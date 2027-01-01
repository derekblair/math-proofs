import HasseCramer

/-! Separation of input length from the bounds on Cramer determinants. -/
namespace HasseCounting

def solveFactor (R M : ℕ) :=
  detBudget (width R M) (rowBudget (R+M) (cellFactor R M))

theorem row_scale (w b t : ℕ) (h : 1 ≤ t) :
    rowBudget w (b*t) ≤ rowBudget w b*t := by
  have f := Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (le_refl (b*t))
      (Nat.mul_le_mul_left w (Nat.add_le_add (le_refl (b*t+b*t)) h))) h)
    (Nat.mul_le_mul_left w (Nat.add_le_add (le_refl (b*t+b*t+b*t)) h))
  exact f.trans (le_of_eq (by unfold rowBudget; ring))

theorem solve_bound (R M n : ℕ) :
    solveBudget R M n ≤ solveFactor R M * (n+1)^2 := by
  have h : 1 ≤ (n+1)^2 := Nat.succ_le_of_lt (by positivity)
  have f := Nat.mul_le_mul_left ((width R M)^(width R M))
    (Nat.add_le_add (Nat.mul_le_mul_left (width R M) (row_scale (R+M) (cellFactor R M) _ h)) h)
  exact f.trans (le_of_eq (by unfold solveFactor detBudget; ring))

theorem solve_factor_primitive :
    Nat.Primrec fun k => solveFactor (types (2*k)) (4*k+2) := by
  have c := Nat.Primrec.const
  have x := Nat.Primrec.id
  have h := times (c 2) x
  have a := plus h (c 1)
  have r := plus h (times a a)
  have m := plus (times (c 4) x) (c 2)
  have d := times (times (power (c 2) r) (power (c 2) m)) (times (plus m (c 1)) m)
  have g := plus (c 1) (times r d)
  have e := plus (c 1) (times g (power (plus m (c 1)) r))
  have b := plus (plus bit_factor_primitive e) (plus m r)
  have u := plus r m
  have w := times m (power (c 2) u)
  have y := plus (plus (plus b (times u (plus (plus b b) (c 1)))) (c 1))
    (times u (plus (plus (plus b b) b) (c 1)))
  exact times (power w w) (plus (times w y) (c 1))

end HasseCounting
