import HasseAntichainClock

/-! Double the times so that the polynomial coefficients are integers.
The original controller has one periodic correction, from the final
signed division. The adaptive time has no such correction. -/
namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem antichain_sign (n : ℕ) :
    Lagrange.denominatorNegative (n+49) = decide (n%4 = 1 ∨ n%4 = 2) := by
  unfold Lagrange.denominatorNegative
  apply decide_eq_decide.mpr
  rw [show n+49-1 = n+48 by omega]
  have aux (r q : ℕ) (hr : r < 4) :
      (r+4*q+49)*(r+4*q+48)/2 % 2 = 1 ↔ r = 1 ∨ r = 2 := by
    rw [show (r+4*q+49)*(r+4*q+48) =
      (r+49)*(r+48) + 4*(q*(2*r+4*q+97)) by ring]
    interval_cases r <;> omega
  simpa only [Nat.mod_add_div] using aux (n%4) (n/4) (by omega)

private theorem twice_tri (k : ℕ) : 2*(k*(k+1)/2) = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]
    omega

/-- The only odd coefficients in the doubled reconstruction formula
are those of k³ and k². Their sum contributes k times a triangular number. -/
private theorem lag_even (k W w s : ℕ) :
    let u := (6*W+7)*k^3 + (8*W^2+108*W+121)*k^2 + (12*W^2+116*W+112)*k +
      8*W^2 + (86+4*s)*W + 10*w + 92 + 4*s
    2*(u/2) = u := by
  intro u
  let v := (3*W+3)*k^3 + (4*W^2+54*W+60)*k^2 + (6*W^2+58*W+56)*k +
    4*W^2 + (43+2*s)*W + 5*w + 46 + 2*s
  have eq : u = 2*v + 2*(k*(k*(k+1)/2)) := by
    calc
      u = 2*v + k*(k*(k+1)) := by unfold u v; ring
      _ = _ := by
        conv_lhs => rw [← twice_tri k]
        ring
  rw [eq]
  omega

def antichainSurcharge (n : ℕ) :=
  if n%4 = 1 ∨ n%4 = 2 then 4*(8*(66283*(n+1))^3+1) else 0

private theorem twice_lag (n W w : ℕ) :
    let k := n+49
    2*Lagrange.positiveTicks k W w =
      (6*W+7)*k^3 + (8*W^2+108*W+121)*k^2 + (12*W^2+116*W+112)*k +
      8*W^2 + 86*W + 10*w + 92 +
        2*(if n%4 = 1 ∨ n%4 = 2 then 4*(W+1) else 0) := by
  dsimp only [Lagrange.positiveTicks, Lagrange.closedTicks]
  rw [antichain_sign, lag_even]
  by_cases h : n%4 = 1 ∨ n%4 = 2 <;> simp [h] <;> ring

private theorem twice_interpolation (n : ℕ) :
    let G := n+49
    let W := 8*(66283*(n+1))^3
    2 * antichainInterpolation n =
      2 * (4*n^3 + 688*n^2 + 39572*n + 758147 + G*zeroBase W n +
        (n+60 + (333893 + finishCost 66283 n + (11*W+26)*G + 3*W+7))) +
      (18*W+31)*(G*(G+1)) + 2 * Lagrange.positiveTicks G W (n*n+2) := by
  intro G W
  conv_rhs => rw [← twice_tri G]
  dsimp only [antichainInterpolation, sweepCharge, G, W]
  ring

/-- Twice the nonperiodic part, in descending powers of the label count. -/
def antichainPolynomial (n : ℕ) :=
  217096541407638783602822074800640*n^8 +
  14176404153918812569264281484481792*n^7 +
  190111441310669282814969376868705424*n^6 +
  855121566950548407896862660688240468*n^5 +
  1904913602581326684198060440921460965*n^4 +
  2386650827964879865812793070283771536*n^3 +
  1721640702325005507007773473762179799*n^2 +
  670546087445781233058885064338431826*n +
  109612043756719206533398963171675770

private theorem twice_base (n : ℕ) :
    2*zeroOutside n = 4*n^5 + 5*n^4 + 67*n^3 + 84*n^2 + 274*n + 314 := by
  have h := (emptyCore_iff (Points.antichain n)).mpr (Points.antichain_cover n)
  have eq := twice_zero_outside _ h
  rw [zero_outside _ h] at eq
  exact eq

theorem antichain_polynomial (n : ℕ) :
    2 * antichainPaired n = antichainPolynomial n + 2 * antichainSurcharge n := by
  rw [antichainPaired, Nat.mul_add, twice_base, twice_interpolation, twice_lag]
  unfold antichainPolynomial antichainSurcharge zeroBase finishCost Layout.mulUCost Layout.dblCost
  ring

theorem adaptive_polynomial (n : ℕ) :
    2 * antichainAdaptive n = 4*n^5 + 5*n^4 + 67*n^3 + 90*n^2 + 274*n + 336 := by
  rw [antichainAdaptive, Nat.mul_add, twice_base, shortcutCost]
  ring

end HasseCounting.Stack.SampleSweep.Segment
